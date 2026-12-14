//! Capture a source-bound safety problem as a replay fixture.
//!
//! The replay example's recording mode completes the fixture with the
//! measured fixed point and checks it against the exporter’s reference run.

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use dive_api::symbolic::{Profile, environment_profile, export_file};
use dive_symbolic::bdd::Manager;
use dive_symbolic::bind::{self, Request};
use dive_symbolic::limits::on_engine_stack;
use dive_symbolic::model::Cx;
use dive_symbolic::probe::Silent;
use dive_symbolic::pyjson::{self, Json, Style};
use dive_symbolic::{Error, InputFormat, Limits, fixture, search, whole};

const BIT_MEMORY: usize = 512 << 20;
const WHOLE_MEMORY: usize = 1 << 30;
const USAGE: &str = "usage: export_replay MODULE CONFIG [--type-invariant NAME] \
                    [--order-by-path] [--single-partition] [--skip-engine-check]";

struct Args {
    module: PathBuf,
    config: PathBuf,
    layout: String,
    order_by_path: bool,
    single_partition: bool,
    skip_engine_check: bool,
    profile: Profile,
}

impl Args {
    fn parse() -> Result<Self, String> {
        let mut words = std::env::args_os().skip(1);
        let missing = || USAGE.to_owned();
        let mut args = Self {
            module: words.next().ok_or_else(missing)?.into(),
            config: words.next().ok_or_else(missing)?.into(),
            layout: "TypeInvariant".to_owned(),
            order_by_path: false,
            single_partition: false,
            skip_engine_check: false,
            profile: environment_profile()?,
        };
        while let Some(word) = words.next() {
            match word.to_str() {
                Some("--type-invariant") => {
                    args.layout = words
                        .next()
                        .and_then(|name| name.into_string().ok())
                        .ok_or_else(missing)?;
                }
                Some("--order-by-path") => args.order_by_path = true,
                Some("--single-partition") => args.single_partition = true,
                Some("--skip-engine-check") => args.skip_engine_check = true,
                _ => return Err(missing()),
            }
        }
        Ok(args)
    }

    fn identity(&self, encoding: &str) -> Json {
        let name = |path: &Path| {
            path.file_name()
                .unwrap_or(path.as_os_str())
                .to_string_lossy()
                .into_owned()
        };
        Json::object([
            ("module", Json::from(name(&self.module))),
            ("config", Json::from(name(&self.config))),
            ("encoding", Json::from(encoding)),
            ("order_by_path", Json::from(self.order_by_path)),
            ("single_partition", Json::from(self.single_partition)),
        ])
    }
}

fn peak_rss_kib() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    status
        .lines()
        .find_map(|line| line.strip_prefix("VmHWM:"))?
        .split_ascii_whitespace()
        .next()?
        .parse()
        .ok()
}

fn capture(args: &Args, started: Instant) -> Result<Json, Error> {
    let input = export_file(
        &args.module,
        &args.config,
        InputFormat::Safety,
        args.profile,
    )
    .map_err(|error| Error::refusal(format!("Dive frontend: {error}")))?;
    let request = Request {
        input: &input,
        type_invariant: Some(&args.layout),
        order_by_path: args.order_by_path,
        single_partition: args.single_partition,
        learned: None,
        direct_induction: false,
        defer_escapes: false,
    };
    let limits = Limits::default().with_memory_estimate(BIT_MEMORY);
    let mut manager = Manager::new(&limits)?;
    let mut probe = Silent;
    let bound = bind::step(&mut manager, &request, &limits, &mut probe);
    match bound {
        Ok(mut bound) => {
            let bound_at = Instant::now();
            let mut cx = Cx::new(
                &input.ir,
                &mut manager,
                &mut bound.model,
                &*bound.dialect,
                &limits,
                &mut probe,
            );
            let check = if args.skip_engine_check {
                None
            } else {
                let (row, _) = search::step(&mut cx)?;
                Some((
                    bound_at.elapsed().as_secs_f64(),
                    fixture::reference(&row)?,
                    peak_rss_kib(),
                ))
            };
            let engine =
                fixture::engine_metadata(BIT_MEMORY, (bound_at - started).as_secs_f64(), check);
            fixture::capture(
                fixture::export(&mut cx)?,
                args.identity("bits"),
                engine,
                true,
            )
        }
        Err(original)
            if original.is_unsupported() && !args.order_by_path && !args.single_partition =>
        {
            let mut layouts = input
                .invariants
                .iter()
                .filter(|role| role.name == args.layout);
            let (Some(layout), None) = (layouts.next(), layouts.next()) else {
                return Err(original);
            };
            if !whole::whole_record_layout(&input, layout.expr)? {
                return Err(original);
            }
            drop(manager);
            let limits = Limits::default().with_memory_estimate(WHOLE_MEMORY);
            let mut model = whole::bind(&input, layout.expr, &limits, &mut probe)?;
            let bound_at = Instant::now();
            let check = if args.skip_engine_check {
                None
            } else {
                let (row, _) = whole::step(&mut model, false, &mut probe)?;
                Some((
                    bound_at.elapsed().as_secs_f64(),
                    fixture::reference(&row)?,
                    peak_rss_kib(),
                ))
            };
            let engine =
                fixture::engine_metadata(WHOLE_MEMORY, (bound_at - started).as_secs_f64(), check);
            fixture::capture(
                whole::search::fixture(&mut model)?,
                args.identity(whole::search::ENCODING),
                engine,
                true,
            )
        }
        Err(error) => Err(error),
    }
}

fn main() -> ExitCode {
    let started = Instant::now();
    let args = match Args::parse() {
        Ok(args) => args,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::from(2);
        }
    };
    let result =
        on_engine_stack(move || pyjson::dumps_with(&capture(&args, started)?, Style::COMPACT))
            .and_then(|result| result);
    match result {
        Ok(output) => {
            println!("{output}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("export_replay: {error}");
            ExitCode::FAILURE
        }
    }
}
