//! TLC's level bound (`SymbolNodeValueLookupProvider.getLevelBound` and
//! `getLevelBoundAppl`, tlaplus `94d0c50`).
//!
//! TLC does not use SANY's levels when it binds a model: it computes an upper
//! bound of an expression's level itself, after the configuration has been
//! applied, and decides with it which constant definitions to evaluate at
//! start-up, which conjuncts of a `SPECIFICATION` are initial predicates and
//! how a `PROPERTY` splits. The bound differs from SANY's level:
//!
//! - a constant the configuration assigns a value has level 0, one it binds to
//!   a definition (`C <- D`) has `D`'s level;
//! - a definition TLC has already replaced by a value (start-up evaluation,
//!   `Op = v`) has level 0, a Java override its annotation's `minLevel`;
//! - any operator, parameter or bound variable whose *name* is the name of a
//!   root state variable has level 1 (`opName.getVarLoc() >= 0`);
//! - primes, `UNCHANGED`, `[A]_v`, `<<A>>_v` and `\cdot` are 2, temporal
//!   operators 3 and `ENABLED` 1, without looking inside;
//! - an operator's parameters are not bound when TLC looks into its body,
//!   so a parameter there has level 0 unless the context binds it.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use dive_eval::{Scope, SlotView};
use dive_ir::{
    Arg, BuiltinOp, DeclId, DefId, DefScope, Expr, ExprId, LocalRef, OpRef, SlotKind, StdOp,
};

use crate::tables::{Look, Tables};

/// What an instance binds a declaration to.
enum Bound {
    Expr(ExprId),
    Op(OpRef),
}

/// A substitution in the level context: `decl` is bound to `value`,
/// evaluated in `scope` with the substitutions `outer`; `next` is the
/// substitution bound before it.
///
/// The context is a persistent list, so a nested `SubstIn` shares the
/// substitutions around it instead of copying them for each binding: a
/// copy per binding made the context, and the time to build it, grow
/// exponentially with `INSTANCE` nesting (#1734).
struct SubstLevel {
    decl: DeclId,
    value: Bound,
    scope: Scope,
    outer: Substs,
    next: Substs,
    /// The levels of the definitions read with this as the innermost
    /// substitution.
    known: Known,
}

/// The levels of definitions read under one list of substitutions. Under
/// another list a definition can have another level, so each has its own.
type Known = RefCell<HashMap<DefId, u8>>;

/// The substitutions in the level context, innermost first.
type Substs = Option<Rc<SubstLevel>>;

/// The state of one level computation.
pub(crate) struct LevelCx<'a> {
    pub(crate) t: &'a Tables,
    /// Definitions bound to `ValOne` in TLC's context (recursion guard,
    /// `LET` definitions), by how many are bound with it.
    marks: HashMap<DefId, usize>,
    /// The levels of the definitions read outside every substitution that do
    /// not depend on the marks: a chain of definitions that each use the one
    /// before twice has 2^n uses (#2972).
    known: Known,
    /// The earliest mark that the level being computed depends on; 0 when it
    /// was cut off for its depth.
    met: usize,
    substs: Substs,
    depth: u32,
    error: Option<dive_eval::EvalError>,
}

impl<'a> LevelCx<'a> {
    pub(crate) fn new(t: &'a Tables) -> Self {
        Self {
            t,
            marks: HashMap::new(),
            known: Known::default(),
            met: usize::MAX,
            substs: None,
            depth: 0,
            error: None,
        }
    }

    pub(crate) fn try_level(&mut self, e: ExprId, scope: &Scope) -> crate::bind::R<u8> {
        self.t.ev().validate_scope(scope).map_err(|e| {
            self.t
                .eval_error(e, |e| crate::BindError::evaluation(&e, e.to_string()))
        })?;
        let level = self.level(e, scope);
        if let Some(e) = self.error.take() {
            Err(self
                .t
                .eval_error(e, |e| crate::BindError::evaluation(&e, e.to_string())))
        } else {
            Ok(level)
        }
    }

    /// `getLevelBound(expr, c)` where `c` is what `scope` binds.
    fn level(&mut self, e: ExprId, scope: &Scope) -> u8 {
        if self
            .error
            .as_ref()
            .is_some_and(|error| self.t.is_exception(error))
        {
            return 0;
        }
        // Deep recursion only through pathological definitions; TLC would
        // overflow its stack. Treat the rest as level 0, conservatively the
        // bound TLC computes for what it cannot look into.
        if self.depth > 2_000 {
            self.met = 0;
            return 0;
        }
        self.depth += 1;
        let l = self.level_inner(e, scope);
        self.depth -= 1;
        l
    }

    #[allow(clippy::too_many_lines, reason = "one arm per node kind")]
    fn level_inner(&mut self, e: ExprId, scope: &Scope) -> u8 {
        let ir = &*self.t.ir;
        match ir.expr(e) {
            Expr::Bool(_)
            | Expr::Num(_)
            | Expr::Decimal { .. }
            | Expr::Str(_)
            | Expr::ExceptAt
            | Expr::Unbound(_)
            | Expr::Unevaluable(_) => 0,
            Expr::Var { primed, .. } => {
                if *primed {
                    2
                } else {
                    1
                }
            }
            Expr::Const(c) => {
                let decl = ir.consts()[c.index()];
                self.decl_level(decl, scope)
            }
            Expr::SubstRef { decl, primed } => {
                if *primed {
                    return 2;
                }
                self.decl_level(*decl, scope)
            }
            Expr::Local(r) => self.local_level(*r, scope),
            Expr::Def(d) => self.def_level(*d, scope),
            Expr::Apply { callee, args } => {
                let mut l = 0;
                for a in args {
                    if let Arg::Expr { expr, .. } = a {
                        l = l.max(self.level(*expr, scope));
                    }
                }
                l.max(self.callee_level(callee, scope))
            }
            Expr::Builtin { op, args } => match op {
                BuiltinOp::Prime | BuiltinOp::Unchanged | BuiltinOp::Cdot => 2,
                BuiltinOp::Always
                | BuiltinOp::Eventually
                | BuiltinOp::LeadsTo
                | BuiltinOp::WhilePlus => 3,
                BuiltinOp::Enabled => 1,
                _ => self.max_of(args, scope),
            },
            Expr::Prime(_)
            | Expr::Unchanged(_)
            | Expr::StepBox { .. }
            | Expr::StepAngle { .. }
            | Expr::Cdot(..) => 2,
            Expr::Enabled(_) => 1,
            Expr::Always(_)
            | Expr::Eventually(_)
            | Expr::LeadsTo(..)
            | Expr::WhilePlus(..)
            | Expr::Wf { .. }
            | Expr::Sf { .. }
            | Expr::TemporalQuant { .. } => 3,
            Expr::Let { defs, body } => {
                // `LetInKind`: each definition's body, then the body, with the
                // definitions marked (`c1.cons(opDef, ValOne)`).
                let mut l = 0;
                let mut marked = Vec::new();
                for &d in defs {
                    let s = match self.t.ev().scope_unbound(scope, d) {
                        Ok(s) => s,
                        Err(e) => {
                            if !self
                                .error
                                .as_ref()
                                .is_some_and(|prior| self.t.is_exception(prior))
                            {
                                self.error = Some(e);
                            }
                            return 0;
                        }
                    };
                    l = l.max(self.level(ir.def(d).body, &s));
                    if self.mark(d) {
                        marked.push(d);
                    }
                }
                l = l.max(self.level(*body, scope));
                for d in marked {
                    self.marks.remove(&d);
                }
                l
            }
            Expr::Subst { bindings, body } => {
                let outer = self.substs.clone();
                for b in bindings {
                    let value = match &b.value {
                        Arg::Expr { expr, .. } => Bound::Expr(*expr),
                        Arg::Op { op, .. } => Bound::Op(op.clone()),
                    };
                    let next = self.substs.take();
                    self.substs = Some(Rc::new(SubstLevel {
                        decl: b.decl,
                        value,
                        scope: scope.clone(),
                        outer: outer.clone(),
                        next,
                        known: Known::default(),
                    }));
                }
                let l = self.level(*body, scope);
                self.substs = outer;
                l
            }
            Expr::Label { body, .. } | Expr::Selected(body) => self.level(*body, scope),
            other => {
                let mut l = 0;
                for c in other.children() {
                    l = l.max(self.level(c, scope));
                }
                l
            }
        }
    }

    fn max_of(&mut self, es: &[ExprId], scope: &Scope) -> u8 {
        let mut l = 0;
        for &e in es {
            l = l.max(self.level(e, scope));
        }
        l
    }

    /// The level of a constant or substituted declaration (`OpApplKind` with
    /// a declaration as the operator).
    fn decl_level(&mut self, decl: DeclId, scope: &Scope) -> u8 {
        let ir = &*self.t.ir;
        let d = ir.decl(decl);
        if self.t.is_root_var_name(&d.name) {
            return 1;
        }
        // A substitution bound by an enclosing `SubstIn` of this level
        // computation (`c1.cons(sub.getOp(), LazyValue)`).
        let mut at = self.substs.as_ref();
        while let Some(s) = at {
            if s.decl == decl {
                let s = Rc::clone(s);
                let saved = std::mem::replace(&mut self.substs, s.outer.clone());
                let l = match &s.value {
                    Bound::Expr(expr) => self.level(*expr, &s.scope),
                    // An action the configuration puts in place of the
                    // operator makes what applies it an action (#3116).
                    Bound::Op(op) => match self.callee_level(op, &s.scope) {
                        l if l >= 2 => l,
                        _ => 0,
                    },
                };
                self.substs = saved;
                return l;
            }
            at = s.next.as_ref();
        }
        if d.variable {
            return 0;
        }
        match d.constant.and_then(|c| self.t.const_look(c)) {
            Some(Look::Def(def)) => self.def_body_level(def, scope),
            Some(Look::Java(op, _)) => min_level(op),
            _ => 0,
        }
    }

    fn local_level(&mut self, r: LocalRef, scope: &Scope) -> u8 {
        let info = self.t.slot_info(scope.def(), r);
        if let Some((name, _)) = &info
            && self.t.is_root_var_name(name)
        {
            return 1;
        }
        // A `LET` definition: TLC finds its node, marked inside the `LET`
        // and otherwise looked into like any definition.
        if let Some((_, SlotKind::LetValue(d))) = info {
            if self.marked(d) {
                return 0;
            }
            return self.def_body_level(d, scope);
        }
        match self.t.ev().scope_slot(scope, r) {
            SlotView::Lazy(expr, sc) => self.level(expr, &sc),
            SlotView::AnalysisBound => 1, // Pure unknowns are conservatively state level.
            SlotView::Unset
            | SlotView::Value(_)
            | SlotView::AnalysisConstant
            | SlotView::Other
            | SlotView::Function(_) => 0,
        }
    }

    /// A use of a definition with no arguments.
    fn def_level(&mut self, d: DefId, scope: &Scope) -> u8 {
        if self.t.is_root_var_name(&self.t.ir.def(d).name) {
            return 1;
        }
        match self.t.lookup_def(d) {
            Look::Def(r) => self.def_body_level(r, scope),
            Look::Java(op, _) => min_level(op),
            Look::Value(_) | Look::Literal(_) => 0,
        }
    }

    /// Marks `d`; `false` when it was marked.
    fn mark(&mut self, d: DefId) -> bool {
        let position = self.marks.len() + 1;
        match self.marks.entry(d) {
            std::collections::hash_map::Entry::Occupied(_) => false,
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(position);
                true
            }
        }
    }

    /// Whether `d` is marked. The answer depends on that mark.
    fn marked(&mut self, d: DefId) -> bool {
        let mark = self.marks.get(&d);
        self.met = self.met.min(mark.copied().unwrap_or(usize::MAX));
        mark.is_some()
    }

    /// `c.cons(opNode, ValOne)` and the level of the body.
    fn def_body_level(&mut self, d: DefId, scope: &Scope) -> u8 {
        if let Some(&level) = self.known().borrow().get(&d) {
            return level;
        }
        if self.marked(d) {
            return 0;
        }
        let own = self.marks.len() + 1;
        let met = std::mem::replace(&mut self.met, usize::MAX);
        let level = self.unmarked_body_level(d, scope);
        // A body at the top level sees no variable of `scope`. Its own mark is
        // there wherever it is read.
        if self.met >= own && self.error.is_none() && self.t.ir.def(d).scope == DefScope::TopLevel {
            self.known().borrow_mut().insert(d, level);
        }
        self.met = self.met.min(met);
        level
    }

    /// The levels known under the current substitutions.
    fn known(&self) -> &Known {
        self.substs.as_ref().map_or(&self.known, |s| &s.known)
    }

    fn unmarked_body_level(&mut self, d: DefId, scope: &Scope) -> u8 {
        self.mark(d);
        let s = match self.t.ev().scope_unbound(scope, d) {
            Ok(s) => s,
            Err(e) => {
                if !self
                    .error
                    .as_ref()
                    .is_some_and(|prior| self.t.is_exception(prior))
                {
                    self.error = Some(e);
                }
                return 0;
            }
        };
        let l = self.level(self.t.ir.def(d).body, &s);
        self.marks.remove(&d);
        l
    }

    fn callee_level(&mut self, callee: &OpRef, scope: &Scope) -> u8 {
        let ir = &*self.t.ir;
        match callee {
            OpRef::Def(d) => {
                if self.t.is_root_var_name(&ir.def(*d).name) {
                    return 1;
                }
                match self.t.lookup_def(*d) {
                    Look::Def(r) => self.def_body_level(r, scope),
                    Look::Java(op, _) => min_level(op),
                    Look::Value(_) | Look::Literal(_) => 0,
                }
            }
            OpRef::Std(op) => min_level(*op),
            OpRef::Builtin(op) => match op {
                BuiltinOp::Prime | BuiltinOp::Unchanged | BuiltinOp::Cdot => 2,
                BuiltinOp::Always
                | BuiltinOp::Eventually
                | BuiltinOp::LeadsTo
                | BuiltinOp::WhilePlus => 3,
                BuiltinOp::Enabled => 1,
                _ => 0,
            },
            OpRef::Const(c) => {
                let decl = ir.consts()[c.index()];
                self.decl_level(decl, scope)
            }
            OpRef::Subst(decl) => self.decl_level(*decl, scope),
            OpRef::Param(r) => {
                if let Some((name, _)) = self.t.slot_info(scope.def(), *r)
                    && self.t.is_root_var_name(&name)
                {
                    return 1;
                }
                0
            }
            OpRef::Unbound(_) => 0,
        }
    }
}

/// The `minLevel` of a Java override's annotation (0 for unannotated module
/// methods): `TLCGet`, `TLCExt!CounterExample` and `Trace`, the trace
/// modules' `_TLCState`, and the `IOUtils` operators that run processes.
fn min_level(op: StdOp) -> u8 {
    match (op.module(), op.name()) {
        ("TLC", "TLCGet")
        | ("TLCExt", "CounterExample" | "Trace")
        | ("_JsonTrace" | "_TLCTrace", "_TLCState")
        | ("IOUtils", "IOExec" | "IOEnvExec" | "IOExecTemplate" | "IOEnvExecTemplate") => 1,
        _ => 0,
    }
}

/// Whether a definition sits in another definition's frame (for slot names).
pub(crate) fn parent_of(scope: DefScope) -> Option<DefId> {
    match scope {
        DefScope::Local { parent }
        | DefScope::Inline { parent }
        | DefScope::LetValue { parent, .. } => Some(parent),
        DefScope::TopLevel => None,
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::expect_used, reason = "test assertions")]

    use std::fmt::Write as _;
    use std::path::{Path, PathBuf};
    use std::sync::Arc;

    use super::LevelCx;
    use crate::BindOptions;
    use crate::bind::Binder;

    /// Writes `files` to a fresh directory and returns the path of the first.
    fn write_specs(tag: &str, files: &[(String, String)]) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("dive-level-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for (name, text) in files {
            std::fs::write(dir.join(name), text).unwrap();
        }
        dir.join(&files[0].0)
    }

    /// The #1734 shape: `Top -> M1 -> ... -> Mk`, each extending a `Base`
    /// that declares a constant and a variable.
    fn chain(k: usize) -> Vec<(String, String)> {
        let mut files = vec![(
            "Top.tla".to_owned(),
            "---- MODULE Top ----\nEXTENDS Base\nM == INSTANCE M1\nInit == x = 0\n\
             Next == M!Nx\nLvl == M!Lv\n===="
                .to_owned(),
        )];
        files.push((
            "Base.tla".to_owned(),
            "---- MODULE Base ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\nCN == N + 1\n===="
                .to_owned(),
        ));
        for i in 1..=k {
            let body = if i < k {
                format!("R == INSTANCE M{}\nNx == R!Nx\nLv == R!Lv\n", i + 1)
            } else {
                "Nx == x' = x\nLv == CN\n".to_owned()
            };
            files.push((
                format!("M{i}.tla"),
                format!("---- MODULE M{i} ----\nEXTENDS Base\n{body}===="),
            ));
        }
        files
    }

    /// `name level` for every operator of the root module, in TLC's order,
    /// after the constants of `cfg` are bound.
    fn levels(path: &Path, cfg: &str) -> String {
        let analysis = dive_sema::analyze_file(path, &dive_sema::Options::default()).unwrap();
        assert!(analysis.accepted(), "{:?}", analysis.diagnostics());
        let ir = Arc::new(dive_ir::lower(&analysis).unwrap());
        let cfg = dive_config::parse(cfg).into_config().unwrap();
        let opts = BindOptions::tlc();
        let mut binder = Binder::new(
            ir.clone(),
            &cfg,
            &opts,
            Arc::new(dive_value::Interner::new()),
            None,
            false,
        )
        .unwrap();
        binder.process_spec().unwrap();
        binder.build_evaluator().unwrap();
        let mut out = String::new();
        for (name, d) in binder.t.op_defs(ir.root()) {
            let op = name.rsplit('!').next().unwrap_or(&name);
            if NATURALS.contains(&op) {
                continue;
            }
            let level = binder.t.ev().scope(d).ok().and_then(|scope| {
                LevelCx::new(&binder.t)
                    .try_level(ir.def(d).body, &scope)
                    .ok()
            });
            let _ = writeln!(out, "{name} {level:?}");
        }
        out
    }

    /// The operators of `Naturals`, left out of [`levels`].
    const NATURALS: &[&str] = &[
        "Nat", "+", "-", "*", "^", "<", ">", "\\leq", "\\geq", "%", "\\div", "..",
    ];

    fn fixture(name: &str) -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/specs")
            .join(name)
            .join(format!("{name}.tla"))
    }

    /// The level bounds the copying substitution context computed before the
    /// shared one replaced it (#1734), on nested and parameterized instances
    /// and on fixtures with instances and level-dependent start-up.
    #[test]
    fn shared_substitution_context_keeps_the_levels() {
        let nested = write_specs("nested", &chain(4));
        let bound = write_specs(
            "bound",
            &[
                (
                    "Outer.tla".to_owned(),
                    "---- MODULE Outer ----\nEXTENDS Naturals\nCONSTANT K\nVARIABLE y\n\
                     St == y + 1\nI(p) == INSTANCE Inner WITH C <- p, v <- y\n\
                     L == INSTANCE Inner WITH C <- K, v <- y\n\
                     A == I(K)!Val\nD == L!Val\nF == L!Act\n\
                     Init == y = 0\nNext == y' = y\n===="
                        .to_owned(),
                ),
                (
                    "Inner.tla".to_owned(),
                    "---- MODULE Inner ----\nEXTENDS Naturals\nCONSTANT C\nVARIABLE v\n\
                     Val == LET W == C + 1 IN W\nAct == v' = v\n===="
                        .to_owned(),
                ),
            ],
        );
        let actual = [
            levels(&nested, "CONSTANT N = 1\nINIT Init\nNEXT Next\n"),
            levels(&bound, "CONSTANT K = 1\nINIT Init\nNEXT Next\n"),
            levels(&fixture("RoInstance"), "SPECIFICATION Spec\n"),
            levels(&fixture("SuPrintLevel"), "INIT Init\nNEXT Next\n"),
        ];
        let expected = [
            "CN Some(0)\nM!CN Some(0)\nM!R!CN Some(0)\nM!R!R!CN Some(0)\nM!R!R!R!CN Some(0)\n\
             M!R!R!R!Nx Some(2)\nM!R!R!R!Lv Some(0)\nM!R!R!Nx Some(2)\nM!R!R!Lv Some(0)\n\
             M!R!Nx Some(2)\nM!R!Lv Some(0)\nM!Nx Some(2)\nM!Lv Some(0)\n\
             Init Some(1)\nNext Some(2)\nLvl Some(0)\n",
            "St Some(1)\nI!Val Some(0)\nI!Act Some(2)\nL!Val Some(0)\nL!Act Some(2)\n\
             A Some(0)\nD Some(0)\nF Some(2)\nInit Some(1)\nNext Some(2)\n",
            "I!Init Some(1)\nI!Next Some(2)\nI!Spec Some(3)\nSpec Some(3)\n",
            "Print Some(0)\nPrintT Some(0)\nAssert Some(0)\nJavaTime Some(0)\nTLCGet Some(0)\n\
             TLCSet Some(0)\n:> Some(0)\n@@ Some(1)\nPermutations Some(0)\nSortSeq Some(0)\n\
             RandomElement Some(0)\nAny Some(0)\nToString Some(0)\nTLCEval Some(0)\n\
             NotConst Some(1)\nConst Some(1)\nInit Some(1)\nNext Some(2)\n",
        ];
        assert_eq!(actual, expected);
    }

    /// A definition is read outside an instance and inside it, where its
    /// constant stands for something else, in one computation (#2972).
    #[test]
    fn a_definition_has_a_level_for_each_substitution() {
        let text = |name: &str, body: &str| {
            let module = format!("---- MODULE {name} ----\n{body}\n====");
            (format!("{name}.tla"), module)
        };
        let files = [
            text(
                "M",
                "EXTENDS N\nVARIABLE x\nOv == x = 0\n\
                 T == INSTANCE N WITH C <- <>(x = 9)\nA == INSTANCE K WITH B <- x = 1\n\
                 Z == INSTANCE K WITH B <- []<>(x = 1)\n\
                 RECURSIVE R(_)\nR(n) == IF n THEN R(FALSE) ELSE D\n\
                 Q1 == D \\/ T!D\nQ2 == T!D \\/ D\nQ3 == D \\/ A!F\nQ4 == A!F \\/ D\n\
                 Q5 == A!F \\/ T!D\nQ6 == D \\/ D\nQ7 == R(TRUE) \\/ R(TRUE)\n\
                 Q8 == R(TRUE) \\/ T!D\nQ9 == A!F \\/ Z!F\nQA == Z!F \\/ D\nInit == x = 0\nNext == x' = x",
            ),
            text("N", "CONSTANT C\nE == C\nD == E \\/ E"),
            text(
                "K",
                "CONSTANT B\nJ == INSTANCE N WITH C <- B\nF == J!D \\/ J!D",
            ),
        ];
        let path = write_specs("substitutions", &files);
        let of = |constant: &str| {
            let cfg = format!("CONSTANT C {constant}\nINIT Init\nNEXT Next\n");
            let all = levels(&path, &cfg);
            let questions = all.lines().filter(|line| line.starts_with('Q'));
            questions
                .filter_map(|line| line.chars().rfind(char::is_ascii_digit))
                .collect::<String>()
        };
        assert_eq!(of("= TRUE"), "3311300333");
        assert_eq!(of("<- Ov"), "3311311333");
    }

    /// #1734: a chain of 30 instances over a shared extended constant binds
    /// at once. The copying context needed about three times the memory and
    /// time per level and did not finish.
    #[test]
    fn deep_instance_chain_over_a_shared_constant_binds_quickly() {
        let path = write_specs("deep", &chain(30));
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _ = tx.send(levels(&path, "CONSTANT N = 1\nINIT Init\nNEXT Next\n"));
        });
        let out = rx
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("binding a 30-level instance chain finishes within 10 s");
        assert!(out.contains("\nNext Some(2)\n"), "{out}");
        assert!(out.contains("\nLvl Some(0)\n"), "{out}");
    }
}
