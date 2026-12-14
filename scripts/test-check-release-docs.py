#!/usr/bin/env python3
"""Each failure class of check-release-docs.py, on small temporary trees."""

import contextlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

SPEC = importlib.util.spec_from_file_location(
    "check_release_docs", Path(__file__).with_name("check-release-docs.py")
)
CHECK = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = CHECK  # dataclasses look the module up
SPEC.loader.exec_module(CHECK)

DIVE_SHA = "a" * 40
SAIL_SHA = "b" * 40

CLEAN_DIVE = {
    "CHANGELOG.md": "# Changelog\n\n## Unreleased\n\n## 0.2.0\n\nFaster checks.\n\n"
    "## 0.1.0\n\nRun `dive check --strategy symbolic` (history, TODO).\n",
    "README.md": "# dive\n\n```sh\ncargo install dive-cli --locked\n```\n\nSince 0.1.0, dive is faster.\n",
    "crates/dive-api/README.md": "# dive-api\n\n[docs](https://docs.rs/dive-api/0.2.0/)\n",
    "docs/user/install.md": "# Install\n\nbase=https://github.com/jeffreykentjr/dive/releases/download/v0.2.0\n"
    "name=dive-v0.2.0-x86_64-unknown-linux-gnu\n\nAlso `aarch64-unknown-linux-gnu`.\n\n"
    "name=dive-v0.2.0-aarch64-apple-darwin\n",
    "docs/user/rust-api.md": '# Rust API\n\n```toml\n[dependencies]\ndive-api = "0.2"\n```\n',
    "skills/dive/SKILL.md": "# dive\n\nInstall with `cargo install dive-cli --locked`.\n",
    "docs/developer/release-performance-results.md": "# Performance\n\nHow fast dive 0.2.0 is.\n\n"
    "Compared with dive 0.1.0 it is faster.\n",
    "docs/developer/symbolic-preview.md": "# Preview\n\nRun `dive check --strategy symbolic`.\n",
    "docs/tlc-differences.md": "# Differences\n\nSymbolic proofs (`--strategy symbolic`) are not part of 0.2.0.\n",
    "book/src/index.md": "{{#include ../../docs/user/README.md}}\n",
    "docs/user/README.md": "# Overview\n\nCheck a model with `dive check`.\n",
}

CLEAN_SAIL = {
    "CHANGELOG.md": "# Changelog\n\n## 0.3.1\n\nSail 0.3.1 links D.I.V.E. 0.2.0.\n",
    "README.md": "# Sail\n\n```sh\ncargo +1.99.1 install sail-solve --version 0.3.1 --locked\n```\n\n"
    "Model checking on [D.I.V.E.](docs/temporal-jobs.md) 0.2.0.\n",
    "docs/install.md": "# Install\n\nStable `sail-solve 0.3.1` is on crates.io.\n\nVERSION=0.3.1\n",
    "docs/temporal-jobs.md": "# Temporal jobs\n\nSail links `dive-api` and `dive-ir` 0.2.0 from crates.io.\n",
    "docs/spec/temporal-jobs.md": "# Spec\n\nThe distribution links the native\nD.I.V.E. 0.2.0 library.\n",
    "docs/release-notes/0.3.0.md": "# 0.3.0\n\nSail 0.3.0 links D.I.V.E. 0.1.0.\n",
    "crates/sail-api/README.md": "# sail-api\n\n[API](https://docs.rs/sail-api/0.3.1/)\n",
    "crates/sail-kani/README.md": "# sail-kani\n\nNo version here.\n",
    "action/action.yml": "name: Sail\ninputs:\n  sail-version:\n    description: >-\n"
    "      Sail release.\n    required: false\n    default: \"0.3.1\"\n  archive:\n"
    "    default: \"\"\noutputs:\n  sail-version:\n    value: x\n",
    "docs/design/symbolic-check.md": "# Symbolic\n\n`sail runtime symbolic-check` preview.\n",
}


def write_tree(root, files):
    for name, text in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


class Trees(unittest.TestCase):
    """A clean dive, Sail, mesite and website tree for each test."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        base = Path(self.tmp.name)
        self.dive = base / "dive"
        self.sail = base / "sail"
        self.mesite = base / "mesite"
        self.website = base / "website"
        write_tree(self.dive, CLEAN_DIVE)
        write_tree(self.sail, CLEAN_SAIL)
        pins = {"dive": {"revision": DIVE_SHA}, "sail": {"revision": SAIL_SHA}}
        write_tree(self.mesite, {"src/data/docs.json": json.dumps(pins)})
        write_tree(self.website, {CHECK.WEBSITE_PIN: json.dumps({"revision": SAIL_SHA})})

    def tearDown(self):
        self.tmp.cleanup()

    def reset(self):
        self.tearDown()
        self.setUp()

    def run_check(self, *extra, full=True):
        argv = ["--root", str(self.dive), "--version", "0.2.0", "--previous", "0.1.0", *extra]
        if full:
            argv += [
                "--tag-commit", DIVE_SHA, "--mesite", str(self.mesite),
                "--sail", str(self.sail), "--sail-version", "0.3.1",
                "--sail-tag-commit", SAIL_SHA, "--website", str(self.website),
            ]  # fmt: skip
        return CHECK.run(CHECK.parse(argv))

    def kinds(self, findings):
        return sorted({(f.path, f.kind) for f in findings})

    def edit(self, root, name, old, new):
        path = root / name
        text = path.read_text()
        self.assertIn(old, text)
        path.write_text(text.replace(old, new))



class ReleaseDocsTests(Trees):
    def test_clean_tree_passes(self):
        self.assertEqual(self.run_check(), [])
        self.assertEqual(self.run_check(full=False), [])
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            argv = ["--root", str(self.dive), "--version", "0.2.0", "--previous", "0.1.0"]
            self.assertEqual(CHECK.main(argv), 0)

    # (a)
    def test_missing_changelog_section(self):
        self.edit(self.dive, "CHANGELOG.md", "## 0.2.0", "## 0.2.1")
        self.assertEqual(self.kinds(self.run_check()), [("CHANGELOG.md", "changelog")])

    def test_changelog_placeholders(self):
        for text in ("(re-measure on RC)", "numbers after RC", "TBD", "TODO: curate", "re-measured later"):
            with self.subTest(text=text):
                self.reset()
                self.edit(self.dive, "CHANGELOG.md", "Faster checks.", f"Faster checks {text}.")
                self.assertEqual(
                    self.kinds(self.run_check()), [("CHANGELOG.md", "changelog placeholder")]
                )

    def test_sail_changelog_section(self):
        self.edit(self.sail, "CHANGELOG.md", "## 0.3.1", "## Unreleased")
        self.assertEqual(self.kinds(self.run_check()), [("sail/CHANGELOG.md", "changelog")])

    # (b)
    def test_stale_versions(self):
        cases = [
            ("README.md", "cargo install dive-cli --locked", "cargo install dive-cli --version 0.1.0 --locked"),
            ("docs/user/install.md", "download/v0.2.0", "download/v0.1.0"),
            ("docs/user/install.md", "dive-v0.2.0-x86", "dive-v0.1.0-x86"),
            ("docs/user/install.md", "name=", "Tagged builds report `v0.1.0-0-g<hash>`.\nname="),
            ("docs/user/rust-api.md", 'dive-api = "0.2"', 'dive-api = "0.1"'),
            ("docs/user/rust-api.md", 'dive-api = "0.2"', 'dive-api = { version = "=0.1.0" }'),
            ("crates/dive-api/README.md", "dive-api/0.2.0/", "dive-api/0.1.0/"),
            ("skills/dive/SKILL.md", "`cargo install dive-cli --locked`", "`dive 0.1.0 (abc)`"),
            ("docs/developer/release-performance-results.md", "How fast dive 0.2.0", "How fast dive 0.1.0"),
        ]
        for name, old, new in cases:
            with self.subTest(file=name, new=new):
                self.reset()
                self.edit(self.dive, name, old, new)
                self.assertEqual(self.kinds(self.run_check()), [(name, "stale version")])

    # (e)
    def test_archive_targets(self):
        self.edit(self.dive, "docs/user/install.md", "name=dive-v0.2.0-aarch64-apple-darwin\n", "")
        self.assertEqual(
            self.kinds(self.run_check()), [("docs/user/install.md", "archive target")]
        )

    def test_archive_targets_match_the_release_workflow(self):
        root = Path(__file__).resolve().parents[1]
        workflow = (root / ".github/workflows/release.yml").read_text()
        spec = importlib.util.spec_from_file_location("package_release", root / "scripts/package-release.py")
        assert spec and spec.loader
        packager = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(packager)
        targets = tuple(line.split()[-1] for line in workflow.splitlines() if "- runner:" not in line and line.strip().startswith("target: "))
        self.assertEqual(targets, CHECK.ARCHIVE_TARGETS)
        self.assertEqual(packager.TARGETS, CHECK.ARCHIVE_TARGETS)

    def test_patch_release(self):
        # 0.2.1 after 0.2.0: version-bearing lines move to the patch, while the
        # `0.2` dependency line and the measured release on the results page stay.
        self.edit(self.dive, "CHANGELOG.md", "## 0.2.0", "## 0.2.1\n\nAdvisory fix.\n\n## 0.2.0")
        patch = ["--root", str(self.dive), "--version", "0.2.1", "--previous", "0.2.0"]
        stale = [
            ("crates/dive-api/README.md", "stale version"),
            ("docs/user/install.md", "stale version"),
        ]
        self.assertEqual(self.kinds(CHECK.run(CHECK.parse(patch))), stale)
        self.edit(self.dive, "crates/dive-api/README.md", "dive-api/0.2.0/", "dive-api/0.2.1/")
        self.edit(self.dive, "docs/user/install.md", "download/v0.2.0", "download/v0.2.1")
        self.edit(self.dive, "docs/user/install.md", "dive-v0.2.0-", "dive-v0.2.1-")
        self.assertEqual(CHECK.run(CHECK.parse(patch)), [])
        self.edit(self.dive, "docs/user/rust-api.md", 'dive-api = "0.2"', 'dive-api = "=0.2.0"')
        self.assertEqual(
            self.kinds(CHECK.run(CHECK.parse(patch))), [("docs/user/rust-api.md", "stale version")]
        )

    def test_prose_history_is_not_stale(self):
        # CLEAN_DIVE already says "Since 0.1.0" in the README and names
        # dive 0.1.0 outside the results page's lead paragraph.
        self.assertEqual(self.run_check(full=False), [])

    # (c)
    def test_unshipped_features(self):
        cases = [
            ("README.md", "Since 0.1.0", "Use `dive check --strategy occupancy`. Since 0.1.0"),
            ("docs/user/README.md", "`dive check`", "`dive check --strategy=compiled`"),
            ("CHANGELOG.md", "Faster checks.", "New `--strategy finite-induction`."),
            ("skills/dive/SKILL.md", "Install", "Put the worker in libexec/dive-symbolic. Install"),
        ]
        for name, old, new in cases:
            with self.subTest(file=name):
                self.reset()
                self.edit(self.dive, name, old, new)
                self.assertEqual(self.kinds(self.run_check()), [(name, "unshipped feature")])
        self.reset()
        self.edit(self.sail, "README.md", "# Sail", "# Sail\n\nRun `sail runtime symbolic-check`.")
        self.assertEqual(self.kinds(self.run_check()), [("sail/README.md", "unshipped feature")])

    def test_link_to_preview_section_is_unshipped(self):
        # A bullet that only links into the preview page still names it.
        self.edit(
            self.sail, "CHANGELOG.md", "Sail 0.3.1 links",
            "- Recheck [induction](docs/design/symbolic-check.md#recheck-induction).\n\nSail 0.3.1 links",
        )  # fmt: skip
        self.assertEqual(self.kinds(self.run_check()), [("sail/CHANGELOG.md", "unshipped feature")])

    def test_preview_pages_and_notes_may_name_unshipped_features(self):
        # symbolic-preview.md and symbolic-check.md are allowlisted, the
        # tlc-differences line says the feature is not part of the release,
        # and the 0.1.0 CHANGELOG section is history.
        self.assertEqual(self.run_check(), [])

    # (d)
    def test_mesite_dive_pin(self):
        self.edit(self.mesite, "src/data/docs.json", DIVE_SHA, "c" * 40)
        self.assertEqual(self.kinds(self.run_check()), [("mesite/src/data/docs.json", "pin")])

    def test_mesite_sail_pin(self):
        self.edit(self.mesite, "src/data/docs.json", SAIL_SHA, "c" * 40)
        self.assertEqual(self.kinds(self.run_check()), [("mesite/src/data/docs.json", "pin")])

    def test_abbreviated_tag_commit_matches(self):
        self.assertEqual(self.run_check("--tag-commit", DIVE_SHA[:12]), [])

    def test_website_sail_pin(self):
        self.edit(self.website, CHECK.WEBSITE_PIN, SAIL_SHA, "c" * 40)
        self.assertEqual(self.kinds(self.run_check()), [("website/" + CHECK.WEBSITE_PIN, "pin")])

    def test_sail_versions(self):
        cases = [
            ("README.md", "--version 0.3.1", "--version 0.3.0"),
            ("docs/install.md", "`sail-solve 0.3.1`", "`sail-solve 0.3.0`"),
            ("docs/install.md", "VERSION=0.3.1", "VERSION=0.3.0"),
            ("crates/sail-api/README.md", "sail-api/0.3.1/", "sail-api/0.3.0/"),
            ("action/action.yml", 'default: "0.3.1"', 'default: "0.3.0"'),
        ]
        for name, old, new in cases:
            with self.subTest(file=name, new=new):
                self.reset()
                self.edit(self.sail, name, old, new)
                self.assertEqual(self.kinds(self.run_check()), [("sail/" + name, "sail version")])

    def test_sail_names_the_paired_dive_release(self):
        # The 0.3.0 release notes name D.I.V.E. 0.1.0 as history.
        cases = [
            ("README.md", "(docs/temporal-jobs.md) 0.2.0", "(docs/temporal-jobs.md) 0.1.0"),
            ("docs/temporal-jobs.md", "`dive-ir` 0.2.0", "`dive-ir` 0.1.0"),
            ("docs/spec/temporal-jobs.md", "D.I.V.E. 0.2.0", "D.I.V.E. 0.1.0"),
        ]
        for name, old, new in cases:
            with self.subTest(file=name):
                self.reset()
                self.edit(self.sail, name, old, new)
                self.assertEqual(self.kinds(self.run_check()), [("sail/" + name, "stale version")])

    def test_sail_checks_run_before_the_sail_tag(self):
        argv = ["--root", str(self.dive), "--version", "0.2.0", "--previous", "0.1.0",
                "--sail", str(self.sail), "--sail-version", "0.3.1"]  # fmt: skip
        self.assertEqual(CHECK.run(CHECK.parse(argv)), [])

    def test_sail_readme_must_name_the_release(self):
        self.edit(self.sail, "README.md", "cargo +1.99.1 install sail-solve --version 0.3.1 --locked", "cargo build")
        self.assertEqual(self.kinds(self.run_check()), [("sail/README.md", "sail version")])

    def test_usage_errors(self):
        bad = [
            ["--version", "0.2", "--previous", "0.1.0"],
            ["--version", "0.2.0", "--previous", "0.2.0"],
            ["--version", "0.2.0", "--previous", "0.1.0", "--mesite", "x"],
            ["--version", "0.2.0", "--previous", "0.1.0", "--sail", "x"],
            ["--version", "0.2.0", "--previous", "0.1.0", "--website", "x"],
            ["--version", "0.2.0", "--previous", "0.1.0", "--tag-commit", "a" * 40,
             "--mesite", "x", "--sail-version", "0.3.1"],  # fmt: skip
            ["--version", "0.2.0", "--previous", "0.1.0", "--tag-commit", "v0.2.0"],
        ]
        for argv in bad:
            with self.subTest(argv=argv), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as caught:
                    CHECK.parse(argv)
                self.assertEqual(caught.exception.code, 2)


SYMBOLIC_GUIDE = """# Symbolic checking

Run `dive check Spec.tla --strategy auto`, `--strategy symbolic`,
`--strategy occupancy`, `--strategy compiled`, `--strategy finite-induction`
or `--strategy symbolic-path --path-bound 5`.

## Property proofs

Add `--property-proof Mutex`.

## Named induction

Call `dive_api::symbolic::source_obligations` from Rust.
"""

# dive 0.3.0 after 0.2.1: the strategies ship in process, so naming them is
# required and the 0.2 preview's surfaces are findings.
DIVE_0_3 = {
    "CHANGELOG.md": "# Changelog\n\n## 0.3.0\n\nSymbolic checking runs in process on Linux and macOS.\n"
    "It no longer needs Python, CUDD or `libexec/dive-symbolic`.\n\n"
    "## 0.2.1\n\nRun `pip install dd` (history).\n",
    "docs/user/rust-api.md": '# Rust API\n\n```toml\n[dependencies]\ndive-api = "0.3"\n```\n',
    "docs/user/symbolic.md": SYMBOLIC_GUIDE,
    "docs/user/README.md": "# Overview\n\nCheck a model with `dive check`, or see\n"
    "[symbolic checking](symbolic.md).\n",
    "book/src/SUMMARY.md": "# Summary\n\n- [Overview](index.md)\n- [Symbolic checking](symbolic.md)\n",
    "book/src/symbolic.md": "{{#include ../../docs/user/symbolic.md}}\n",
}
SAIL_0_3 = {
    "README.md": CLEAN_SAIL["README.md"] + "\n## Proof caching\n\nSail caches z3 and Verus results.\n\n"
    "## Witness recheck\n\n```sh\nsail runtime witness-recheck --dive /path/to/dive --module M.tla\n```\n",
    "docs/release-notes/0.3.1.md": "# 0.3.1\n\nRun `sail runtime symbolic-check --dive FILE`.\n",
    "book/src/release-0.3.1.md": "{{#include ../../docs/release-notes/0.3.1.md}}\n",
    "skills/sail/SKILL.md": "# Sail\n\n## Symbolic checks\n\nRun `sail runtime symbolic-check --session DIR`.\n",
}
MESITE_0_3 = {
    "src/content/guides/dive.md": "# dive\n\nInstall with `cargo install dive-cli`.\n",
    "src/content/blog/dive-0-2-0.md": "# dive 0.2.0\n\nThe symbolic worker needs CUDD.\n",
}


class Release03Tests(Trees):
    def setUp(self):
        super().setUp()
        write_tree(self.dive, DIVE_0_3)
        write_tree(self.sail, SAIL_0_3)
        write_tree(self.mesite, MESITE_0_3)
        write_tree(self.website, {"apps/cproof-site/src/copy/home.ts": "export const home = 'Proofs';\n"})

    def run_check(self, *extra, full=True):
        argv = ["--root", str(self.dive), "--version", "0.3.0", "--previous", "0.2.1", *extra]
        if full:
            argv += [
                "--tag-commit", DIVE_SHA, "--mesite", str(self.mesite),
                "--sail", str(self.sail), "--sail-version", "0.3.1",
                "--sail-tag-commit", SAIL_SHA, "--website", str(self.website),
            ]  # fmt: skip
        return CHECK.run(CHECK.parse(argv))

    def test_clean_0_3_tree_passes(self):
        # The 0.2 tree's `--strategy symbolic` notes, Sail's z3 and
        # witness-recheck sections, the removal note in the CHANGELOG, the
        # 0.2.1 section, Sail's release notes and the mesite blog all pass.
        self.assertEqual(self.run_check(), [])
        self.assertEqual(self.run_check(full=False), [])

    def test_rules_follow_the_dive_release(self):
        self.assertIs(CHECK.rules_for("0.2.1"), CHECK.RULES_0_2)
        self.assertIs(CHECK.rules_for("0.2.99"), CHECK.RULES_0_2)
        self.assertIs(CHECK.rules_for("0.3.0"), CHECK.RULES_0_3)
        self.assertIs(CHECK.rules_for("1.0.0"), CHECK.RULES_0_3)

    def test_strategies_ship_in_0_3(self):
        self.edit(self.dive, "README.md", "Since 0.1.0", "Use `dive check --strategy occupancy`. Since 0.1.0")
        self.edit(self.sail, "README.md", "# Sail", "# Sail\n\nRun `sail runtime source-obligations`.")
        self.assertEqual(self.run_check(), [])

    def test_removed_symbolic_surfaces(self):
        cases = [
            ("dive", "README.md", "Put the worker in libexec/dive-symbolic."),
            ("dive", "docs/user/install.md", "Then `pip install --only-binary=dd dd`."),
            ("dive", "docs/user/install.md", "Pin `dd==0.6.0`."),
            ("dive", "docs/user/symbolic.md", "The engine uses CUDD."),
            ("dive", "docs/user/symbolic.md", "Symbolic checking is Linux-only."),
            ("dive", "docs/user/symbolic.md", "The compiled strategy requires 64-bit Linux."),
            ("dive", "docs/user/symbolic.md", "Discharge obligations with z3."),
            ("dive", "CHANGELOG.md", "Symbolic checking runs on Linux only."),
            ("sail", "skills/sail/SKILL.md", "Pass `--dive FILE` too."),
            ("sail", "skills/sail/SKILL.md", "Use `--backend z3`."),
        ]
        for tree, name, line in cases:
            with self.subTest(file=name, line=line):
                self.reset()
                path = getattr(self, tree) / name
                text = path.read_text()
                anchor = "## 0.2.1" if name == "CHANGELOG.md" else None
                text = text.replace(anchor, f"{line}\n\n{anchor}") if anchor else text + f"\n{line}\n"
                path.write_text(text)
                label = "sail/" + name if tree == "sail" else name
                self.assertEqual(self.kinds(self.run_check()), [(label, "removed symbolic surface")])

    def test_sail_symbolic_check_page_is_user_facing(self):
        # A preview page under 0.2, the guide of a shipped command from 0.3.
        self.assertEqual(
            self.kinds(self.run_check()), []
        )
        self.edit(self.sail, "docs/design/symbolic-check.md", "preview.", "preview.\n\nPass `--dive FILE`.")
        self.assertEqual(
            self.kinds(self.run_check()), [("sail/docs/design/symbolic-check.md", "removed symbolic surface")]
        )

    def test_context_scoped_surfaces_outside_symbolic_sections(self):
        # z3, --dive and a Linux note under a heading that is not about
        # symbolic checking are not findings.
        self.edit(self.dive, "docs/user/install.md", "# Install", "# Install\n\nThe archive for Linux x86_64 and z3.\n")
        self.assertEqual(self.run_check(), [])

    def test_site_guides_and_pages(self):
        self.edit(self.mesite, "src/content/guides/dive.md", "Install", "Run the symbolic worker from libexec/dive-symbolic. Install")
        write_tree(self.website, {"apps/cproof-site/src/pages/sail.astro": "<p>Symbolic checks need CUDD.</p>\n"})
        self.assertEqual(
            self.kinds(self.run_check()),
            [
                ("mesite/src/content/guides/dive.md", "removed symbolic surface"),
                ("website/apps/cproof-site/src/pages/sail.astro", "removed symbolic surface"),
            ],
        )

    def test_removed_surfaces_are_not_checked_for_0_2(self):
        # A 0.2.x release still describes the preview's worker and CUDD.
        self.edit(self.mesite, "src/content/guides/dive.md", "Install", "The symbolic worker needs CUDD. Install")
        self.edit(self.dive, "CHANGELOG.md", "## 0.2.1\n", "## 0.2.2\n\nFixes.\n\n## 0.2.1\n")
        argv = ["--root", str(self.dive), "--version", "0.2.2", "--previous", "0.2.1",
                "--tag-commit", DIVE_SHA, "--mesite", str(self.mesite)]  # fmt: skip
        self.assertNotIn("removed symbolic surface", {f.kind for f in CHECK.run(CHECK.parse(argv))})

    def test_symbolic_guide_documents_every_strategy(self):
        for term in ("--strategy finite-induction", "--strategy symbolic-path", "--property-proof", "source_obligations"):
            with self.subTest(term=term):
                self.reset()
                self.edit(self.dive, "docs/user/symbolic.md", term, "something else")
                self.assertEqual(
                    self.kinds(self.run_check()), [("docs/user/symbolic.md", "symbolic docs")]
                )
        self.reset()
        # `--strategy symbolic-path` does not stand in for `--strategy symbolic`.
        self.edit(self.dive, "docs/user/symbolic.md", "`--strategy symbolic`,", "")
        self.assertEqual(self.kinds(self.run_check()), [("docs/user/symbolic.md", "symbolic docs")])

    def test_symbolic_guide_is_required_and_linked(self):
        (self.dive / "docs/user/symbolic.md").unlink()
        self.assertEqual(self.kinds(self.run_check()), [("docs/user/symbolic.md", "symbolic docs")])
        self.reset()
        self.edit(self.dive, "book/src/SUMMARY.md", "- [Symbolic checking](symbolic.md)\n", "")
        self.edit(self.dive, "docs/user/README.md", "(symbolic.md)", "(checking.md)")
        self.assertEqual(
            self.kinds(self.run_check()),
            [("book/src/SUMMARY.md", "symbolic docs"), ("docs/user/README.md", "symbolic docs")],
        )


if __name__ == "__main__":
    unittest.main()
