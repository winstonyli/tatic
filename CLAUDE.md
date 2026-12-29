# tatic

`kind: experiment` (see VERSIONING.md). Version field: `[workspace.package]` in the root `Cargo.toml` (`0.18.0`, tagged `v0.1.0` to `v0.18.0`); no changelog: tag messages are
the history (`git tag -n99`).

- Main goals, in `ROADMAP.md` ("Goals"): a JIT on proved equivalence; a kernel that improves itself (mined rules, its
  own vocabulary); the KR&R tier of a cycle with a GPU model. Check new work and proposals against them.
- Findings and their measurements: `docs/tier-cycle/README.md`. Parked and deferred work: `PARKED.md`; its evidence cites
  findings by section name, not line (override of VERSIONING's `file:line`: that file's lines drift). Milestones: `ROADMAP.md`.
- Specs and plans (`docs/superpowers/`, tracked from 2026-10-17) start with front matter
  `status: draft | active | done | "superseded-by: <file>"`; it overrides any older "Status:" line in the body. `bash scripts/check/front_matter_check.sh` fails on one without it (no allowlist; `front_matter_check_check.sh` tests it).
- `ROADMAP.md` always names a current milestone. `bash scripts/check/roadmap_check.sh` fails when it names none, and when
  the check it runs, the user's global `~/.claude/checks/roadmap_check.sh` (beside the rule in `~/.claude/VERSIONING.md`),
  is absent (no allowlist; `roadmap_check_check.sh` tests it).
- `bash scripts/check/all.sh` runs every guard below (each `scripts/check/*_check.sh`) and fails on a guard with no `*_check_check.sh` test; run it before committing. `all.sh --tests` runs the guards' own tests (`scripts/check/all_test.sh` tests the runner).
- `bash scripts/check/doc_index_check.sh` fails when a one-file-per-section doc and its index disagree (`docs/tier-cycle/README.md`, `docs/related-work/README.md`): a file not linked once and in sorted order, a link that does not resolve, an empty file or one over 2000 lines, or a line count in an index entry (no allowlist; `doc_index_check_check.sh` tests it).
- `bash scripts/check/cite_check.sh` fails on a section cite that does not resolve (to a one-file-per-section doc, or
  `docs/<path>.md`, "Title" to one doc; each title of a list is checked) and on a mention of either one-file-per-section doc with no section, in every tracked `.md`, or `.rs`, `.sh`, `.toml` comment, outside the history and `scripts/check/` (no allowlist; `cite_check_check.sh` tests it). To point at such a doc as a whole, name its index, `README.md`. It also runs `path_cite_check.pl`, which fails on a backticked `crates/`, `scripts/`, `tools/` or `docs/` path that does not exist or is gitignored (build outputs under `target/` are skipped), in the same files (no allowlist; `path_cite_check_check.sh` tests it): fix the path, or write "(deleted in <commit>)" beside a path kept as history.
- `docs/TOUR.md` is the map of the codebase and its vocabulary (cites are `path#symbol`). A change that renames, moves,
  adds or removes a module, a stage of the data flow or a glossary term updates the tour in the same commit, and
  `bash scripts/check/tour_check.sh` must pass before committing it. The tour holds concepts and flow only: no measurements,
  dates or results (those live in `docs/tier-cycle/README.md`).
- `bash scripts/check/layout_check.sh` fails on a tracked `.patch` outside `docs/runs/<date>/patches/` and `docs/superpowers/spikes/`, on a sweep recipe (the sweep's output variable set) under `scripts/` or `tools/` outside `scripts/gate/arm_env.sh`, and on a tracked file under `scripts/` outside `check/` and `gate/`: scripts live in `check/` (guards and their `*_check_check.sh` tests) or `gate/` (the A/B gate, its summaries and tests); `scripts/check/layout_check_check.sh` tests it. A one-experiment script lives with its run, under `docs/runs/<date>/scripts/`.
- `bash scripts/check/script_header_check.sh` fails on a tracked script under `docs/runs/*/scripts/` without a header comment or docstring in its first four lines (no allowlist; `script_header_check_check.sh` tests it). That header is the script manifest: there is no separate index.
- `bash scripts/check/size_check.sh` fails on a tracked `.rs` file over 1000 lines (no allowlist; `scripts/check/size_check_check.sh` tests it). Run it before committing a change that adds to a large file.
- Test placement: a file's top-level test-only items (those carrying `#[test]` or `#[cfg(test)]`, and `mod *tests { }` blocks, counted from the first attribute line to the closing column-0 brace) live inline up to 299 lines in all; from 300 they go to `foo/tests.rs` (`foo/tests/` once it splits further). `bash scripts/check/test_placement_check.sh` fails on a tracked `.rs` file, other than a test file (under `tests/`, `testing/` or `benches/`, or named `tests.rs` or `*_tests.rs`), whose test-only items sum to 300 lines or more, flat `#[test]` functions and `#[cfg(test)]` helpers included (no allowlist; `scripts/check/test_placement_check_check.sh` tests it). Run it before committing a change that adds tests to a large file.
- A thread that checks or recurses deeply is spawned with `tatic_kernel::CHECK_STACK` (256 MB reserved), where a large `check_in` runs in place. `bash scripts/check/stack_literal_check.sh` fails on that size written as a number in a tracked `.rs` file under `crates/` (no allowlist; `scripts/check/stack_literal_check_check.sh` tests it).
- The gate stops the kernel at its work cap by unwinding (`tatic_kernel::within_work`). `bash scripts/check/catch_unwind_check.sh` fails on `catch_unwind` in a tracked `.rs` file under `crates/` outside test code (a column-0 `#[cfg(test)]` or `#[test]` item in a non-test file counts as test code, whatever other `#[cfg(..)]` it carries: `scripts/check/catch_unwind_sites.pl`, which does not blank block comments or raw strings, so an unbalanced brace in one inside a test item can hide the code after it) that `scripts/check/catch_unwind_allowlist.txt` does not list, on a listed file that no longer calls it (the list only shrinks), and on `panic = "abort"` in any profile (`scripts/check/catch_unwind_check_check.sh` tests it).
- A gate of church-bv is one row of `OP_INFO` (`rewrite/term.rs`) for the sites the guard counts. `bash scripts/check/op_site_check.sh` fails on an operator constant of church-bv in a `Node::Op(..)` pattern, a `matches!` test or a `[..].contains` list, in a tracked `crates/church-bv/` `.rs` file outside test code, beyond `scripts/check/op_site_allowlist.txt`'s count for the file (the list only shrinks), and, test code included, on a numeric operator id (`OP_INFO[<digit>`, `Node::Op(<digit>`, `op(<digit>`); construction lists (`classes.rs#STAGES`, the stream lists) and bare constants in `match` arms and `==` tests are not counted (`PARKED.md`) (`scripts/check/op_site_check_check.sh` tests it; the counter is `scripts/check/op_site_count.pl`).
- The source text is the prefix text of `docs/syntax.md`, the one home of its grammar. `bash scripts/check/surface_check.sh` fails on old surface syntax (a backslash lambda with a name list, or `rec NAME .. =`) in `README.md` and `docs/*.md` other than `docs/runs.md` (no allowlist: a legitimate prose hit tightens the pattern, with a row in `scripts/check/surface_check_check.sh`, which tests it).
- The gate is the one prover: a term is installed only on its `Verdict::Accepted`. `bash scripts/check/one_prover_check.sh` fails on any `tatic_kernel` path other than `CHECK_STACK` (and any `tatic_wasm` `encoding` path) in a tracked `.rs` file under `crates/tatic/src/` outside `gate.rs`, `gate/` and test code (`tests/`, `tests.rs`, `*_tests.rs`, `testing/`) (path carve-outs only, no allowlist; `scripts/check/one_prover_check_check.sh` tests it). A church-bv lemma is an entry of its job's theorem table (`Lemmas::prove`); the kernel has no scope API or `Free` for a lemma parameter to use.
- Long runs launch through `~/.claude/runs/run.ps1` (raw output in `%LOCALAPPDATA%\claude-runs\tatic`, one row each in
  `docs/runs.md`); `runs dir` (and `docs/runs/2026-10-12/scripts/kk.sh`, kept in place as the record the dated scripts source) then write into that run's folder. Curated rows behind the doc's sections are
  in `docs/runs/<date>/`. Pin a recorded run with `run.ps1 -Affinity CFF`, not `start /wait /affinity` in `-Command`;
  rows before 2026-10-30 launched that way (about 130 of them, e.g. `2026-10-29-s1-suite`) can show a false exit 0, so
  read the headline. `bash scripts/check/runs_table_check.sh` fails on a non-blank line of `docs/runs.md` that does not
  start and end with `|` (a row split by a CR or newline in a cell, or pasted with a diff's `+`), or whose cell count
  differs from the header's (a `|` left unescaped in a cell; `run.ps1` writes `\|`) (no allowlist;
  `runs_table_check_check.sh` tests it).
- An exe reads no file from its build tree, so a copied exe runs anywhere: data it needs is baked in (`include_str!`, as
  church-bv's held-out files are). `bash scripts/check/manifest_dir_check.sh` fails on `env!("CARGO_MANIFEST_DIR")` in a
  tracked `crates/` `.rs` file outside test files and `#[cfg(test)]` items (no allowlist; `manifest_dir_check_check.sh` tests it).
- An operator's value is `PrimOp::value`, the one function `eval`, the fold step's checker and the specialiser call.
  `bash scripts/check/row_value_check.sh` fails on `row().value` in a tracked `crates/` `.rs` file other than
  `crates/tatic/src/lang/term.rs` (no allowlist; `row_value_check_check.sh` tests it). It matches that one spelling on
  one line only: a let-bound row, or a row reached by name, is not seen.
- A decline at a condition is spelled `ensure(ok, why)` (`crates/tatic/src/jit/shape.rs`), the one home.
  `bash scripts/check/ensure_check.sh` fails on `.then_some(()).ok_or(Why::` (or `.ok_or(if `) in a tracked `crates/` `.rs` file
  other than `shape.rs` (no allowlist; `ensure_check_check.sh` tests it). It matches that spelling on one line only.
- A row whose operand is a frame slot says so in `Row::frame_slot` (tatic-wasm `machine.rs`), which the shape check and
  `Entry::locals` read. `bash scripts/check/frame_slot_check.sh` fails on a pattern naming both rows
  (`"local.get" | "local.set"`, either order, one line) in a tracked `crates/` `.rs` file (no allowlist;
  `frame_slot_check_check.sh` tests it).
- A table row instruction is built by `Ins::at`, `Ins::row`, `Ins::get`, `Ins::set` and `Ins::konst` (tatic-wasm
  `machine.rs`), the one home; the six deliberately ill-formed test rows use them too. `bash scripts/check/ins_row_check.sh`
  fails on an `Ins::Row { .. }` that builds a value (a literal row, or a local builder fn or closure) in a tracked
  `crates/` `.rs` file other than `machine.rs`, test code included; patterns do not count (no allowlist;
  `ins_row_check_check.sh` tests it; the classifier is `ins_row_sites.pl`). It cannot see a row built through another
  path (`Self::Row {` in an `impl Ins`, an alias, a macro body, `Ins :: Row` spaced), or `machine.rs` itself, and it
  wrongly flags a row pattern nested in another pattern (`Some(Ins::Row { .. }) =>`) or a literal in a block comment.
- Before rerunning an exe built at an older commit (a saved arm, a worktree build), read `git log <commit>..main` for
  fixes to the code it runs, and build with them when they keep answers. The b1 arm on 8482070's exes hung in
  `embeds` for 12 h after a5cb874 had fixed it (`docs/tier-cycle/`, "A join budget for the mines alone").
