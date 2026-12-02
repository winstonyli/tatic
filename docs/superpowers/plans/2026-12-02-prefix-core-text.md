---
status: active
---
# Prefix core text (v1) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Replace tatic's ML-style infix surface syntax with one prefix text whose reader is the exact inverse of its
printer, migrate every source string once, and delete the old parser, printer and tests.

**Architecture:** the new reader and printer are written test-first in a throwaway spike worktree, as `syntax::prefix`,
beside the old parser. A converter in that worktree turns every old string into printed new text and accepts it only
when the hashes are equal. The feature branch then takes the converted corpus and moves `prefix` into
`crates/tatic/src/lang/syntax.rs` in place of the old code (commit 1). The docs and the guard follow (commit 2).

**Tech Stack:** Rust (`tatic` crate), bash guards under `scripts/check/`, `~/.claude/runs/run.ps1`.

**Spec:** `docs/superpowers/specs/2026-12-01-prefix-core-text-design.md` (approved; everything in it is settled: keyword
`lam`, REPL `:let NAME EXPR`, the `Names` side table, `let` as the printed redex, arity errors for partial or bare ops).

## Global Constraints

- Grammar, reserved words, printer rules, `Names` rules and the round-trip law are exactly the spec's "Design" section;
  this plan does not restate them.
- `ParseError { message, pos }` is unchanged; `pos` is the offending token's byte offset; `Display` stays "msg (at byte N)".
- `parse`, `print` and `crates/tatic/src/support/samples.rs#source` keep their names and signatures.
- `parse` and `print` recurse per nesting level, spawn nothing, have no depth limit. A site that builds a long chain
  parses on a `tatic_kernel::CHECK_STACK` thread (`big()` in `crates/tatic/src/proof/tests/gate.rs`, or its own).
- No shim, no old parser after commit 1; no `.rs` file compares to an old hash after the spike.
- `.rs` comments holding old notation stay as written; dated records (specs, plans, spikes, `docs/runs/`,
  `docs/tier-cycle/`, `docs/related-work/`, `docs/decisions/`) stay as written.
- Work in a new worktree made with superpowers:using-git-worktrees (never an existing one under `.claude/worktrees/`);
  `export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-prefix"` in every shell; `-j 10`.
- A test, build or run over about a minute goes through
  `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind gate -Name <name> -Affinity CFF -Command "<cmd>"`
  (memory-capped; its row lands in that worktree's `docs/runs.md` and is committed with the commit it belongs to).
  Targeted `cargo test` of seconds runs bare only after the target dir is warm; any step whose rebuild exceeds a
  minute goes through run.ps1. The whole suite runs once per commit.
- Never `cargo fmt`; never push, tag or bump; commit with explicit pathspecs after `git diff --stat`; each commit message
  ends with the attribution line the executing session's system reminder gives.
- Python never reads stdin: write a script file, run `python -P f.py < /dev/null`. Repeat this in every subagent brief.
- Tiers: every task's implementer and per-task reviewer is Sonnet (each has open decisions); the one final
  whole-branch review is Opus (the branch is far over 300 changed lines).
- The spec flips to `status: active` and this plan is committed with `status: active` in commit 1; both flip to `done`
  in commit 2.

## Review Focus

- **Deep chains on an ordinary thread.** A 10 000-deep left-nested `add` chain reads and prints on a `CHECK_STACK`
  thread (T1). `per_instance.rs`'s 301-term `huge_sum` on a bare test thread is checked by the suite runs (T3 Step 6, T4
  Step 4); on overflow wrap it in `big()` or its own `CHECK_STACK` thread.
- **Empty and whitespace-only input.** `""` and `"   "` are errors at `pos` = input length, not a panic. Test in T1.
- **Non-ASCII in an atom.** `(lam (x) é)` is "bad atom" at byte 9; no slicing panic inside a multi-byte char. Test in T1.
- **Names that are not NAMEs.** A `Names` entry with a space or a paren (`"a b"`, `"("`) falls back like a reserved
  one, so printed text always reads back. Test in T1.
- **A REPL name defined twice.** `:let x 5` then `:let x (add x 1)` nests two lets; the later shadows and `x` is 6.
  Test in T4.

## End-state fit

| File | Target | Replaces | Deletes |
|---|---|---|---|
| `crates/tatic/src/lang/syntax.rs` | `parse`, `parse_named`, `print`, `print_named`, `Names`, `is_name`; module docs link `docs/syntax.md` | precedence parser, lexer, `print_at` | `Token`, `lex`, `Parser` and `parse_expr`..`parse_atom`, `fresh_name`, `op_symbol`, `op_prec`, six sugars, `let .. in`, unary-minus folding, the `#i` free-var spelling |
| `crates/tatic/src/lang/syntax/tests.rs` | table tests plus 10 kept evaluation tests | old-grammar tests | 22 precedence, sugar, folding and old round-trip tests (T3) |
| `crates/tatic/tests/syntax_fuzz.rs` | hash law plus `Names` law, two redex arms | hash-only round trip | old doc comment on precedence traps |
| `crates/tatic/src/bin/repl.rs` | `:let NAME EXPR`, `let_command`, `with_bindings` as nested `(let ..)`, `apply_hint`, loop on a `CHECK_STACK` thread | `let NAME = EXPR` detection | `parse_top_level_let`, its 4 tests and the old `with_bindings` test |
| 24 corpus files (T2 table), `crates/tatic/src/testing/test_corpus.rs#expand_shorthand` | prefix strings | old strings | old strings, `r"..."` raw markers on them |
| `crates/tatic/src/bin/demo.rs`, `crates/tatic/src/jit/flow_probe_tests.rs` | `(add n 1)`; a parse failure panics | `n + 1`; `PARSE-FAIL` and continue | the `continue` path |
| `docs/syntax.md` | one home of grammar, reserved words, round-trip law, `lam` choice, REPL | ML grammar prose | sugar list, precedence notes, `let`-is-sugar claim |
| `docs/TOUR.md`, `README.md`, `docs/proven.md`, `docs/types.md`, `PARKED.md`, `ROADMAP.md` | new notation, `Names` glossary term, v0.15 line | old prose | "REPL hint bug" entry, "No milestone is open." |
| `scripts/check/surface_check.sh`, `scripts/check/surface_check_check.sh`, `CLAUDE.md` line | guard | nothing | nothing |
| `docs/superpowers/spikes/<date>-prefix-converter-spike.patch` | converter record | nothing | spike worktree (left for the user to remove) |

## Tasks

### T1: Reader and printer, test-first (spike worktree) — Sonnet

**Files:**
- Create (spike branch `spike-prefix-convert`, worktree `<repo-parent>/tatic-spike` (the `<spike>` of T3) from `main`, made per Global Constraints): `crates/tatic/src/lang/syntax/prefix.rs`,
  `crates/tatic/src/lang/syntax/prefix/tests.rs`
- Modify (spike): `crates/tatic/src/lang/syntax.rs` (add `pub mod prefix;`), `crates/tatic/tests/syntax_fuzz.rs`

**Interfaces (Produces, in `syntax::prefix`; T3 moves them to `syntax` unchanged):**
- `#[derive(Debug, Clone, Default, PartialEq, Eq)] pub struct Names(pub Vec<String>);` (field public: the integration
  fuzz test builds one)
- `pub fn parse_named(store: &mut TermStore, src: &str) -> Result<(Hash, Names), ParseError>`
- `pub fn parse(store: &mut TermStore, src: &str) -> Result<Hash, ParseError>` (= `parse_named(..).map(|p| p.0)`)
- `pub fn print_named(store: &TermStore, h: Hash, names: &Names) -> String` (panics on a free `Var`)
- `pub fn print(store: &TermStore, h: Hash) -> String` (= `print_named(store, h, &Names::default())`)
- `pub fn is_name(s: &str) -> bool`: matches NAME and is not reserved (`lam rec if let` and every `PrimOp::ALL` name)
- `ParseError` is the existing `syntax::ParseError` (imported, not redefined).

- [ ] **Step 0: Warm the target dir** (cold, `$LOCALAPPDATA/cargo-targets/tatic-prefix` does not exist yet): run.ps1
  `-Kind gate -Name prefix-warm -Affinity CFF -Command "cargo test -p tatic --no-run -j 10"` in the spike worktree, and
  again in T3 Step 1's feature worktree (`prefix-warm-feature`).
- [ ] **Step 1: Stub the six items** with `todo!()` bodies so the tests below compile.
- [ ] **Step 2: Write the table tests** in `prefix/tests.rs`. Helper `fn h(src) -> (TermStore, Hash)` parses or panics
  naming `src`. Tests and exact assertions:
  - `rejects_each_bad_spelling`: table `(src, Option<pos>)`; each `parse` is `Err`, and `pos` equals when `Some`:
    `("(lam (add) add)", Some(6))`, `(";", Some(0))`, `("(lam (x) (add x))", None)`, `("(lam (x) add)", Some(9))`,
    `("x", Some(0))`, `("(lam (y) x)", Some(9))`, `("1 2", Some(2))`, `("1)", Some(1))`, `("+5", Some(0))`,
    `("-", Some(0))`, `("--5", Some(0))`, `("1_000", Some(0))`, `("-5x", Some(0))`,
    `("-9223372036854775809", Some(0))`, `("9223372036854775808", Some(0))`, `("(lam (x) (x))", None)`, `("()", None)`,
    `("(add 1 2", Some(8))`, `("", Some(0))`, `("   ", Some(3))`, `("(lam (x) é)", Some(9))`, `("(let (x x) x)", Some(8))` (a binder is not in scope in its own value).
  - `accepts_spellings_the_printer_does_not_emit`: each pair reads to one hash: `("((lam (x) (add x 1)) 5)",
    "(let (x 5) (add x 1))")`, `("(lam (f g x) (f(g x)))", "(lam (f g x) (f (g x)))")`, `("\t(add\n1\r\n2) ", "(add 1 2)")`,
    `("(lam () 5)", "5")`, `("(lam (x) (lam (y) x))", "(lam (x y) x)")`, `("(rec f (x) (lam (y) x))", "(rec f (x y) x)")`.
  - `printer_rows`: `print(parse(s)) == s` for `(lam (v0) (let (v1 v0) v1))`, `(let (v0 5) v0)`,
    `(let (v0 5) (lam (v1) v1))`, `(lam (v0) ((let (v1 v0) (lam (v2) (v1 (v1 v2)))) 5))`, `(rec v0 (v1 v2) (v0 v1 v2))`,
    `(rec v0 () v0)`, `(if 1 -5 -9223372036854775808)`, `(lam (v0 v1) (v0 (v1 v0) 3))`.
  - `names_fall_back_in_scope_order`: `print_named(parse(src), Names(n)) == want` for `("(lam (x y) y)", ["v1"],
    "(lam (v1 v1_1) v1_1)")`, `("(lam (x y z) (x y z))", ["a","a","v1"], "(lam (a v1 v2) (a v1 v2))")`,
    `("(lam (x y z) z)", ["x","v2","add"], "(lam (x v2 v2_1) v2_1)")`, `("(lam (x) x)", ["a b"], "(lam (v0) v0)")`,
    `("(lam (x) x)", ["("], "(lam (v0) v0)")`, `("(lam (x) x)", ["x","y"], "(lam (x) x)")`.
  - `names_are_in_term_order`: `parse_named("(let (x (lam (a) a)) (lam (b) (x b)))").1 == Names(["x","b","a"])` and
    `print_named` of that hash with those names returns the same string; `parse_named("(rec f (n) (f n))").1 ==
    Names(["f","n"])`.
  - `de_bruijn_indices_by_hand`: equal to `TermStore` builds: `(lam (x x) x)` and `(lam (x) (lam (x) x))` are
    `abs(abs(var 0))`; `(lam (x y) x)` is `abs(abs(var 1))`; `(lam (w) ((let (v0 5) (lam (v1) (add v0 v1))) w))` is
    `abs(app(app(abs(abs(prim(Add, var 1, var 0))), lit 5), var 0))`; `(rec f (a b) (f b a))` is
    `rec(abs(abs(app(app(var 2, var 0), var 1))))`; `-9223372036854775808` is `lit(i64::MIN)`;
    `(lam (f) (f -9223372036854775808))` is `abs(app(var 0, lit(i64::MIN)))`.
  - `printing_a_free_variable_panics`: `#[should_panic]`, `print` of `Term::Var(2)`.
  - `deep_chains_read_and_print_on_a_check_stack_thread`: on a `tatic_kernel::CHECK_STACK` thread, a 10 000-deep
    `(add (add .. 1) 1)` built iteratively parses, and `print` of it equals the input.
- [ ] **Step 3: Extend `syntax_fuzz.rs`** (import from `tatic::lang::syntax::prefix` for now). `gen_term`'s match goes
  from `rng.below(5)` to `rng.below(7)`: arm 5 builds `app(abs(b), v)` with `v` at `scope`, `b` at `scope + 1`; arm 6
  builds that redex applied to one more `gen_term` at `scope`. `random_names(rng) -> Names`: length `rng.below(12)`,
  each drawn from `["x","y","f","_a","v0","v1","v1_1","add","lam","let","rec","if","lt","a b"]`. In
  `syntax_round_trips_random_terms` (3000 seeds, same seed formula), per seed assert: `parse(fresh, print(h)) == h`;
  `print(fresh, h) == print(s, h)`; with `n = random_names`, `s1 = print_named(h, n)`, `(h2, n2) = parse_named(fresh2, s1)`,
  `h2 == h` and `print_named(fresh2, h2, &n2) == s1`. Rewrite the file's doc comment to describe these two laws.
- [ ] **Step 4: Run and see them fail.** `cargo test -p tatic --lib lang::syntax::prefix -j 10` and
  `cargo test -p tatic --test syntax_fuzz -j 10`. Expected: FAIL, panics "not yet implemented".
- [ ] **Step 5: Implement** the reader (descends tokens directly; a token is a byte span; atom classification in the
  spec's three steps; `Names` gathered with an accumulator, a `let`'s value names buffered until its body is read) and
  the printer (spec "Printer" and "Names", node by node).
- [ ] **Step 6: Run both commands again.** Expected: PASS (all T1 tests; fuzz 3000 seeds).
- [ ] **Step 7: Commit on the spike branch** (throwaway, never merged): `git add` the four files; message
  `spike: prefix reader and printer (syntax::prefix)`. No guards: this branch is not merged.

### T2: Converter and corpus conversion (spike worktree) — Sonnet

**Files (spike):** Modify `crates/tatic/src/lang/syntax.rs` (instrumented old parser, parse log); Create
`crates/tatic/src/lang/syntax/convert.rs` (`#[cfg(test)]`); Modify every corpus file below.

**Interfaces:**
- Consumes: T1's `prefix::{parse_named, print_named, Names}`.
- Produces (spike only, kept in the spike patch): `pub fn parse_old_named(store: &mut TermStore, src: &str) ->
  Result<(Hash, Vec<String>), ParseError>`, the old parser returning binder names in term order: `a > b` and `a >= b`
  give `b ++ a`; `a != b` gives `a ++ b`; `&&`/`||` give `lhs ++ rhs`; `-e` and `!e` give `e`'s; `let x = v in b` gives
  `[x] ++ b ++ v`. And `syntax::parse` appends `"{hash}\n"` to the file named by env `TATIC_PARSE_LOG` when it is set,
  whichever reader it calls (the hook stays through Step 4's swap).

The corpus, from a scan of string literals outside comments that hold `then`, `rec NAME .. =`, `\NAME .. .` or
`let NAME =` (heuristic, a few labels included; the converter's own report is the count of record): 319 literals in 24
files. `crates/tatic/`: `benches/proofs.rs` 2, `src/bin/demo.rs` 3 (+ `"n + 1"`), `src/jit/compile/tests.rs` 12,
`src/jit/flow_probe_tests.rs` 38, `src/jit/lower_wat.rs` 2, `src/jit/over_application_tests.rs` 6, `src/jit/shape.rs` 3,
`src/jit/specialise/tests.rs` 16, `src/jit/tail_rule_tests.rs` 2, `src/jit/tests.rs` 20, `src/lang/eval.rs` 2,
`src/proof/tests/baseline.rs` 1, `capturing.rs` 12, `closures.rs` 43, `gate.rs` 43 (+ `"3 + 4"`), `gate_mutants.rs` 4,
`loop_form.rs` 9, `modules.rs` 13, `per_instance.rs` 17, `toy_table.rs` 5, `universal.rs` 8,
`src/support/samples.rs` 24, `src/testing/test_corpus.rs` 29, `tests/golden_wat.rs` 5. Not converted here:
`syntax.rs` and `syntax/tests.rs` (T3), `bin/repl.rs` (T4). The spec's caller grep (`parse`, `source(`, `syntax::{`,
`expand_shorthand`, `uncompiled`/`compiled`/`lowered`/`parsed`) finds 27 files: these 24, `repl.rs`, and two with no
source literal (`jit/op_table_tests.rs` has its own builder named `source`; `verify/spec_check/tests.rs` only a test
name). `tests/compile_fuzz.rs` only prints (closed terms, in failure messages).

Hand-handled sites (spec Migration steps 2-3):
- Format sites: `samples.rs:87,99-103,115-119`; `per_instance.rs:274,306,335,353,390,404,484-485,494,517`; `compile/tests.rs:488,819-820`;
  `closures.rs:600,613,645-647,661,673-675,806-810,819`; `gate.rs:109-132` (`if_chain_src`, `right_mod_chain`, `left_mod_chain`), `272`
  (`" * b".repeat(k)` becomes a nested `mul` built iteratively), `565`, `611-616` (`seq`, `join(" + ")`), `753-757`
  (`nested_dispatch_src`), `813-814`, `885`, `890`; `specialise/tests.rs:416-420` (129 terms, `join(" + ")`). `+`, `*` and `%`
  chains become left-nested (or, for `right_mod_chain`, right-nested) terms built in a loop; `>`/`>=` swap to `lt`/`le`.
  `gate.rs:565`, `885` and `890` already parse inside `big()`; keep it so.
- `expand_shorthand` (`test_corpus.rs:144-147`): replacement texts become
  `(rec f (n acc) (if (le n 0) acc (f (sub n 1) (mul n acc))))` and
  `(rec g (b c d) (if (le b 0) (add c d) (g (sub b 1) (add c 1) d)))`. Users converted by hand around the placeholders:
  `test_corpus.rs:149-178` (13 rows), `jit/specialise/tests.rs` (8 hits), `jit/tests.rs:912-914`,
  `jit/over_application_tests.rs:65`. `verify/spec_check/tests.rs` hits are comments; church-bv's `classes.rs` is unrelated.

- [ ] **Step 1: Instrument the old parser** (`parse_old_named`, the log hook) and write
  `convert::convert_corpus`, an `#[ignore]` test over `const FILES: &[&str]` (the 24 files). Per literal: if
  `parse_old_named` succeeds and the printed text differs, `new = print_named(old_hash, Names(old_names))`; accept iff
  `parse_named(new) == (old_hash, Names(old_names))`; write accepted text back in place as a plain `"..."` literal.
  Report per file: converted, unchanged, failed (with the string). `const HAND: &[(&str, &str, &str)]` holds
  `(old, new, "shadowed" | "reserved")` rows; a shadowed row must give the old hash and the converter's `Names`, a
  reserved row the old hash. Literals with `{` (format templates) fail to parse and are left for Step 3.
- [ ] **Step 2: Log the old corpus's hashes** (before any conversion):
  through run.ps1, name `prefix-hashlog-old`, command (cmd has no `VAR=x cmd` prefix)
  `set TATIC_PARSE_LOG=%CARGO_TARGET_DIR%\parse-old.log&& cargo test -p tatic -j 10 -- --skip lang::syntax --skip syntax_round_trips`. Expected: exit 0, a non-empty log.
  Then a second run appending to the same log, name `prefix-hashlog-old-ign`:
  `cargo test -p tatic --lib -j 10 -- --ignored measure_gate_costs` (the `gate.rs:272` mul chains live in an ignored test).
- [ ] **Step 3: Run the converter**: `cargo test -p tatic --lib convert_corpus -j 10 -- --ignored --nocapture`.
  Expected: every failure is in `HAND`, the Format sites list, or is added to that list (the list is a floor; the
  converter's `{`-failure report is the authority). Read the diff: a converted literal that is
  not source (a label or message that happened to parse) is reverted. Then convert the hand-handled sites above.
- [ ] **Step 4: Swap the spike's `parse` to `prefix::parse`** (old parser kept only as `parse_old_named`) and log again:
  run.ps1 name `prefix-hashlog-new`, same command with `parse-new.log`, plus the same ignored run as Step 2
  (name `prefix-hashlog-new-ign`, appending to `parse-new.log`). Expected: exit 0, and
  `diff <(sort -u parse-old.log) <(sort -u parse-new.log)` prints nothing. A difference names a site to fix.
- [ ] **Step 5: Completeness grep**: `grep -rnE '[\\][a-z_][a-z0-9_ ]*\.| then |rec [a-z_][a-z0-9_ ]* =' crates/tatic
  --include=*.rs` lists only comments, `syntax.rs`, `syntax/tests.rs`, `repl.rs` and `convert.rs`, plus the three `then`
  identifiers at `verify/typing/tests.rs:255`, `verify/decompile/tests.rs:222` and `jit/compile.rs:258`; Step 4's equal
  hash logs is the real completeness test.
- [ ] **Step 6: Commit on the spike branch** (converter, instrumented parser, converted corpus, the two `docs/runs.md`
  rows): `spike: corpus converted; old and new hash logs equal`. The record is written in T3 Step 1:
  `git -C <spike> diff main -- crates/tatic/src/lang/syntax.rs crates/tatic/src/lang/syntax/convert.rs >
  docs/superpowers/spikes/<today>-prefix-converter-spike.patch`, run in the feature worktree (the patch holds `HAND`,
  so the shadowed and reserved-name strings are listed in it, as the spec asks).

### T3: Swap the reader in (feature worktree, no commit) — Sonnet

**Files:** Modify `crates/tatic/src/lang/syntax.rs` (replace whole), `crates/tatic/src/lang/syntax/tests.rs` (rewrite),
`crates/tatic/tests/syntax_fuzz.rs`, `crates/tatic/src/bin/demo.rs`, `crates/tatic/src/jit/flow_probe_tests.rs`, the 24
corpus files; Create the spike patch.

**Interfaces:** Consumes T1's six items, now at `tatic::lang::syntax::{Names, parse, parse_named, print, print_named,
is_name}`.

- [ ] **Step 1: Make the feature worktree** (branch `prefix-core-text` from `main`). Bring the corpus over:
  `git -C <spike> diff main -- crates/tatic ':!crates/tatic/src/lang/syntax.rs' ':!crates/tatic/src/lang/syntax'
  ':!crates/tatic/tests/syntax_fuzz.rs' | git apply`, and the spike's `docs/runs.md` rows the same way. Write the spike
  patch (command in T2 Step 6).
- [ ] **Step 2: Replace `syntax.rs`** with the spike's `prefix.rs` body (`ParseError` and its impls kept), module docs
  cut to a short paragraph linking `docs/syntax.md` for the grammar, reserved words and the law. Nothing of the old
  file remains (End-state fit row 1).
- [ ] **Step 3: Rewrite `syntax/tests.rs`**: T1's tests (imports `super::*`), plus these kept evaluation tests with
  their assertions unchanged and strings: `literal` `"42"`; `comparison_and_if` `"(if (lt 1 2) 10 20)"`;
  `lambda_application_and_last_param_is_innermost` `"(lam (x y) (sub x y))"`; `let_binding` `"(let (x 5) (add x 1))"`;
  `shadowing_resolves_to_the_innermost_binder` `"(lam (x) (lam (x) x))"`; `factorial_matches_the_hand_built_term_exactly`
  `"(rec f (n) (if (le n 1) 1 (mul n (f (sub n 1)))))"`; `gcd_two_params_matches_the_hand_built_term_exactly` and
  `compiles_and_runs_through_the_jit_like_any_hand_built_term` `"(rec f (a b) (if (eq b 0) a (f b (mod a b))))"`;
  `higher_order_let_chain_evaluates_like_the_inlined_sample`
  `"(let (inc (lam (y) (add y 1))) (let (twice (lam (f x) (f (f x)))) (twice inc 5)))"`;
  `a_single_let_around_a_closure_still_compiles` `"(let (twice (lam (f x) (f (f x)))) (twice (lam (y) (add y 1)) 5))"`.
  Deleted (22 of today's 32): `printing_a_free_variable_does_not_panic` (now T1's should-panic test), `arithmetic_precedence`,
  `unary_minus_on_a_literal_evaluates_as_negation`, `greater_than_desugars_correctly`,
  `greater_or_equal_desugars_correctly`, `not_equal_desugars_correctly`, `logical_not_is_correct_for_any_truthy_operand_not_just_a_clean_bit`,
  `logical_and_full_truth_table_and_short_circuits`, `logical_or_full_truth_table_and_short_circuits`,
  `logical_operator_precedence`, `bare_ampersand_or_pipe_is_a_lex_error`, `unbound_variable_is_a_parse_error`,
  `trailing_input_is_a_parse_error`, `unclosed_paren_is_a_parse_error` (the last three are T1 table rows),
  `round_trips_arithmetic_with_mixed_precedence_and_right_nesting`, `round_trips_if_lambda_application_and_rec`,
  `round_trips_an_application_argument_that_is_itself_an_application`, `round_trips_a_zero_arity_rec` (covered by
  `printer_rows` and the fuzz), `a_negative_literal_round_trips_exactly`, `unary_minus_folds_only_a_literal_operand`,
  `out_of_range_literals_are_rejected`, `a_negative_literal_argument_is_parenthesised`.
- [ ] **Step 4: Fuzz, demo, flow probe.** `syntax_fuzz.rs` = the spike's version importing from
  `tatic::lang::syntax`. `demo.rs:61-63`: `parse(&mut store, "(add n 1)")`, message names `(add n 1)`.
  `flow_probe_tests.rs:57`: `parse(..).unwrap_or_else(|e| panic!("S2 {name}: {src}: {e}"))`, no `continue`.
- [ ] **Step 5: Targeted tests.** `cargo test -p tatic --lib lang::syntax -j 10` and
  `cargo test -p tatic --test syntax_fuzz --test golden_wat -j 10`. Expected: PASS.
- [ ] **Step 6: The 12 ignored tests** through run.ps1 (each over a minute is possible):
  `prefix-ignored`: `cargo test -p tatic --lib -j 10 -- --ignored closure_widths_agree_along_every_flow_probe
  measure_gate_costs op_table_agrees_at_n64_on_all_edges op_table_agrees_at_n8_exhaustive print_baseline_rows
  print_membership_rows print_verdict_rows random_well_typed_modules_agree_long time_doubling_12 time_targets`;
  `prefix-ignored-cachegrind`: same with the one name `measure_cachegrind GATE_D=8` (a filter argument, as `gate.rs` documents);
  `prefix-ignored-stack`: `measure_stack_2mb` alone (an overflow aborts the exe). Expected: exit 0 for all three, and
  no `PARSE-FAIL` line anywhere.

### T4: REPL, commit-1 docs, commit 1 — Sonnet

**Files:** Modify `crates/tatic/src/bin/repl.rs`, `docs/TOUR.md`, `README.md`, `ROADMAP.md`, the spec's front matter;
add this plan with `status: active`.

**Interfaces (in `repl.rs`):**
- `fn let_command(line: &str) -> Option<Result<(String, String), String>>`: `None` unless `line` is `:let` followed by
  whitespace; `Some(Err(msg))` for a name failing `syntax::is_name` or an empty EXPR; else `Some(Ok((name, expr)))`.
- `fn with_bindings(bindings: &[(String, String)], tail: &str) -> String`: nested `(let (NAME EXPR) ..)`.
- `fn apply_hint(store: &TermStore, h: Hash) -> String`: `format!("({} 1 2)", syntax::print(store, h))`.

- [ ] **Step 1: Write the failing tests** (replacing the 5 old ones: the four `parse_top_level_let` tests by the
  `let_command` tests, `context_prefixes_every_binding_in_order` by the `with_bindings` assertion on the nested
  `(let (x 5) ..)` output): `let_command(":let x 5") == Some(Ok(("x","5")))`;
  `let_command(":let inc (lam (y) (add y 1))") == Some(Ok(("inc","(lam (y) (add y 1))")))`;
  `let_command(":let add 5")`, `let_command(":let 1x 5")` and `let_command(":let x")` are `Some(Err(_))`;
  `let_command("(add 1 2)")` and `let_command(":letx 5")` are `None`;
  `with_bindings(&[("x","5"),("y","(add x 1)")], "(mul y 2)") == "(let (x 5) (let (y (add x 1)) (mul y 2)))"`;
  `a_name_defined_twice_shadows`: `with_bindings(&[("x","5"),("x","(add x 1)")], "x")` parses and evaluates to 6;
  `apply_hint_reads_back`: for `(lam (x y) (add x y))`, `(rec f (n) n)` and `(if 1 (lam (x) x) (lam (x) x))`,
  `syntax::parse(apply_hint(..))` is `Ok`. Run `cargo test -p tatic --bin repl -j 10`: FAIL (missing functions).
- [ ] **Step 2: Implement**; `main`'s loop moves into a function run on a `tatic_kernel::CHECK_STACK` thread; `:env`
  prints `:let NAME EXPR` per binding; help shows the prefix forms and `:let`; module docs describe `:let`. Run the
  Step 1 command: PASS.
- [ ] **Step 3: Docs.** `docs/TOUR.md`: line 21 and 30 ("parser" stays; say "reader and printer"), line 63
  (`syntax_fuzz.rs`: the reader-printer laws), line 78 (data flow step 1: prefix text is read into terms; `let` is the
  printed redex, not sugar), line 126 (Eta step: `(lam (x1 .. xn) (R x1 .. xn))`), and a glossary term
  ``- **Names**: binder names kept beside a term, one per binder occurrence in term order; hash-consing ignores them. `crates/tatic/src/lang/syntax.rs#Names` ``.
  `README.md`: line 72 demo paragraph and line 102 `syntax.rs` row (a prefix text, reader the printer's inverse).
  `ROADMAP.md:140`: `No milestone is open. Candidates are in \`PARKED.md\`.` becomes
  `- v0.15 **Prefix core text** - source text is one prefix spelling of the core term, read by the exact inverse of its printer; the infix grammar and its six sugars are gone.`
  then `Other candidates are in \`PARKED.md\`.` Spec front matter `status: active`; copy this plan in from the main
  checkout (untracked there) with `status: active`.
- [ ] **Step 4: Whole build and suite**: `cargo build --all-targets -j 10` (workspace, as the spec says) and
  `cargo bench -p tatic --bench proofs --bench execution -- --test` and `cargo run -p tatic --bin demo` (one run.ps1
  row each when over a minute), then run.ps1 `prefix-suite-1`: `cargo test -p tatic -j 10`. Expected: exit 0; demo
  prints the gcd in prefix text.
- [ ] **Step 5: Guards**: `for g in cite_check front_matter_check layout_check runs_table_check size_check test_placement_check tour_check script_header_check stack_literal_check manifest_dir_check; do bash scripts/check/$g.sh || echo "FAIL $g"; done`.
  Expected: no FAIL. `size_check` asks to lower a listed max only for listed files (none of these is listed).
- [ ] **Step 6: Commit 1** after `git diff --stat`: the 24 corpus files, `syntax.rs`, `syntax/tests.rs`,
  `syntax_fuzz.rs`, `demo.rs`, `repl.rs`, `flow_probe_tests.rs`, `docs/TOUR.md`, `README.md`, `ROADMAP.md`, the spec,
  this plan, the spike patch, `docs/runs.md`. Message:
  `syntax: prefix core text (reader is the printer's inverse); corpus, REPL :let, tests migrated; old parser deleted`.

### T5: Docs and the guard, commit 2 — Sonnet

**Files:** Create `scripts/check/surface_check.sh`, `scripts/check/surface_check_check.sh`; Modify `docs/syntax.md`,
`docs/proven.md`, `docs/types.md`, `PARKED.md`, `CLAUDE.md`, the spec and this plan (`status: done`).

- [ ] **Step 1: Write `surface_check_check.sh` first** (pattern of `raw_check_check.sh`: temp root, `want <case> <rc>
  <grep text>`). Rows: a root whose `README.md` and `docs/a.md` hold only prefix text passes (0, `ok`); `docs/a.md`
  line 2 `\x y. x` fails (1, `docs/a.md:2`); `README.md` `rec f n = n` fails (1, `README.md:1`); the same text in
  `docs/runs.md` and in `docs/sub/b.md` passes (0, `ok`); `%LOCALAPPDATA%\claude-runs\tatic` in `docs/a.md` passes.
  Run it: FAIL (no `surface_check.sh`).
- [ ] **Step 2: Write `surface_check.sh [root]`**: `LC_ALL=C grep -nE` over `README.md` and `docs/*.md` minus
  `docs/runs.md`, pattern `[\\][a-z_][a-z0-9_ ]*\. |rec [a-z_][a-z0-9_]*( [a-z_][a-z0-9_]*)* =`; prints `file:line: text`
  per hit and exits 1, else prints `surface_check: ok`. Run the check_check: PASS.
- [ ] **Step 3: Rewrite the hits.** Run `surface_check.sh` first and rewrite every hit. Today: `README.md:102` (done in
  T4); `docs/proven.md:156,193,205,315,487`; `docs/syntax.md:7,12,13,18` (whole-file rewrite); `docs/types.md:116,118,
  120,122,143,144,223,272,281,480,483,554`, where every schematic `\x. e` becomes `(lam (x) e)` (never an allowlist; a
  legitimate prose hit gets a check_check row and a tightened regex). By hand too (the guard misses it): the whole
  "Round-trip" paragraph of `docs/proven.md` (from line 614, including the `print_at` sentence at 629; re-check its
  cites). `docs/syntax.md` rewritten whole: the grammar, reserved words (`lam` the chosen spelling), the printer rules, `Names`, the round-trip
  law and its two checks, the REPL's `:let`, and the `let`-chain capture finding kept in new notation.
- [ ] **Step 4: PARKED.md**: delete the "REPL hint bug" entry (line 277); rewrite the old-syntax repros a reader would
  paste (`PARKED.md:266` `\z. (\w. z) n`, `276` the `rec f n k acc = ..` repro, `416` `(\f. f 1 2) (\a. a + 1)`); keep
  schematic or kernel notation (`253`, `263-264`) and dated evidence (`711`). Confirm the "Unordered binders and
  commutative canonical forms" hold line ("held for the next tag") still reads true.
- [ ] **Step 5: CLAUDE.md line**, after the `raw_check` line: ``- `bash scripts/check/surface_check.sh` fails on old
  surface syntax (a backslash lambda with a name list, or `rec NAME .. =`) in `README.md` and `docs/*.md` other than
  `docs/runs.md`; the grammar's one home is `docs/syntax.md` (no allowlist; a legitimate prose hit tightens the regex
  with a `surface_check_check.sh` row).`` Spec and plan front matter `status: done`.
- [ ] **Step 6: Guards**: the T4 loop plus `surface_check`. Expected: no FAIL. **Commit 2** after `git diff --stat`
  with explicit pathspecs; message `docs: prefix text in syntax.md, proven.md, types.md, PARKED; surface_check guard`.

The executor and execution method are chosen by the user.
