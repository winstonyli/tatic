---
status: active
---
# REPL value table Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** A REPL `:let` becomes a row of a table from names to closed value terms, evaluated once where it is defined;
lines are read with that table instead of inside one `let` per definition.

**Architecture:** the reader takes the table as a parameter (`syntax::parse_in`, scope first, then the table);
`eval::readback` turns a `Value` into a closed value term with one memo threaded through the call; the REPL's `define`
and `describe` replace `with_bindings`, `one_term`, `typed_error` and `apply_hint`.

**Tech Stack:** Rust (`tatic` crate), bash guards under `scripts/check/`, `~/.claude/runs/run.ps1`.

**Spec:** `docs/superpowers/specs/2026-12-02-repl-value-table-design.md` (settled; read it with this plan). Prototype of
`readback`/`close`: `docs/superpowers/spikes/2026-12-02-x2-value-table-probe.patch` (its memo is per call: do not copy that part).

## Global Constraints

- Worktree: a new one made with superpowers:using-git-worktrees (never an existing one under `.claude/worktrees/`),
  branch `repl-value-table` from `main` (d8c9711). In every shell: `export CARGO_TARGET_DIR="$LOCALAPPDATA/cargo-targets/tatic-vtable"`; `-j 10` on every cargo call.
- Any build, test or fuzz run expected over about a minute (the cold first build, every whole-suite run) goes through
  `powershell -NoProfile -File "$USERPROFILE/.claude/runs/run.ps1" -Kind gate -Name <name> -Affinity CFF -Command "<cmd>"`,
  launched from the worktree root (its row lands in the worktree's `docs/runs.md` and is committed with the commit it
  belongs to). Targeted `cargo test -p tatic <filter> -j 10` runs bare once the target dir is warm. The whole suite
  (`cargo test -p tatic -j 10`) runs once per commit, through run.ps1.
- Guards before each commit, from the worktree root:
  `for g in cite_check front_matter_check layout_check runs_table_check size_check test_placement_check tour_check script_header_check stack_literal_check manifest_dir_check surface_check; do bash scripts/check/$g.sh >/dev/null 2>&1 || echo "FAIL $g"; done` (expected: no output).
- Commits: `git diff --stat`, then `git add` with explicit pathspecs; the message ends with the attribution line the
  executing session's system reminder gives. Never push, tag or bump; never `cargo fmt`; never touch `Claude outputs/`.
- Python, if any: write a script file and run `python -P f.py < /dev/null`; never let python read stdin.
- CLAUDE.md: a new glossary term updates `docs/TOUR.md` in the same commit; a test block of 300 lines or more lives in
  a `tests.rs` file; no `env!("CARGO_MANIFEST_DIR")` outside tests.
- Spec and this plan: `status: active` in commit 1, `status: done` in the last commit.
- Tiers: every implementer and per-task reviewer is Sonnet (each task leaves bodies and small choices open). The final
  whole-branch review is Opus if `git diff --stat main` exceeds about 300 changed lines (expected, with deletions), else Sonnet.
- Message wording below is decided here (the spec left it to the builder); tests assert it exactly.

## Review Focus

1. A line binder with a table row's name (`(lam (x) x)` with row `x`): the binder wins (T1 `scope_shadows_the_table`).
2. A `let` whose value names a row of its own binder's name (`(let (x x) x)`, row `x` = 5): the value reads the row,
   the body the binder (T1, same test).
3. A redefinition that uses the old name (`:let x (add x 1)`): it reads the earlier row; earlier rows keep their
   values (T4 `redefinition_reads_and_keeps_earlier_values`).
4. A value capturing both a closure and a `rec` (the probe's `sum3`): read-back is total and prints as expected (T2 law-2 row).
5. One captured value reached along two paths, 40 deep: read back once, not 2^40 times (T2 `readback_shares_a_captured_value`).

---

## End-state fit

| File | Target | Replaces | Deletes |
|---|---|---|---|
| `crates/tatic/src/lang/syntax.rs` | `pub type Defs`, `parse_in`; `Reader` gains a `defs` field; `atom` tries the table after the scope | nothing | nothing |
| `crates/tatic/src/lang/syntax/tests.rs` | reader tests of the table | nothing | nothing |
| `crates/tatic/src/lang/eval.rs` | `readback` (and its private memo and `close`); law tests in its inline `mod tests` | nothing | nothing |
| `crates/tatic/tests/syntax_fuzz.rs` | hostile-table assertion; a `calls` flag on `gen_term`; the law-2 fuzz | nothing | nothing |
| `crates/tatic/src/bin/repl.rs` | `define`, `describe`, the `defs`/`texts` state, the module doc | reading each line inside lets | `with_bindings`, `one_term`, `typed_error`, `apply_hint` and the tests `bindings_nest_as_lets_in_order`, `a_name_defined_twice_shadows`, `apply_hint_reads_back_and_keeps_the_typed_names`, `error_offsets_are_in_the_typed_line`, `a_line_that_is_not_one_balanced_term_is_refused_before_wrapping` |
| `docs/syntax.md` | "Round-trip law" gains the table sentence; "REPL" describes the table | the wrapping paragraph | that paragraph |
| `docs/TOUR.md` | glossary **Read-back** after **prove_rule**, citing `crates/tatic/src/lang/eval.rs#readback` | nothing | nothing |
| `PARKED.md` | "A step budget for the JIT's evaluation..." evidence: `bin/repl.rs` evaluates a `:let` once, at its definition | nothing | nothing |

`Names`, `parse_named`, `print_named` stay (spec, b1). No guard (spec, "End-state fit").

---

### T1: The table parameter on the reader — Sonnet

**Files:** Modify `crates/tatic/src/lang/syntax.rs` (`Reader` 61-69, `atom` 151-166, `parse_named` 277-286), `crates/tatic/src/lang/syntax/tests.rs`,
`crates/tatic/tests/syntax_fuzz.rs` (test at 98-123), `docs/syntax.md` ("Round-trip law", 75-85). Commit 1 also adds this plan and flips the spec and the plan to `active`.

**Interfaces:** Produces `pub type Defs = [(String, Hash)];` and
`pub fn parse_in(store: &mut TermStore, src: &str, defs: &Defs) -> Result<Hash, ParseError>`, both in `syntax.rs`.

- [ ] **Step 0: Warm the target dir** (cold): run.ps1 `-Name vtable-warm -Command "cargo test -p tatic --no-run -j 10"`. Expected: exit 0.
- [ ] **Step 1: Failing tests** in `syntax/tests.rs` (each builds its rows in the same store it reads with):
  - `parse_in_resolves_a_row_to_its_hash`: rows `[("x", lit 5)]`: `parse_in("x") == store.lit(5)`;
    `parse_in("(add x 1)") == store.prim(PrimOp::Add, lit 5, lit 1)`; rows `[("x", lit 5), ("x", lit 6)]`: `parse_in("x") == lit 6`.
  - `scope_shadows_the_table`: rows `[("x", lit 5)]`: `parse_in("(lam (x) x)") == abs(var(0))`;
    `parse_in("(let (x x) x)") == app(abs(var(0)), lit 5)`.
  - `parse_in_reports_an_unbound_name_in_the_line`: rows `[("x", lit 5)]`: `parse_in("(add x y)")` errs with message
    "unbound variable `y`" and `pos == 7`; `parse_in("1 2")` errs "text after the end of the term" at `pos == 2`.
  - `an_empty_table_reads_as_parse`: for `(lam (a b) (add a b))` and the factorial text, `parse_in(src, &[]) == parse(src)`.
- [ ] **Step 2:** `cargo test -p tatic -j 10 -- parse_in scope_shadows an_empty_table`. Expected: does not compile (`parse_in` missing).
- [ ] **Step 3: Implement.** `Reader` holds `defs: &'d Defs`; in `atom`, after the scope's `rposition` misses,
  `defs.iter().rev().find(|(n, _)| n == a)` gives the hash, else "unbound variable". `parse_named` passes `&[]`;
  `parse_in` is `parse_named`'s body with the given table, dropping the names. Doc comment: the table's hashes must be
  closed terms interned in `store`; a later row shadows an earlier one.
- [ ] **Step 4:** same command. Expected: 4 passed.
- [ ] **Step 5: Hostile table in the fuzz.** In `syntax_round_trips_random_terms`, after the `parse` of `text`, intern in
  `fresh` the rows `[("v0", lit 7), ("v1", parse("(lam (y) y)")), ("x", lit -1)]` and assert
  `parse_in(&mut fresh, &text, &rows) == h` (message `seed={seed}: a table changed the reading of printed text`). To see
  it bite, temporarily try the table before the scope in `atom`: `cargo test -p tatic --test syntax_fuzz -j 10` fails; revert.
  Then it passes.
- [ ] **Step 6: Docs.** `docs/syntax.md` "Round-trip law": one sentence: `parse_in(print(h), defs) == h` for every
  table, since printed text is closed and the scope is tried first; the fuzz holds it with a hostile table.
- [ ] **Step 6b:** copy this plan from the main checkout (`docs/superpowers/plans/2026-12-02-repl-value-table.md`, untracked there) into the worktree at the same path; leave the main checkout's copy alone. Step 7 then flips it and `git add`s it by path.
- [ ] **Step 7:** whole suite through run.ps1 (`-Name vtable-suite-1`); guards; flip spec and plan to `active`; commit
  `syntax: a table of definitions as a reader parameter (parse_in)` with the plan, spec, both test files, `syntax.rs`, `docs/syntax.md`, `docs/runs.md`.

### T2: Read-back — Sonnet

**Files:** Modify `crates/tatic/src/lang/eval.rs` (beside `Value`, 25-31; tests in the inline `mod tests`, 161-221, which stays under 299 lines), `docs/TOUR.md` (glossary, after line 192, **prove_rule**).

**Interfaces:** Produces `pub fn readback(store: &mut TermStore, v: &Value) -> Hash` in `eval.rs`.

- [ ] **Step 1: Failing tests** (texts read with `syntax::parse`; FACT = `samples::factorial`'s text, MK =
  `(rec f (n) (lam (g k) (if (le n 0) (g k) ((f (sub n 1)) g (add k n)))))`):
  - `readback_of_a_value_term_is_itself` (law 1): for each of `0`, `-7`, `(lam (y) (add y 1))`, `(lam (f x) (f (f x)))`,
    `(lam (a) (lam (b) (add a b)))`, `(lam (x) (let (y x) y))`, `(rec f () f)`, FACT, MK:
    `readback(eval(r)) == r`.
  - `readback_of_a_value_behaves_as_its_term` (law 2): rows `(t, expected print(readback(eval(t))), args, result)`;
    each asserts the text, `parse(print(r)) == r` (closed), and `apply_term(r, args) == apply_term(t, args) == Ok(result)`:
    - `(let (fact FACT) (fact 12))` → `479001600`, `[]`, 479001600 (probe value)
    - `(let (adder (lam (a) (lam (b) (add a b)))) (adder 5))` → `(lam (v0) (add 5 v0))`, `[1]`, 6 (probe text)
    - `(let (inc (lam (y) (add y 1))) (let (twice (lam (f x) (f (f x)))) (twice inc)))` →
      `(lam (v0) (let (v1 (let (v1 v0) (add v1 1))) (add v1 1)))`, `[5]`, 7
    - `(let (inc (lam (y) (add y 1))) (let (mk MK) (mk 3)))` →
      `(lam (v0 v1) (if (le 3 0) (v0 v1) ((rec v2 (v3 v4 v5) (if (le v3 0) (v4 v5) (v2 (sub v3 1) v4 (add v5 v3)))) (sub 3 1) v0 (add v1 3))))`;
      behaviour: `apply_term(app2(r, inc, lit 0), []) == Ok(7)` (the probe's line `(sum3 inc 0)`).
    The last two texts are derived by hand from the printer's rules, not run: if one differs, print it, check by hand
    that it denotes the same term, and report the change rather than editing silently.
  - `readback_shares_a_captured_value`: the text is nested lets, outermost first: `x0 = (lam (a) (add a 1))`; for i in
    1..=40: `p{i} = (lam (a) (x{i-1} a))`, `q{i} = (lam (a) (x{i-1} (add a 0)))`, `x{i} = (lam (a) (if 1 (p{i} a) (q{i} a)))`;
    body `x40`. `p` and `q` are separate closures over one `x{i-1}` cell, so a memo per call reads it back 2^40 times.
    Asserts: `readback` returns within 2 s (`Instant`), the result is a `Term::Abs`, and `apply_term(r, &[1]) == Ok(2)`.
    Never print or tree-walk this `r` (its tree is about 2^40 nodes; its distinct nodes are linear).
- [ ] **Step 2:** `cargo test -p tatic readback -j 10`. Expected: does not compile (`readback` missing).
- [ ] **Step 3: Implement** after the probe's `readback`/`close`, with one private memo struct created by `readback`
  and passed to every recursive call: values keyed by their `Env::Cons` cell (`Rc::as_ptr`), `close` keyed by
  `(Hash, depth, cell)` with `Env::Empty` as the null pointer. The pointers stay valid because `v` is borrowed for the
  whole call. A variable past the environment panics ("read-back: a variable past the environment"). Doc comment: the
  law statements of the spec's "Read-back".
- [ ] **Step 4:** same command. Expected: 3 passed, the chain well under 2 s.
- [ ] **Step 5: TOUR.** Glossary line after **prove_rule**: `- **Read-back**: a value as a closed value term: an
  integer as its literal, a closure or `rec` value as its `lam` or `rec` with each captured value read back in place of
  its variable; how a REPL definition is stored. `crates/tatic/src/lang/eval.rs#readback``. `bash scripts/check/tour_check.sh`: 0 broken.
- [ ] **Step 6:** suite `vtable-suite-2`; guards; commit `eval: read a value back as a closed value term (readback)`.

### T3: The read-back law, fuzzed — Sonnet

**Files:** Modify `crates/tatic/tests/syntax_fuzz.rs` (`gen_term` 40-91, module doc 1-9).

**Interfaces:** Consumes `eval::readback`, `eval::eval`, `eval::Env`, `eval::apply_term`.

The generator: `gen_term` gains a last parameter `calls: bool`. With `calls == false`, arms 3 (`App` of any
function), 4 (`rec`) and 6 (a redex applied to one more argument) are drawn as arm 5 (a bare redex): the draw
sequence stays the same, so `calls == true` gives today's terms for every seed. Every application is then a `let`
whose function is a literal `lam` and no variable is ever applied, so evaluation, and the sample application of a
read-back function to integers, terminates by construction. (No `rec` alone does not: arm 3 builds `((lam (x) (x x)) (lam (x) (x x)))`.)

- [ ] **Step 1: Failing test** `readback_law_on_random_terms`: for 3000 seeds (`0x8EAD_BAC4_u64 ^ seed`),
  `t = gen_term(.., 0, MAX_DEPTH, false)`; skip when `eval(t)` errs; else `r = readback(eval(t))`, and assert `r`'s term
  is `Lit`, `Abs` or `Rec`, `parse(print(r)) == r`, and `apply_term(r, args) == apply_term(t, args)` for args in
  `[]`, `[1]`, `[1, -2]` (equal errors agree). Count evaluated terms and assert a floor.
- [ ] **Step 2:** `cargo test -p tatic --test syntax_fuzz -j 10` before `calls` exists. Expected: does not compile.
- [ ] **Step 3: Implement** the flag (the round-trip test passes `true`); run once printing the evaluated count; set
  the floor at half the count, with the measured count in a comment. Expected count: over 1000 of 3000; report it if not.
- [ ] **Step 4:** same command. Expected: 2 passed. Module doc: one sentence on the law-2 test and why its generator terminates.
- [ ] **Step 5:** suite `vtable-suite-3`; guards; commit `syntax_fuzz: the read-back law on terms that terminate by construction`.

### T4: The REPL on the table — Sonnet

**Files:** Modify `crates/tatic/src/bin/repl.rs` (module doc 1-9; deletes 49-63, 65-100 and the five tests named in
End-state fit; loop 107-211), `docs/syntax.md` ("REPL", 94-101), `PARKED.md` (the step-budget entry), spec and plan to `done`.

**Interfaces:** Consumes `syntax::{parse_in, Defs}`, `eval::{eval, readback, Env}`. Produces, in `repl.rs`:
`fn define(store: &mut TermStore, defs: &mut Vec<(String, Hash)>, texts: &mut Vec<String>, name: &str, expr: &str) -> Result<String, String>`
and `fn describe(store: &mut TermStore, _defs: &Defs, line: &str, h: Hash) -> String` (the spec's signature, `describe(store, defs, line, h)`; `defs` is the table the example text is checked against in tests and is otherwise unused, so it is named `_defs`).

Messages: `define` answers ``defined `NAME` = N`` or ``defined `NAME` (a function)``; errors are
`parse error in the expression: {e}` (`ParseError`'s Display, offsets in EXPR) and `runtime error in the definition: {e:?}`.
`describe` evaluates `h`, reads the value back and counts its leading parameters (the `lam` chain, under a `rec` if
there is one): ``a function of K arguments, e.g. `(LINE 1 2 .. K)` `` (``1 argument`` when K is 1), `a function` for a
`rec` with no parameters, `runtime error: {e:?}` when evaluation fails, `= N` for an integer.

- [ ] **Step 1: Failing tests** (`#[cfg(test)] mod tests`; `let_command`'s three tests stay):
  - `a_definition_is_evaluated_once_and_answers_its_value`: define `fact` FACT → `Ok("defined `fact` (a function)")`;
    `big` `(fact 12)` → `Ok("defined `big` = 479001600")`; the last row's hash is `store.lit(479001600)`.
  - `a_failing_definition_is_refused_where_it_is_defined`: `bad` `(mod 1 0)` →
    `Err("runtime error in the definition: DivByZero")`; `defs` and `texts` stay empty; then line `7` reads to `lit 7`.
  - `redefinition_reads_and_keeps_earlier_values`: `x` `5`, `y` `(add x 1)`, `x` `(add x 1)`: lines `x` and `y`
    evaluate to 6 and 6; `texts == ["5", "(add x 1)", "(add x 1)"]`.
  - `a_definition_used_at_two_types_is_proved`: `id` `(lam (x) x)`; line `((id (lam (y) (add y 1))) (id 5))`:
    `JitEngine::apply == Ok(6)` and `is_kernel_verified(h)` (the probe proved it; the let form did not).
  - `a_call_returning_a_closure_is_a_function_value`: `adder` `(lam (a) (lam (b) (add a b)))`, `add5` `(adder 5)` →
    `Ok("defined `add5` (a function)")`; `print` of the row is `(lam (v0) (add 5 v0))`.
  - `definition_errors_have_offsets_in_the_expression`: with row `x`: `z` `(add x y)` →
    `Err("parse error in the expression: unbound variable `y` (at byte 7)")`; `z` `(add 1)` →
    `Err("parse error in the expression: `add` takes two arguments (at byte 0)")`; `z` `1 2` →
    `Err("parse error in the expression: text after the end of the term (at byte 2)")`.
  - `describe_gives_the_values_arity`: line `(lam (x y) (add x y))` → ``a function of 2 arguments, e.g. `((lam (x y) (add x y)) 1 2)` ``;
    with `adder` defined, `(adder 5)` → ``a function of 1 argument, e.g. `((adder 5) 1)` `` (the term has no `lam`;
    the value has one); `(rec f (n) n)` → ``a function of 1 argument, e.g. `((rec f (n) n) 1)` ``; `(rec f () f)` →
    `a function`; `(add (lam (x) x) 1)` → `runtime error: TypeError`. Each example between backticks reads with `parse_in(.., &defs)`.
- [ ] **Step 2:** `cargo test -p tatic --bin repl -j 10`. Expected: does not compile (`define`, `describe` missing).
- [ ] **Step 3: Implement.** `define` runs `parse_in`, `eval(.., &Env::Empty, ..)`, `readback`, and pushes the row
  and `expr` only after all three succeed. The loop: state `defs: Vec<(String, Hash)>`, `texts: Vec<String>`; `:let`
  through `let_command` then `define`, printing either side; a line is `parse_in(line, &defs)` (`parse error: {e}` on
  failure), then `jit.apply` as today, `describe` on `EvalError::TypeError`; `:env` zips `defs` and `texts` into
  `:let NAME EXPR`. Delete the four helpers, their five tests and the `syntax::Names` use. Module doc: the table, one
  evaluation per definition, values read back, redefinition keeps earlier values, a diverging definition hangs at its `:let`.
- [ ] **Step 4:** same command. Expected: 10 passed. `git grep -n -e with_bindings -e one_term -e typed_error -e apply_hint -- crates ':(glob)docs/*.md'`: no hits.
- [ ] **Step 5: Smoke** (seconds): `printf ':let fact (rec f (n) (if (le n 1) 1 (mul n (f (sub n 1)))))\n:let big (fact 12)\n(add big big)\n:let bad (mod 1 0)\nfact\n:env\n:quit\n' | cargo run -p tatic --bin repl -j 10`.
  Expected: `= 958003200` with a proof line, the `bad` refusal, the arity hint for `fact`, `:env` listing two rows as typed.
- [ ] **Step 6: Docs.** `docs/syntax.md` "REPL": replace the wrapping sentence with the table (a row per `:let`, its
  value read back, `parse_in`, the user-visible changes of the spec's "REPL"); keep the `compile.rs` bugs sentence.
  `PARKED.md` step-budget entry: its `bin/repl.rs` evidence notes a `:let` is evaluated once, at its definition. Spec and plan `status: done`.
- [ ] **Step 7:** suite `vtable-suite-4`; guards; commit `repl: definitions as a value table (define, describe); delete the let wrapper`.

### Final review

Whole-branch review (tier per Global Constraints) against the spec, the End-state fit and the Review Focus; fixes in
Sonnet rounds, each with the suite and the guards before its commit.

The executor is chosen by the user.
