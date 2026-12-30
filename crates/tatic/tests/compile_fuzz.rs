//! Randomized differential testing: generate random terms (with a bias
//! toward the closure/capture/self-recursion interactions that produced
//! two real indexing bugs earlier, found by hand-deriving the De Bruijn
//! arithmetic), and confirm `jit::JitEngine` (compiled, when `compile.rs`
//! accepts the term) and `eval::apply_term` (the reference interpreter)
//! always agree, for every generated term and a battery of argument values
//! -- not just the small sample set `jit.rs`'s `verify()` checks.
//!
//! Every generated term is well-typed on both readings (a closure sub-expression is fully resolved back to an `Int`
//! before it is used where an `Int` is expected -- see `gen_closure_block`), so a mismatch here is a real divergence
//! between the readings, not an artifact.
//!
//! Deterministic (`tatic_rng::SplitMix64`) and seed-scanned rather than reliant on one lucky draw --
//! a failure prints the seed and argument trial that triggered it, enough to reproduce.
//!
//! A second test, `compile_rejects_out_of_scope_terms_cleanly`, checks the complementary property: a term deliberately
//! built *outside* the fragment (a genuinely unbound variable) must always come back `None` from `try_compile`, not get
//! silently accepted and miscompiled: a generator that only produces in-fragment terms cannot catch that.
//! Over-application of an `Int`-returning literal lambda and a parameter called with inconsistent arities are no longer
//! unconditionally rejected; `over_applied_ill_typed_terms_still_agree_with_the_interpreter` and
//! `inconsistently_called_parameters_still_agree_with_the_interpreter` check agreement with the interpreter for them instead.
//!
//! `a_branch_that_goes_wrong_off_the_samples_is_never_installed` puts a
//! term that goes wrong behind `if x == OFF_SAMPLE`, where `verify()`'s
//! samples never reach it, so it tests the two static gates themselves
//! (docs/related-work/ §41).

use tatic::jit::compile;
use tatic::lang::eval;
use tatic::jit::JitEngine;
use tatic::gate;
use tatic::lang::term::{Hash, PrimOp, Term, TermStore};
use tatic::jit::specialise;
use tatic::verify::spec_check;

#[path = "../src/testing/fuzz_gen.rs"]
mod fuzz_gen;
use fuzz_gen::*;

use tatic_rng::SplitMix64 as Rng;

/// These fuzzers run `--release`, where an ill-formed IR from the builder
/// is only a silent rejection (the hit-rate thresholds are too loose to
/// notice it). The counter is process-wide, so any test's failure shows.
fn assert_no_ir_failures() {
    assert_eq!(compile::builder_bugs(compile::BuilderBug::IllFormed), 0, "the IR builder produced an ill-formed module (ir::check) -- a builder bug");
    assert_eq!(compile::builder_bugs(compile::BuilderBug::Untranslated), 0, "try_compile accepted a module that failed translation validation (decompile::decompile) -- a builder bug or a decompiler false alarm");
    assert_eq!(compile::builder_bugs(compile::BuilderBug::BadTrace), 0, "compile_specialised discarded a specialisation because spec_check::check rejected its trace -- a specialiser bug");
}

#[test]
fn compiled_and_interpreted_agree_on_random_terms() {
    compiled_and_interpreted_fuzz(&Ops::pinned());
}

/// The same fuzz with every generator drawing every operator that cannot trap (`Ops::every_safe`: `lt_u`, `shl`,
/// `shr_u`, `or`, `and`, `xor` too, and a comparison as a value, not only as an `if` condition).
#[test]
fn compiled_and_interpreted_agree_on_random_terms_drawing_every_operator() {
    let ops = Ops::every_safe();
    let drawn = compiled_and_interpreted_fuzz(&ops);
    assert_all_drawn(&ops, &drawn);
}

fn compiled_and_interpreted_fuzz(ops: &Ops) -> Vec<u32> {
    // Raised from 250: that default silently missed a real environment-clobbering bug in the
    // (since deleted) partial-application lowering for the entire time it was in the
    // tree -- only a background stress run at 3,000 seeds caught it. The
    // bug itself is now permanently pinned by its own regression test in
    // compile.rs, but this bump is about future, still-unknown bugs: a
    // default four times stronger, without inflating routine `cargo test`
    // runs to the 4-5 minute range 3,000 seeds costs in a debug build.
    const SEEDS: u64 = 1000;
    const TRIALS_PER_SEED: u32 = 12;
    const SAMPLE_VALUES: [i64; 7] = [0, 1, -1, 2, -3, 10, -20];

    let mut compiled_count = 0u32;
    let mut closure_typed_installed_count = 0u32;
    let all = ops.all_ops();
    let mut drawn = vec![0u32; all.len()];

    for seed in 0..SEEDS {
        let mut rng = Rng::new(0x00C0_FFEE_1E55_u64 ^ seed);
        let mut s = TermStore::new();
        let (h, arity, closure_typed_recursive) = gen_program(&mut rng, &mut s, ops);
        count_ops(&all, &s, h, &mut drawn);

        let mut jit = JitEngine::new();
        let mut args = vec![0i64; arity];
        for trial in 0..TRIALS_PER_SEED {
            for a in args.iter_mut() {
                *a = SAMPLE_VALUES[rng.below(SAMPLE_VALUES.len() as u32) as usize];
            }
            let interpreted = eval::apply_term(&s, h, &args);
            let jitted = jit.apply(&s, h, &args);
            let agree = match (&interpreted, &jitted) {
                (Ok(a), Ok(b)) => a == b,
                (Err(_), Err(_)) => true,
                _ => false,
            };
            assert!(
                agree,
                "compiled/interpreted mismatch: seed={seed} trial={trial} arity={arity} args={args:?}\n\
                 interpreted={interpreted:?} jit={jitted:?} compiled={}",
                jit.stats.compiled > 0,
            );
        }
        assert_eq!(jit.stats.verification_failures, 0, "seed={seed}: a `Rejected` falls back to the interpreter unseen by the agree check: {:?}", jit.stats);
        if jit.stats.compiled > 0 {
            compiled_count += 1;
        }
        // The gate's verdict is final, so an installed term has its proof; a seed over the gate's work budget is not
        // installed (census seed b2fb11d7), so the count is a floor, not every such seed.
        if closure_typed_recursive && jit.is_kernel_verified(h, arity) {
            closure_typed_installed_count += 1;
        }
    }

    eprintln!("compile_fuzz: {compiled_count}/{SEEDS} generated programs actually compiled ({closure_typed_installed_count} closure-typed-recursive, installed)");
    assert!(
        compiled_count > SEEDS as u32 / 10,
        "hit rate suspiciously low ({compiled_count}/{SEEDS}) -- check the generator itself, \
         not just compile.rs"
    );
    assert!(
        closure_typed_installed_count > 200,
        "too few closure-typed loop-carried parameter recursion was ever generated and installed (255 measured, run 2026-12-05-cc-s3-fix-fuzz) -- check gen_program's own odds"
    );
    assert_no_ir_failures();
    drawn
}

/// For each operator of `ops`, bumps its entry of `drawn` when the printed term holds it.
fn count_ops(ops: &[PrimOp], s: &TermStore, h: Hash, drawn: &mut [u32]) {
    let text = tatic::lang::syntax::print(s, h);
    for (n, op) in drawn.iter_mut().zip(ops) {
        *n += u32::from(text.contains(&format!("({} ", op.name())));
    }
}

/// Prints how many terms held each operator, and fails on an operator never drawn.
fn assert_all_drawn(ops: &Ops, drawn: &[u32]) {
    let tally: Vec<_> = ops.all_ops().iter().map(|o| o.name()).zip(drawn).collect();
    eprintln!("terms holding each operator: {tally:?}");
    assert!(drawn.iter().all(|&n| n > 0), "an operator of the list was never drawn: {tally:?}");
}

#[test]
fn compile_rejects_out_of_scope_terms_cleanly() {
    const SEEDS: u64 = 300;

    for seed in 0..SEEDS {
        let mut rng = Rng::new(0x00BA_D000_0000_u64 ^ seed);

        // Over-application is no longer unconditionally rejected here --
        // see `gen_over_applied`'s own docs and
        // `over_applied_ill_typed_terms_still_agree_with_the_interpreter`
        // below, which covers the complementary property for this shape
        // (jit.rs's typing gate declines the ill-typed case this
        // generator always produces, rather than try_compile rejecting it
        // outright). Still draws from `rng` here, unused, so every other
        // sub-case below keeps drawing the exact same random values per
        // seed it always has.
        let mut s1 = TermStore::new();
        let _ = gen_over_applied(&mut rng, &mut s1, &Ops::pinned());

        // Likewise no longer unconditionally rejected -- see
        // `gen_inconsistent_arity`'s own docs and
        // `inconsistently_called_parameters_still_agree_with_the_interpreter`
        // below.
        let mut s2 = TermStore::new();
        let _ = gen_inconsistent_arity(&mut rng, &mut s2, &Ops::pinned());

        let mut s3 = TermStore::new();
        let unbound = gen_unbound_variable(&mut rng, &mut s3);
        assert!(
            compile::try_compile(&s3, unbound).is_none(),
            "seed={seed}: a genuinely unbound variable should be rejected"
        );
    }
    assert_no_ir_failures();
}

#[test]
fn over_applied_ill_typed_terms_still_agree_with_the_interpreter() {
    over_applied_fuzz(&Ops::pinned());
}

#[test]
fn over_applied_ill_typed_terms_drawing_every_operator_still_agree_with_the_interpreter() {
    let ops = Ops::every_safe();
    assert_all_drawn(&ops, &over_applied_fuzz(&ops));
}

fn over_applied_fuzz(ops: &Ops) -> Vec<u32> {
    // gen_over_applied always produces a genuinely ill-typed term
    // (over-applying a plain Int-returning literal lambda, never one that
    // returns a further closure -- see its own docs). compile.rs now
    // compiles the shape rather than rejecting it outright, so this is
    // the test that actually matters for soundness: jit.rs must decline
    // every one of these before installing it (the interpreter
    // type-errors; the compiled form traps or coincidentally produces some
    // value through a garbage `call_indirect` target). It does so
    // statically, since none is simply typed (`typing::well_typed`), so
    // `JitEngine::apply` agrees with `eval::apply_term` on every input,
    // not just the sampled ones.
    const SEEDS: u64 = 300;
    let all = ops.all_ops();
    let mut drawn = vec![0u32; all.len()];

    for seed in 0..SEEDS {
        let mut rng = Rng::new(0x00BA_D111_0000_u64 ^ seed);
        let mut s = TermStore::new();
        let over_applied = gen_over_applied(&mut rng, &mut s, ops);
        count_ops(&all, &s, over_applied, &mut drawn);

        let interpreted = eval::apply_term(&s, over_applied, &[]);
        let mut jit = JitEngine::new();
        let jitted = jit.apply(&s, over_applied, &[]);
        assert_eq!((jit.stats.compiled, jit.stats.declined_ill_typed), (0, 1), "seed={seed}: not declined as ill-typed");
        let agree = match (&interpreted, &jitted) {
            (Ok(a), Ok(b)) => a == b,
            (Err(_), Err(_)) => true,
            _ => false,
        };
        assert!(
            agree,
            "seed={seed}: an ill-typed over-application should still agree via jit.rs's typing gate\n\
             interpreted={interpreted:?} jit={jitted:?}"
        );
    }
    assert_no_ir_failures();
    drawn
}

#[test]
fn inconsistently_called_parameters_still_agree_with_the_interpreter() {
    inconsistent_arity_fuzz(&Ops::pinned());
}

#[test]
fn inconsistently_called_parameters_drawing_every_operator_still_agree_with_the_interpreter() {
    let ops = Ops::every_safe();
    // The generator draws one operator per term, so every term holds exactly one of the list.
    let drawn = inconsistent_arity_fuzz(&ops);
    assert_all_drawn(&ops, &drawn);
}

fn inconsistent_arity_fuzz(ops: &Ops) -> Vec<u32> {
    // gen_inconsistent_arity leaves `f` as a genuinely free parameter,
    // so whatever value it's called with is essentially always garbage
    // as a closure (the interpreter type-errors calling a plain `Int`;
    // its modules hold no closure value, so they are unary and
    // `compile::build` nests the calls, which would either trap or --
    // vanishingly unlikely -- produce some value through a garbage
    // `call_indirect` target). Same soundness
    // property, and same reasoning, as
    // `over_applied_ill_typed_terms_still_agree_with_the_interpreter`
    // just above: jit.rs's typing gate must decline it, so
    // `JitEngine::apply` agrees with `eval::apply_term` regardless of
    // what `f` happens to be.
    const SEEDS: u64 = 300;
    const SAMPLE_ARGS: [i64; 5] = [0, 1, -1, 12345, -98765];
    let all = ops.all_ops();
    let mut drawn = vec![0u32; all.len()];

    for seed in 0..SEEDS {
        let mut rng = Rng::new(0x00BA_D222_0000_u64 ^ seed);
        let mut s = TermStore::new();
        let inconsistent = gen_inconsistent_arity(&mut rng, &mut s, ops);
        count_ops(&all, &s, inconsistent, &mut drawn);

        for &f_val in &SAMPLE_ARGS {
            let interpreted = eval::apply_term(&s, inconsistent, &[f_val]);
            let mut jit = JitEngine::new();
            let jitted = jit.apply(&s, inconsistent, &[f_val]);
            assert_eq!((jit.stats.compiled, jit.stats.declined_ill_typed), (0, 1), "seed={seed}: not declined as ill-typed");
            let agree = match (&interpreted, &jitted) {
                (Ok(a), Ok(b)) => a == b,
                (Err(_), Err(_)) => true,
                _ => false,
            };
            assert!(
                agree,
                "seed={seed} f={f_val}: an inconsistently-called parameter should still agree via jit.rs's typing gate\n\
                 interpreted={interpreted:?} jit={jitted:?}"
            );
        }
    }
    assert_no_ir_failures();
    drawn
}

#[test]
fn a_branch_that_goes_wrong_off_the_samples_is_never_installed() {
    off_sample_fuzz(&Ops::pinned());
}

#[test]
fn a_branch_that_goes_wrong_off_the_samples_is_never_installed_drawing_every_operator() {
    let ops = Ops::every_safe();
    assert_all_drawn(&ops, &off_sample_fuzz(&ops));
}

fn off_sample_fuzz(ops: &Ops) -> Vec<u32> {
    // Every term here passes `verify()`'s samples wherever it compiles, since its bad branch is taken only at
    // `OFF_SAMPLE`. What keeps each ill-typed form out is a static gate: `typing::well_typed` (F3, §38: it declines
    // a called parameter too) or, for a closure used as an Int, the gate's reading (its number marks refuse the term
    // first, so nothing is compiled); this test fails on a mismatch only with both disabled for that kind. The
    // wrong-arity closure (§40) installs soundly (per-site classes), so
    // agreement and some installs per loop host are asserted of it. Of 600 seeds (run `2026-12-15-grouping-s2-lib1`) 133
    // install: 44, 41, 48 (132 before the reading grouped binders: 44, 40, 48, run `2026-12-04-cc-s2-t4-red`). The
    // mutant check below drops a table member of each installed fragment that has one.
    const SEEDS: u64 = 600;
    const ARGS: [i64; 5] = [0, 1, -1, 7, OFF_SAMPLE];
    // What happened to each term (printed): declined as ill-typed, not
    // covered by the gate, installed, or never compiled at all.
    const OUTCOMES: [&str; 4] = ["ill-typed", "no proof", "installed", "not compiled"];

    let mut tally = [[[0u32; OUTCOMES.len()]; WRONG_KINDS.len()]; HOSTS.len()];
    let mut mutated = 0u32;
    let all = ops.all_ops();
    let mut drawn = vec![0u32; all.len()];
    for seed in 0..SEEDS {
        let mut rng = Rng::new(0x00FF_5A3F_0000_u64 ^ seed);
        let mut s = TermStore::new();
        let (h, arity, host, kind) = gen_wrong_off_sample(&mut rng, &mut s, ops);
        count_ops(&all, &s, h, &mut drawn);

        let mut jit = JitEngine::new();
        for i in 0..ARGS.len().pow(arity as u32) {
            let args: Vec<i64> = (0..arity).map(|j| ARGS[i / ARGS.len().pow(j as u32) % ARGS.len()]).collect();
            let interpreted = eval::apply_term(&s, h, &args);
            let jitted = jit.apply(&s, h, &args);
            let agree = match (&interpreted, &jitted) {
                (Ok(a), Ok(b)) => a == b,
                (Err(_), Err(_)) => true,
                _ => false,
            };
            assert!(agree, "seed={seed} args={args:?}: interpreted={interpreted:?} jit={jitted:?} stats={:?}", jit.stats);
        }
        let st = &jit.stats;
        assert_eq!(st.verification_failures, 0, "seed={seed}: a sample or the gate (`Rejected`) refused it -- check OFF_SAMPLE");
        let outcome = match (st.declined_ill_typed, st.declined_no_universal_proof, st.compiled) {
            (1, 0, 0) => 0,
            (0, 1, 0) => 1,
            (0, 0, 1) => 2,
            (0, 0, 0) => 3,
            _ => panic!("seed={seed}: more than one outcome for one term: {st:?}"),
        };
        // A term that is not compiled never meets the typing gate in the engine: ask it here, so that "not compiled"
        // is counted for an ill-typed kind only when the term is ill typed.
        assert!(outcome != 3 || kind == 3 || tatic::verify::typing::well_typed(&s, h, arity).is_none(), "seed={seed}: a well-typed term of an ill-typed kind");
        tally[host][kind][outcome] += 1;
        if outcome == 2 {
            let c = compile::compile_specialised(&s, h, arity).expect("installed, so compiled");
            let (gs, gh) = (&c.term.0, c.term.1);
            let mut frag = c.frag;
            if let Some(t) = frag.tables.iter_mut().find(|t| !t.members.is_empty()) {
                t.members.pop();
                let v = gate::gate(tatic_wasm::wasm::table(), gs, gh, &frag);
                assert!(matches!(v, gate::Verdict::Rejected(..)), "seed={seed}: a table member dropped: {v:?}");
                mutated += 1;
            }
        }
    }
    eprintln!("compile_fuzz off-sample: {mutated} installed terms mutated (a table member dropped)");
    assert!(mutated > 0, "no installed term had a non-empty table: the mutant check ran on nothing");

    for (host, by_kind) in HOSTS.iter().zip(&tally) {
        for (kind, counts) in WRONG_KINDS.iter().zip(by_kind) {
            let counts: Vec<String> = OUTCOMES.iter().zip(counts).map(|(o, n)| format!("{o} {n}")).collect();
            eprintln!("compile_fuzz off-sample: {host}, {kind}: {}", counts.join(", "));
        }
    }
    // Each ill-typed kind reaches its static gate in every host (the
    // called-parameter host builds only "Int called"); otherwise the
    // generator has stopped testing what it is for.
    for (h, host) in HOSTS.iter().enumerate() {
        for (k, kind) in WRONG_KINDS.iter().enumerate() {
            if h == 3 && k != 1 {
                continue;
            }
            // A closure used as an Int is refused by the gate's reading (its number marks, `reach.rs#kinds_agree`), so
            // no fragment is built and the typing gate is never asked; a called Int and an over-application are read
            // and reach the typing gate; the wrong arity installs.
            let o = [3, 0, 0, 2][k];
            assert!(tally[h][k][o] > 0, "{host}, {kind}: never reached the {} outcome", OUTCOMES[o]);
            assert!(k == 3 || tally[h][k][2] == 0, "{host}, {kind}: an ill-typed term installed");
        }
    }
    assert_no_ir_failures();
    drawn
}

#[test]
fn over_application_block_terms_compile_and_mostly_get_kernel_checked_proofs() {
    over_application_fuzz(&Ops::pinned());
}

/// `gen_over_application_block` drawing every operator that cannot trap: every seed installs here too (run
/// 2026-12-30-f-fuzz-new1), none over the table cap.
#[test]
fn over_application_block_terms_drawing_every_operator_compile_and_get_kernel_checked_proofs() {
    let ops = Ops::every_safe();
    assert_all_drawn(&ops, &over_application_fuzz(&ops));
}

fn over_application_fuzz(ops: &Ops) -> Vec<u32> {
    // The well-typed counterpart to `gen_over_applied`: `gen_over_application_block` is called directly, so a
    // regression in over-application's compile or proof support shows as a compilation or kernel-verification rate
    // drop, not hidden behind the "agree" check a term that fell back to the interpreter satisfies trivially.
    // Every seed compiles. A module that needs more than the 100 tables wasm allows is declined (`lower`,
    // `compile::Decline::TableCap`; the cap stays by decision 2026-12-05): none of the 300 since the specialiser
    // distributes calls headed by an `if` (4 before it). Each seed is compiled directly, since `jit.stats.compiled`
    // counts installs: 300 of the 300 install since the specialiser folds literals (run 2026-12-11-fold-suite; 296
    // after the distribute step, run 2026-12-11-dist-overapp-fuzz, and 116 before it), the 4 that were over the gate's
    // work budget now folded under it (a compiled term not installed must be over the budget, asserted below, run
    // interpreted).
    const SEEDS: u64 = 300;
    const CAPPED: u32 = 0;
    const INSTALLED: u32 = 300;
    const TRIALS_PER_SEED: u32 = 12;
    const SAMPLE_VALUES: [i64; 7] = [0, 1, -1, 2, -3, 10, -20];

    let mut capped_count = 0u32;
    let mut kernel_verified_count = 0u32;
    let all = ops.all_ops();
    let mut drawn = vec![0u32; all.len()];

    for seed in 0..SEEDS {
        let mut rng = Rng::new(0x0BE5_7A55_0000_u64 ^ seed);
        let mut s = TermStore::new();
        let arity = 1 + rng.below(2) as usize;
        let body = gen_over_application_block(&mut rng, &mut s, arity as u32, 3, ops);
        let mut term = body;
        for _ in 0..arity {
            term = s.abs(term);
        }
        count_ops(&all, &s, term, &mut drawn);

        let mut jit = JitEngine::new();
        let mut args = vec![0i64; arity];
        for trial in 0..TRIALS_PER_SEED {
            for a in args.iter_mut() {
                *a = SAMPLE_VALUES[rng.below(SAMPLE_VALUES.len() as u32) as usize];
            }
            let interpreted = eval::apply_term(&s, term, &args);
            let jitted = jit.apply(&s, term, &args);
            let agree = match (&interpreted, &jitted) {
                (Ok(a), Ok(b)) => a == b,
                (Err(_), Err(_)) => true,
                _ => false,
            };
            assert!(
                agree,
                "seed={seed} trial={trial} args={args:?}: over-application block term mismatch\n\
                 interpreted={interpreted:?} jit={jitted:?}"
            );
        }
        assert_eq!(jit.stats.verification_failures, 0, "seed={seed}: the gate rejected a term, or a sample disagreed: {:?}", jit.stats);
        match compile::compile_specialised_why(&s, term, arity) {
            Ok(c) if !jit.is_kernel_verified(term, arity) => {
                let (gs, gh) = (&c.term.0, c.term.1);
                let v = gate::gate(tatic_wasm::wasm::table(), gs, gh, &c.frag);
                assert!(matches!(&v, gate::Verdict::NotCovered(why) if why.starts_with("over the work budget")), "seed={seed}: compiled, not installed, not over the work budget: {v:?}");
            }
            Ok(_) => {}
            Err(why) => {
                assert_eq!(why, compile::Decline::TableCap, "seed={seed}: a well-typed over-application term is declined for something other than the table cap");
                capped_count += 1;
            }
        }
        if jit.is_kernel_verified(term, arity) {
            kernel_verified_count += 1;
        }
    }

    eprintln!("over-application fuzz: {kernel_verified_count}/{SEEDS} installed, {capped_count} over the table cap");
    assert!(
        capped_count == CAPPED,
        "{capped_count}/{SEEDS} well-typed over-application terms need more than the 100 tables a wasm module may have (measured {CAPPED})"
    );
    assert_eq!(
        kernel_verified_count, INSTALLED,
        "the count of well-typed over-application terms with a kernel-checked proof moved -- check the gate's reach over over-application"
    );
    assert_no_ir_failures();
    drawn
}

/// Runs a compiled fragment directly, with no `verify()` or proof gate in
/// between, the way `jit.rs` calls it: a fresh bump allocator per call
/// (`hp` reset to 0) and a trap mapped to `Err`.
fn load_fragment(engine: &wasmtime::Engine, frag: &compile::CompiledFragment) -> wasmtime::Module {
    let bytes = wat::parse_str(&frag.wat()).expect("compile.rs emits valid wat");
    wasmtime::Module::new(engine, &bytes).expect("compile.rs emits a valid module")
}

fn run_fragment(engine: &wasmtime::Engine, module: &wasmtime::Module, args: &[i64]) -> Result<i64, ()> {
    let mut store = wasmtime::Store::new(engine, ());
    let instance = wasmtime::Instance::new(&mut store, module, &[]).expect("the module has no imports");
    if let Some(hp) = instance.get_global(&mut store, "hp") {
        hp.set(&mut store, wasmtime::Val::I32(0)).unwrap();
    }
    let f = instance.get_func(&mut store, "f").expect("the entry point is exported as f");
    let wargs: Vec<wasmtime::Val> = args.iter().map(|&a| wasmtime::Val::I64(a)).collect();
    let mut out = [wasmtime::Val::I64(0)];
    f.call(&mut store, &wargs, &mut out).map_err(|_| ())?;
    Ok(out[0].unwrap_i64())
}

/// The fewest βv steps with an operator argument the specialisation fuzz must meet: half of the 46 its 1000 seeds
/// gave when the step was written.
const TREE_STEPS_FLOOR: u32 = 23;

#[test]
fn specialisation_is_checked_and_preserves_meaning_on_random_terms() {
    specialisation_fuzz(&redex_rich_ops(), &Ops::pinned());
}

/// The same fuzz with `gen_redex_rich` drawing every row of the operator table (`PrimOp::all`): `lt_u`, `shl`, `shr_u`,
/// `or`, `and` and `xor` too, and the `gen_program` seeds drawing every operator that cannot trap (`Ops::every_safe`).
/// This is the fuzz that refuted the plain widening of the βv step (`docs/tier-cycle/`, "An operator argument used
/// once and first is substituted"), so it is the one a new operator most needs to reach.
#[test]
fn specialisation_is_checked_and_preserves_meaning_on_terms_drawing_every_operator() {
    specialisation_fuzz(&tatic::lang::term::PrimOp::all(), &Ops::every_safe());
}

/// `redex_ops` are the operators `gen_redex_rich` draws, in the seeds that use it (2 in 5); `program_ops` those of the
/// `gen_program` seeds (1 in 5); the other seeds' generators keep their own lists.
fn specialisation_fuzz(redex_ops: &[tatic::lang::term::PrimOp], program_ops: &Ops) {
    const SEEDS: u64 = 1000;
    const SAMPLE_VALUES: [i64; 7] = [0, 1, -1, 2, -3, 10, -20];
    let engine = wasmtime::Engine::default();
    let (mut specialised, mut distributed, mut folded, mut compiled, mut compiled_specialised, mut ran, mut declined) = (0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32);
    // βv steps whose spine holds an argument that is not a value: an operator tree written in place of its parameter.
    let mut tree_steps = 0u32;
    // For each operator of `redex_ops`, the redex-rich terms that hold it.
    let mut drawn = vec![0u32; redex_ops.len()];
    for seed in 0..SEEDS {
        let mut rng = Rng::new(0x5BEC_1A11_u64 ^ seed);
        let mut s = TermStore::new();
        // Mostly redex-rich terms and the existing programs (recursion,
        // closures), plus some open terms, which the checker rejects.
        let (h, arity, open) = match seed % 5 {
            0 | 2 => {
                let e = gen_redex_rich_with(&mut rng, &mut s, 2, 4, redex_ops);
                let inner = s.abs(e);
                let h = s.abs(inner);
                let text = tatic::lang::syntax::print(&s, h);
                for (n, op) in drawn.iter_mut().zip(redex_ops) {
                    *n += u32::from(text.contains(&format!("({} ", op.name())));
                }
                (h, 2, false)
            }
            4 => {
                // `\x1..xn. v`, with `v` unbound. On odd rounds, `v` is put
                // under a redex, `\x1..xn. (\y. 0) v`: contracting it would
                // hide the UnboundVariable error, so the open-source guard
                // has something to refuse.
                let unbound = gen_unbound_variable(&mut rng, &mut s);
                let (mut arity, mut body) = (0, unbound);
                while let Term::Abs(b) = *s.resolve(body) {
                    arity += 1;
                    body = b;
                }
                let h = if (seed / 5) % 2 == 0 {
                    unbound
                } else {
                    let zero = s.lit(0);
                    let k0 = s.abs(zero);
                    let mut h = s.app(k0, body);
                    for _ in 0..arity {
                        h = s.abs(h);
                    }
                    h
                };
                (h, arity, true)
            }
            _ => {
                let (h, arity, _) = gen_program(&mut rng, &mut s, program_ops);
                (h, arity, false)
            }
        };
        let sp = specialise::specialise(&s, h);
        if open {
            assert!(sp.trace.is_empty(), "seed={seed}: an open source was specialised: {:?}", sp.trace);
            assert_eq!(spec_check::check(&s, h, &sp.trace, sp.term).unwrap_err().reason, "source term has free variables", "seed={seed}");
        } else {
            assert_eq!(spec_check::check(&s, h, &sp.trace, sp.term), Ok(()), "seed={seed}: the checker rejected the specialiser's trace");
        }
        if !sp.trace.is_empty() {
            specialised += 1;
        }
        if sp.trace.iter().any(|t| t.kind == spec_check::Kind::Dist) {
            distributed += 1;
        }
        if sp.trace.iter().any(|t| t.kind == spec_check::Kind::Fold) {
            folded += 1;
        }
        for step in sp.trace.iter().filter(|t| t.kind == spec_check::Kind::BetaV) {
            let mut spine = step.redex;
            while let Term::App(f, a) = *sp.store.resolve(spine) {
                if matches!(sp.store.resolve(a), Term::Prim(..)) {
                    tree_steps += 1;
                    break;
                }
                spine = f;
            }
        }
        let c = compile::compile_specialised(&s, h, arity);
        if let Some(c) = &c {
            compiled += 1;
            if c.term.1 != h {
                compiled_specialised += 1;
            }
            assert_eq!(c.frag.arity, arity, "seed={seed}");
        }
        let module = c.as_ref().map(|c| load_fragment(&engine, &c.frag));
        let typed = tatic::verify::typing::well_typed(&s, h, arity).is_some();
        if c.is_some() && !typed {
            declined += 1;
        }
        let mut jit = JitEngine::new();
        let mut args = vec![0i64; arity];
        for trial in 0..8 {
            for a in args.iter_mut() {
                *a = SAMPLE_VALUES[rng.below(SAMPLE_VALUES.len() as u32) as usize];
            }
            let interpreted = eval::apply_term(&s, h, &args);
            // Exact equality, including which error: βv moves values, which have no effects, and an operator tree only to
            // the first thing its body evaluates (`spec_check.rs`'s header), and a distribute
            // step keeps `eval`'s order (the condition, the arm, then the argument once), so neither can reorder or
            // remove an error, and a fold step replaces an operator that has a value on two literals by it, or an `if`
            // on a literal by the arm `eval` takes.
            assert_eq!(eval::apply_term(&sp.store, sp.term, &args), interpreted, "seed={seed} trial={trial} args={args:?}");
            // The JIT, gate and all, whether or not the term is typed.
            let jitted = jit.apply(&s, h, &args);
            assert_eq!(jitted.as_ref().ok(), interpreted.as_ref().ok(), "seed={seed} trial={trial} args={args:?}: JIT disagrees");
            // Type safety: a simply typed term can't go wrong.
            if typed {
                assert!(
                    !matches!(
                        interpreted,
                        Err(eval::EvalError::TypeError | eval::EvalError::NotAFunction | eval::EvalError::UnboundVariable)
                    ),
                    "seed={seed} trial={trial} args={args:?}: well_typed accepted a term that goes wrong: {interpreted:?} h={}",
                    tatic::lang::syntax::print(&s, h)
                );
            }
            // The compiled output, with nothing between it and the caller.
            // Errors are compared as errors: a compiled one is a trap. Only
            // for a simply typed term: `gen_redex_rich` can use a closure as
            // an `Int` (case 5 puts `g` in scope), and compiled code can't
            // tell them apart (seed 95: `try_compile(h)` returns 310 where
            // `eval` is a TypeError). `jit.rs` declines such terms with the
            // same `typing::well_typed` check.
            if let (Some(c), Some(module)) = (&c, &module)
                && typed
            {
                ran += 1;
                assert_eq!(
                    run_fragment(&engine, module, &args).ok(),
                    interpreted.as_ref().ok().copied(),
                    "seed={seed} trial={trial} args={args:?} specialised={} interpreted={interpreted:?} h={}",
                    c.term.1 != h,
                    tatic::lang::syntax::print(&s, h)
                );
            }
        }
    }
    eprintln!("specialisation fuzz over {} operators: {specialised}/{SEEDS} terms specialised, {compiled} compiled ({compiled_specialised} from a rewrite of the call), {ran} compiled runs compared, {declined} compiled but ill-typed, {distributed} with a distribute step, {folded} with a fold step, {tree_steps} steps with an operator argument", redex_ops.len());
    eprintln!("redex-rich terms holding each operator: {:?}", redex_ops.iter().map(|o| o.name()).zip(&drawn).collect::<Vec<_>>());
    assert!(drawn.iter().all(|&n| n > 0), "an operator of the list was never drawn: {drawn:?}");
    assert!(distributed > 0, "no random term met a distribute step");
    assert!(folded > 0, "no random term met a fold step");
    assert!(tree_steps >= TREE_STEPS_FLOOR, "too few steps substitute an operator argument ({tree_steps}); check gen_redex_rich");
    assert!(declined > 0, "no ill-typed term compiled, so the typing gate went untested");
    assert!(specialised > SEEDS as u32 / 4, "too few terms specialised ({specialised}/{SEEDS}); check gen_redex_rich");
    assert!(compiled_specialised > SEEDS as u32 / 10, "too few specialised terms compiled ({compiled_specialised}/{SEEDS})");
    assert_no_ir_failures();
}
