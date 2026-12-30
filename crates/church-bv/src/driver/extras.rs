//! The mine-and-serve loop's laws: the windows of the stream sequence its children serve and mine (`write_laws`), and the extras
//! each mine takes from a deeper sequence, filtered against the served and held-out laws (`scope_extras`, `filter`, `extra_slices`).
//! The loop's own variables and the variables of one sweep are in the module doc of `driver.rs`.

use super::*;

/// Each mine's slice of a scope's extras list of `len` laws, ordered (loop, mine): `loops` loops of `mines` mines, each
/// mine its own `n` laws (fresh slices: at equal laws per loop they beat a loop's mines sharing one slice, see `EXTRAS_N`);
/// the shortfall if they do not fit.
fn extra_slices(len: usize, loops: usize, mines: usize, n: usize) -> Result<Vec<std::ops::Range<usize>>, usize> {
    let k = loops * mines;
    if k * n > len {
        return Err(k * n - len);
    }
    Ok((0..k).map(|j| j * n..(j + 1) * n).collect())
}

/// The filter drops a twin of a served law (here through `sub(y, 0)`, which normalizes to `y`), a law with a served
/// law's skeleton, a law trivial after normalizing (its sides equal below their roots) and a twin of a held-out law, and
/// keeps an unrelated law.
#[test]
fn the_filter_drops_twins_skeletons_and_trivial_laws() {
    let p = |a: &str, b: &str| (parse_term(a), parse_term(b));
    let served = [p("and(or(x, y), z)", "or(and(x, z), and(y, z))")];
    let held = [p("or(and(x, y), z)", "and(or(x, z), or(y, z))")];
    let twin = p("and(or(x, sub(y, 0)), z)", "or(and(x, z), and(y, z))");
    let skel = p("and(or(x, y), y)", "or(and(x, y), and(y, y))");
    let trivial = p("add(sub(x, x), y)", "add(0, y)");
    let held_twin = p("or(and(x, sub(y, 0)), z)", "and(or(x, z), or(y, z))");
    let other = p("add(add(x, y), z)", "add(x, add(y, z))");
    // `Term` has no `Debug`, so compare texts
    let text = |(a, b): (Term, Term)| format!("{} = {}", a.show(), b.show());
    let kept = |held: &[(Term, Term)]| -> Vec<String> {
        let keep = filter(&served, held);
        [twin, skel, trivial, held_twin, other].into_iter().filter(|l| keep(l)).map(text).collect()
    };
    assert_eq!(kept(&[]), [held_twin, other].map(text), "with no held-out laws the held-out twin stays");
    assert_eq!(kept(&held), [other].map(text));
}

/// Every mine gets its own n laws: the slices are disjoint, in order, and cover the first loops × mines × n laws.
#[test]
fn extra_slices_are_disjoint_and_full() {
    let fresh = extra_slices(100, 3, 2, 10).unwrap();
    assert_eq!(fresh, (0..6).map(|j| 10 * j..10 * (j + 1)).collect::<Vec<_>>());
    // n 0: every mine takes nothing
    assert_eq!(extra_slices(0, 1, 1, 0), Ok(vec![0..0]));
}

/// A list shorter than its slices returns the shortfall.
#[test]
fn extra_slices_refuse_a_short_list() {
    assert_eq!(extra_slices(59, 3, 2, 10), Err(1));
    assert!(extra_slices(60, 3, 2, 10).is_ok());
}

/// Distinct laws for the selection tests: law `i` is `add(.. add(x, y) .. y) = 0` with `i` additions, so its size grows with `i`.
#[cfg(test)]
fn nested_laws(count: usize) -> Vec<(Term, Term)> {
    (0..count).map(|i| ((0..i).fold(Term::v(0), |t, _| Term::op(ADD, t, Term::v(1))), Term::ZERO)).collect()
}


/// The miner names a straggler `a.show() = b.show()` (`read_named_laws`) and credits it by that name; the extras file is
/// written with `law_text`. The labels join the two, so they must stay equal.
#[test]
fn law_text_equals_the_names_the_miner_reads_back() {
    let laws = nested_laws(5);
    let path = std::env::temp_dir().join(format!("law_text_names_{}.txt", std::process::id()));
    std::fs::write(&path, laws.iter().map(|l| law_text(l) + "\n").collect::<String>()).unwrap();
    let names: Vec<String> = crate::search::read_named_laws(path.to_str().unwrap()).into_iter().map(|n| n.0).collect();
    std::fs::remove_file(&path).unwrap();
    assert_eq!(names, laws.iter().map(law_text).collect::<Vec<_>>());
}

#[test]
fn extra_slices_refuse_a_pool_that_does_not_fit() {
    // 3 loops x 2 mines x (pool 4 x n 319) laws needed
    assert_eq!(extra_slices(6 * 4 * 319 - 1, 3, 2, 4 * 319), Err(1));
    assert!(extra_slices(6 * 4 * 319, 3, 2, 4 * 319).is_ok());
}

/// Writes to `path` the laws a child with `env` (over this process's environment) would take from the stream sequence, as
/// `lhs = rhs` lines for `RULEMINER_LAWFILE`/`CHECK_LAWFILE`, and returns the variable that passes them. The sequence is
/// built once per process and salt (`stream_sequence`), where children would each rebuild it.
pub(super) fn write_laws(setup: &Setup, env: &[(String, String)], path: &Path, var: &str) -> (String, String) {
    let laws: Vec<(String, Term, Term)> = window(&|k| child_var(setup, env, k)).into_iter().map(|(a, b)| (String::new(), a, b)).collect();
    std::fs::write(path, laws_text(&laws)).unwrap();
    (var.to_string(), path.display().to_string())
}

/// The law window `get`'s `RULEMINER_*` variables select: phase `RULEMINER_PHASE`'s residue class of
/// `stream_sequence(RULEMINER_SHUFFLE)` (spec §9, plan R1), with `LT_ON_TOP=1` the `lt` streams' share after it
/// (`streams::served_window`).
fn window(get: &dyn Fn(&str) -> Option<String>) -> Vec<(Term, Term)> {
    let n = |k, d: usize| crate::job::parsed(k, get(k).as_deref(), d);
    crate::streams::served_window(n("RULEMINER_SHUFFLE", 0), n("RULEMINER_PHASE", 0), n("RULEMINER_SKIP", 0), n("RULEMINER_LAWS", 250), n("LT_ON_TOP", 0) == 1)
}

/// The value of the child variable `k`: the child's own `pairs` (the last wins), then the driver's `setup`, as a child
/// reads it.
fn child_var(setup: &Setup, pairs: &[(String, String)], k: &str) -> Option<String> {
    pairs.iter().rev().find(|(kk, _)| kk == k).map_or_else(|| setup.var(k).map(str::to_owned), |(_, v)| Some(v.clone()))
}

/// The laws a child of `cfg` takes at phase `phase`: `laws` of them from `skip`, through the variables `run_loop` gives its
/// children.
fn window_laws(setup: &Setup, cfg: &LoopCfg, phase: usize, skip: usize, laws: usize) -> Vec<(Term, Term)> {
    let env = |k: &str| match k {
        "RULEMINER_PHASE" => Some(phase.to_string()),
        "RULEMINER_SKIP" => Some(skip.to_string()),
        "RULEMINER_LAWS" => Some(laws.to_string()),
        _ => child_var(setup, &cfg.env, k),
    };
    window(&env)
}

/// The laws `cfg`'s loop serves, and its mines mine: its K batches of B from OFFSET.
fn served_laws(setup: &Setup, cfg: &LoopCfg) -> Vec<(Term, Term)> {
    window_laws(setup, cfg, cfg.sphase, cfg.offset, cfg.b * cfg.k)
}

/// A loop's served laws read a variable the loop's own env does not set from the driver's `Setup`, as its children do,
/// and a loop's own value wins over the `Setup`'s.
#[test]
fn served_laws_read_the_drivers_setup() {
    let cfg = |env: Vec<(String, String)>| LoopCfg { sphase: 1, b: 2, k: 2, env, ..Default::default() };
    let shuffle = |v: &str| vec![("RULEMINER_SHUFFLE".to_string(), v.to_string())];
    let set = Setup::with_env(shuffle("1"));
    let (plain, own) = (served_laws(&Setup::with_env(vec![]), &cfg(vec![])), served_laws(&Setup::with_env(vec![]), &cfg(shuffle("1"))));
    assert!(plain != own, "the shuffle changes the window");
    assert!(served_laws(&set, &cfg(vec![])) == own, "the Setup's shuffle reaches the window");
    assert!(served_laws(&set, &cfg(shuffle("0"))) == plain, "the loop's own shuffle wins");
}

pub(super) fn law_text((a, b): &(Term, Term)) -> String {
    format!("{} = {}", a.show(), b.show())
}

/// A law's skeleton: every variable (a lone lowercase letter) written `v`, the smaller side first.
fn skeleton(l: &(Term, Term)) -> String {
    let b = law_text(l).into_bytes();
    let e: String = (0..b.len())
        .map(|i| {
            let alone = (i == 0 || !b[i - 1].is_ascii_alphanumeric()) && (i + 1 == b.len() || !b[i + 1].is_ascii_alphanumeric());
            if alone && b[i].is_ascii_lowercase() { 'v' } else { b[i] as char }
        })
        .collect();
    let (a, c) = e.split_once(" = ").unwrap();
    if a <= c { format!("{a} = {c}") } else { format!("{c} = {a}") }
}

/// The filter chain (spec §1) as a predicate: it keeps a law that is not trivial after normalizing (a trivial law follows
/// from equalities of its subterms, which may be served laws), is no twin of a law in `served` or `held` (so no held-out
/// law reaches a mine) and has no served law's skeleton.
fn filter(served: &[(Term, Term)], held: &[(Term, Term)]) -> impl Fn(&(Term, Term)) -> bool {
    let keys: hashbrown::HashSet<(Term, Term)> = served.iter().chain(held).filter_map(|(a, b)| twin_key(a, b)).collect();
    let skels: hashbrown::HashSet<String> = served.iter().map(skeleton).collect();
    move |l| twin_key(&l.0, &l.1).is_some_and(|k| !keys.contains(&k)) && !skels.contains(&skeleton(l))
}

/// Laws each mine takes from its scope's extras (n): fresh slices of 317-319 had held-out M 5291 against 6400 for the
/// earlier shared slices of the 2-growth phase 0, at 7.0 G of walk against 1.5 (run `2026-10-27-xgrid-f4950h`, gate
/// salts 1-3). Over the measured fresh arms (n 319-688) held-out M fell about 770 per e-fold of n with no knee and walk
/// grew about linearly in n, so n is a price (docs/tier-cycle/ "Count and slicing"); nothing below 319 was measured.
/// The variable `EXTRAS_N` overrides it.
const EXTRAS_N: usize = 319;

/// The first `want` laws of `seq` that `keep` keeps, in order (fewer if it ends first): `seq.iter().filter(keep).take(want)`,
/// reading `seq` in chunks, so only as far as the `want` laws need.
fn take_kept(seq: &crate::streams::LazySeq, keep: &dyn Fn(&(Term, Term)) -> bool, want: usize) -> Vec<(Term, Term)> {
    let (mut out, mut at) = (vec![], 0);
    while out.len() < want {
        let chunk = seq.range(at, at + (want - out.len()).max(64));
        if chunk.is_empty() {
            break;
        }
        at += chunk.len();
        let room = want - out.len();
        out.extend(chunk.into_iter().filter(|l| keep(l)).take(room));
    }
    out
}

/// Draws one scope's extras (spec §1-3; docs/tier-cycle/ "Count and slicing"): the stream sequence at the scope's
/// salt (+ 1000 × `GEN_DRAW`, default 0) grown as deep as the deepest held-out band (`held_levels`), every phase and
/// size, the first laws the filter keeps against the laws `scope`'s loops serve and the held-out laws, n (`EXTRAS_N`)
/// for each mine in fresh slices. Sets each loop's `extras` and `extra_at`, or says by how much the sequence is short.
pub(super) fn scope_extras(setup: &Setup, scope: &mut [LoopCfg]) -> Result<(), String> {
    use crate::classes::{held_laws, HELD_BANDS};
    let c = scope[0].clone();
    let var = |k| child_var(setup, &c.env, k);
    let shuffle: usize = crate::job::parsed("RULEMINER_SHUFFLE", var("RULEMINER_SHUFFLE").as_deref(), 0);
    let salt = shuffle + 1000 * setup.or("GEN_DRAW", 0usize);
    let plan = crate::miner::ExtrasPlan::from_vars(setup, EXTRAS_N)?;
    let deep = extras_sequence(&plan, salt, shuffle);
    let served: Vec<(Term, Term)> = scope.iter().flat_map(|c| served_laws(setup, c)).collect();
    let held: Vec<(Term, Term)> = HELD_BANDS.into_iter().flat_map(held_laws).chain(crate::held_lt::held_lt_laws()).collect();
    let (n, pool, mines) = (plan.n, plan.pool, c.mines.len());
    let keep = filter(&served, &held);
    // with `EXTRAS_SELECT` each mine gets its whole pool and the miner keeps n (`ExtrasPlan::child_env`, `run_loop`)
    let per_mine = plan.per_mine();
    let mut laws = take_kept(&deep, &keep, scope.len() * mines * per_mine);
    // the error reads the whole sequence's length: the filter runs to its end, on a run that stops anyway
    let short = |laws: &[(Term, Term)], per: usize, what: &str, of: &crate::streams::LazySeq| {
        extra_slices(laws.len(), scope.len(), mines, per).map_err(|short| {
            format!("{}: the {what}extras sequence of {} laws keeps {}, {short} short of {} loops x {mines} mines x POOL {pool} x n {n}", c.out.display(), of.total(), laws.len(), scope.len())
        })
    };
    let mut at = short(&laws, per_mine, "", &deep)?;
    // `LT_ON_TOP=1`: each mine's slice, then its `lt_share` of the `lt` streams' own deep sequence, filtered alike
    if crate::job::parsed("LT_ON_TOP", var("LT_ON_TOP").as_deref(), 0usize) == 1 && per_mine > 0 {
        if plan.by.is_some() {
            return Err("LT_ON_TOP: the lt share is added to each mine's laws, so it needs EXTRAS_SELECT unset".into());
        }
        let m = crate::streams::lt_extras(var("LT_EXTRAS_N").as_deref(), per_mine);
        let deep_lt = &crate::streams::stream_sequences_over(&crate::streams::lt_stream_sets(), salt, &[crate::classes::held_levels(HELD_BANDS.into_iter().max().unwrap())])[0];
        let lt = take_kept(deep_lt, &keep, scope.len() * mines * m);
        let lt_at = short(&lt, m, "lt ", deep_lt)?;
        laws = at.iter().zip(&lt_at).flat_map(|(a, b)| laws[a.clone()].iter().chain(&lt[b.clone()]).copied().collect::<Vec<_>>()).collect();
        at = extra_slices(laws.len(), scope.len(), mines, per_mine + m).expect("the blocks fit by construction");
    }
    println!("GEN {}: n {n}, pool {pool}, select {:?}, {} laws from a sequence read to {} laws", c.out.display(), plan.by, laws.len(), deep.read());
    let laws = std::sync::Arc::new(laws);
    for (i, cfg) in scope.iter_mut().enumerate() {
        cfg.extras = laws.clone();
        cfg.extra_at = at[i * mines..(i + 1) * mines].to_vec();
        cfg.plan = plan.clone();
    }
    Ok(())
}

/// The sequence `scope_extras` draws from: grown as deep as the deepest held-out band at `salt`, built once per process,
/// salt and growth count (its `STREAMS` lines give the time); where the served laws' salt (`shuffle`) is the extras', one
/// build gives both sequences. A mine that takes no law (`EXTRAS_N=0`) needs none.
fn extras_sequence(plan: &crate::miner::ExtrasPlan, salt: usize, shuffle: usize) -> std::sync::Arc<crate::streams::LazySeq> {
    use crate::classes::{held_levels, HELD_BANDS};
    let deep_levels = held_levels(HELD_BANDS.into_iter().max().unwrap());
    if plan.per_mine() == 0 {
        std::sync::Arc::new(crate::streams::LazySeq::empty())
    } else if salt == shuffle {
        stream_sequences(salt, &[deep_levels, STREAM_LEVELS]).swap_remove(0)
    } else {
        stream_sequence(salt, deep_levels)
    }
}

/// What `scope_extras` hands the mines from the lazy sequences is what the eager build gives, law for law and slice for
/// slice: the extras the filter keeps against three loops' served laws (phases 1-3, the default 3 mines each) and the
/// held-out laws, with each salt of 1-3, with `LT_ON_TOP=1` (the `lt` streams' served windows and their own extras on top),
/// and with `GEN_DRAW=1`, where the extras' salt (+ 1000) is not the shuffle's. The lazy build read far less than the whole
/// sequence. The eager build is `streams::build_streams` filtering every stream whole. About 135 s a case on 4 threads, 9.9 GB at the peak (run `2026-12-03-tpland-lazy-eager2`, before a whole read dropped its filters); 168 s for the five cases and 8.9 GB with the streams' classes in sweeps (run `2026-12-10-h2-lazy-eager`). Run it alone: a test that reads a sequence whole in the same process fails its read count.
#[test]
#[ignore]
fn the_lazy_streams_serve_what_the_eager_ones_do() {
    use crate::classes::{held_laws, held_levels, HELD_BANDS};
    use crate::streams::{build_streams, lt_extras, lt_share, lt_stream_sets, merge_streams, residue, stream_sequence, stream_sets, STREAM_BUDGET};
    let deep = held_levels(HELD_BANDS.into_iter().max().unwrap());
    let held: Vec<(Term, Term)> = HELD_BANDS.into_iter().flat_map(held_laws).chain(crate::held_lt::held_lt_laws()).collect();
    let eager = |sets: &[Vec<usize>], salt: usize, levels: usize| merge_streams(&build_streams(sets, salt, STREAM_BUDGET, deep, 4), levels);
    // (RULEMINER_SHUFFLE, GEN_DRAW, LT_ON_TOP)
    for (shuffle, draw, lt) in [(1, 0, false), (2, 0, false), (3, 0, false), (1, 0, true), (2, 1, true)] {
        let case = format!("shuffle {shuffle}, draw {draw}, lt {lt}");
        let (salt, mines, per) = (shuffle + 1000 * draw, 3, EXTRAS_N);
        let mut scope: Vec<LoopCfg> = (1..=3)
            .map(|p| LoopCfg {
                mines: schedule("loop", 0, 150, 4),
                rounds: usize::MAX,
                sphase: p,
                b: 150,
                k: 4,
                env: vec![("RULEMINER_SHUFFLE".into(), shuffle.to_string()), ("LT_ON_TOP".into(), (lt as usize).to_string())],
                ..Default::default()
            })
            .collect();
        scope_extras(&Setup::with_env(vec![("GEN_DRAW".into(), draw.to_string())]), &mut scope).unwrap();
        // the eager oracle: the served windows (`served_window`), then the first laws the filter keeps from the deep sequence
        let loops_seq = eager(&stream_sets(), shuffle, STREAM_LEVELS);
        let lt_loops = if lt { eager(&lt_stream_sets(), shuffle, STREAM_LEVELS) } else { vec![] };
        let (s, n) = lt_share(0, 600);
        let served: Vec<(Term, Term)> = (1..=3).flat_map(|p| residue(&loops_seq, p, 0, 600).into_iter().chain(residue(&lt_loops, p, s, n))).collect();
        drop(loops_seq);
        let deep_seq = eager(&stream_sets(), salt, deep);
        let keep = filter(&served, &held);
        let want = 3 * mines * per;
        let base: Vec<(Term, Term)> = deep_seq.iter().filter(|l| keep(l)).take(want).copied().collect();
        let (expect, block) = if lt {
            let m = lt_extras(None, per);
            let lt_seq: Vec<(Term, Term)> = eager(&lt_stream_sets(), salt, deep).into_iter().filter(|l| keep(l)).take(3 * mines * m).collect();
            let all = (0..3 * mines).flat_map(|j| base[j * per..(j + 1) * per].iter().chain(&lt_seq[j * m..(j + 1) * m])).copied().collect();
            (all, per + m)
        } else {
            (base, per)
        };
        assert!(expect.len() == 3 * mines * block && *scope[0].extras == expect, "{case}: extras differ ({} against {})", scope[0].extras.len(), expect.len());
        for (i, cfg) in scope.iter().enumerate() {
            assert!(cfg.extra_at == (0..mines).map(|j| (i * mines + j) * block..(i * mines + j + 1) * block).collect::<Vec<_>>(), "{case}: loop {i}'s slices differ");
        }
        let read = stream_sequence(salt, deep).read();
        println!("LAZY {case}: deep read {read} of {}", deep_seq.len());
        assert!(read * 10 < deep_seq.len(), "{case}: the lazy build read {read} of {}", deep_seq.len());
    }
}

/// A mine that takes no law (`EXTRAS_N=0`) builds no sequence: the deep build takes about 30 s.
#[test]
fn no_extras_sequence_when_mines_take_none() {
    let plan = crate::miner::ExtrasPlan::from_vars(&Setup::with_env(vec![("EXTRAS_N".into(), "0".into())]), EXTRAS_N).unwrap();
    assert_eq!(extras_sequence(&plan, 0, 0).total(), 0);
}
