//! The law supply: operator-set streams of open laws (`stream_candidates`, filtered on demand by `LazyStream`), merged round-robin per salt into the memoized
//! sequence the loops and the extras read (`stream_sequence`, a `LazySeq`), and the phase windows over it (`residue`).

use super::rewrite::Node;
use super::search::{leaves3, mk};
use super::*;
use hashbrown::HashSet;

/// The rotation (spec decision 8): every set of two and three of the seven bit-vector operators, none with `lt`.
#[test]
pub fn stream_sets_are_the_pairs_and_triples() {
    let sets = stream_sets();
    assert_eq!(sets.len(), 56);
    assert_eq!(sets.iter().filter(|s| s.len() == 2).count(), 21);
    assert!(sets.iter().all(|s| (2..=3).contains(&s.len()) && !s.contains(&LT)));
}

/// Review Focus 3: a stream is the same laws in the same order on every call (two direct calls, not the memo); another
/// salt gives other laws; every law's sides use only the set's operators, the table leaves it open, and it agrees on
/// the 4096 width-8 inputs.
#[test]
pub fn stream_laws_are_deterministic_and_open() {
    let ops = [ADD, SHR1];
    let (a, b) = (stream_laws(&ops, 1, 2000, 2), stream_laws(&ops, 1, 2000, 2));
    assert!(a.len() > 20, "{} laws", a.len());
    assert!(a == b, "same salt, other laws or order");
    assert!(a != stream_laws(&ops, 2, 2000, 2), "another salt, the same laws");
    fn within(t: &Term, ops: &[usize]) -> bool {
        match *t.node() {
            Node::Op(o, x, y) => ops.contains(&o) && within(&x, ops) && within(&y, ops),
            _ => true,
        }
    }
    let c = crate::classes::Classes::get();
    let job = &mut Job::new(Setup::process());
    let mut r8 = width8();
    tatic_kernel::scoped(|| {
        let memo = &mut crate::classes::NormalForms::default();
        for ((x, y), _) in &a {
            assert!(within(x, &ops) && within(y, &ops), "{} = {}", x.show(), y.show());
            assert!(c.normalize(job, 4, 3, x, memo) != c.normalize(job, 4, 3, y, memo), "closed: {} = {}", x.show(), y.show());
            assert!(r8.agree(x, y), "{} = {}", x.show(), y.show());
        }
    });
}

/// Phases are residue classes at `STREAM_STRIDE`, windowed by skip and count.
#[test]
pub fn residue_takes_a_phase_window() {
    let seq: Vec<(Term, Term)> = (0..40).map(|i| (Term::v(0), (0..i).fold(Term::v(1), |t, _| Term::op(ADD, t, Term::v(2))))).collect();
    let at = |w: Vec<(Term, Term)>| w.iter().map(|l| seq.iter().position(|s| s == l).unwrap()).collect::<Vec<_>>();
    assert_eq!(at(residue(&seq, 1, 0, 3)), [1, 5, 9]);
    assert_eq!(at(residue(&seq, 2, 1, 2)), [6, 10]);
    assert_eq!(at(residue(&seq, 3, 9, 5)), [39]);
}

/// The streams' operator sets (spec decision 8): every set of two and three of the seven bit-vector operators, in the
/// order of their bit masks over `[ADD, AND, OR, XOR, SUB, SHL1, SHR1]` (as `docs/runs/2026-10-23/scripts/mix_streams.sh`).
pub fn stream_sets() -> Vec<Vec<usize>> {
    let ops = [ADD, AND, OR, XOR, SUB, SHL1, SHR1];
    (1u32..128).filter(|m| matches!(m.count_ones(), 2 | 3)).map(|m| (0..7).filter(|i| m >> i & 1 == 1).map(|i| ops[i]).collect()).collect()
}

/// The 7 `lt` streams: `lt` paired with each bit-vector operator, in `stream_sets`' operator order.
pub fn lt_stream_sets() -> Vec<Vec<usize>> {
    [ADD, AND, OR, XOR, SUB, SHL1, SHR1].iter().map(|&op| vec![LT, op]).collect()
}

/// The `lt` share of a window of `laws` from `skip`: the window of the `lt` streams' own sequence that serves them at the
/// 56 streams' rate per stream (7 laws on top of every 56), as `(skip, laws)`. Consecutive windows tile, since each end is
/// the share of the end below it.
pub fn lt_share(skip: usize, laws: usize) -> (usize, usize) {
    let at = |i: usize| i * lt_stream_sets().len() / stream_sets().len();
    (at(skip), at(skip + laws) - at(skip))
}

/// The `lt` extras a mine is served on top of its `per_mine` extras with `LT_ON_TOP=1`: `LT_EXTRAS_N` if set, else their
/// `lt_share` (w1, 2026-11-27: so a run at main's extras can get the `lt` laws a large-extras run gets).
pub fn lt_extras(env: &dyn Fn(&str) -> Option<String>, per_mine: usize) -> usize {
    crate::search::num(env, "LT_EXTRAS_N", lt_share(0, per_mine).1)
}

/// The words served on top of the plain window: `lt` with `lt_on_top`. The miner caps the candidates naming each set of
/// them apart (`miner::capped`).
pub fn top_words(lt_on_top: bool) -> &'static [usize] {
    if lt_on_top { &[LT] } else { &[] }
}

/// A served window (phase `phase`'s residue of `stream_sequence(salt)`, `laws` of them from `skip`), with `lt_on_top`
/// the `lt` streams' own sequence's window at `lt_share` after it: the 56 streams' laws are the same with or without.
pub fn served_window(salt: usize, phase: usize, skip: usize, laws: usize, lt_on_top: bool) -> Vec<(Term, Term)> {
    let mut w = stream_sequence(salt, STREAM_LEVELS).window(phase, skip, laws);
    if lt_on_top {
        let (s, n) = lt_share(skip, laws);
        w.extend(stream_sequences_over(&lt_stream_sets(), salt, &[STREAM_LEVELS])[0].window(phase, s, n));
    }
    w
}

/// `lt_share` gives 7 of every 56, and windows that tile keep tiling.
#[test]
fn lt_share_tiles() {
    assert_eq!(lt_share(0, 56), (0, 7));
    assert_eq!(lt_share(0, 300), (0, 37));
    let (a, b) = (lt_share(0, 100), lt_share(100, 100));
    assert_eq!(a.0 + a.1, b.0);
    assert_eq!(b.0 + b.1, lt_share(0, 200).1);
}

/// A mine's `lt` extras are its extras' `lt_share` unless `LT_EXTRAS_N` names a count.
#[test]
fn lt_extras_default_to_the_share() {
    assert_eq!(lt_extras(&|_| None, 319), 39);
    assert_eq!(lt_extras(&|k| (k == "LT_EXTRAS_N").then(|| "728".to_string()), 319), 728);
}

/// With `lt` on top a window is the plain one, then laws that all hold `lt`.
#[test]
fn lt_on_top_keeps_the_plain_window_first() {
    let plain = served_window(1, 1, 0, 40, false);
    let top = served_window(1, 1, 0, 40, true);
    assert!(top[..plain.len()] == plain[..]);
    assert_eq!(top.len(), plain.len() + 5);
    assert!(top[plain.len()..].iter().all(|(a, b)| a.contains_op(LT) || b.contains_op(LT)));
}

/// Terms grown per level of a stream (the probe's budget, docs/tier-cycle/ "Triples match pairs per grown term").
pub const STREAM_BUDGET: usize = 20000;

/// The stream laws' variables (`x`, `y`, `z`).
pub const STREAM_VARS: usize = 3;
// `Term::occurrences` counts into `[usize; 8]` (scorer features): a variable index must stay below 8
const _: () = assert!(STREAM_VARS <= 8);
/// Growth levels of a stream.
pub const STREAM_LEVELS: usize = 2;
/// Phases of the stream sequence: a sweep's loops serve 1-3 (spec §9); 0 fed the mines' extras until 2026-10-28 and is
/// left to a single loop's default SPHASE.
pub const STREAM_STRIDE: usize = 4;

/// The 4096 pseudo-random width-8 inputs an open law must agree on (the probe's): width 4 only conjectured it.
fn width8() -> ValueMemo<u8> {
    let mut seed = 0x6a09_e667_f3bc_c908u128;
    let vars: std::sync::Arc<[Box<[u8]>]> = (0..3)
        .map(|_| {
            (0..4096)
                .map(|_| {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    (seed >> 40) as u8
                })
                .collect()
        })
        .collect();
    ValueMemo::new(8, 4096, vars)
}

/// A stream's candidates (spec §9; the probe `open_law_counts`, `docs/runs/2026-10-23/patches/open_law_counts_table.patch`):
/// seeds are the class table's representatives whose operators lie in `ops`; `levels` times, one leaf of a term is grown into
/// one of the seeds' operators over two leaves (`shl1` and `shr1` over one), padding dropped, about `budget` terms per
/// level drawn by `salt`. Laws are grouped by width-4 values as `pool_conjectures` does, have a grown side, use all three
/// variables, and are shuffled by `salt`; each comes with its depth, the level of its deeper side. The filter (`Filter`)
/// has not run.
///
/// The candidates of depth at most `d` are the stream grown `d` times, in its order (`at_depth`;
/// `a_deeper_stream_restricted_is_the_shallow_one`): levels up to `d` draw the same terms, a group's head is its least
/// member by level so a deeper member never heads a shallower one, and `shuffled` sorts by a key of the law alone.
fn stream_candidates(ops: &[usize], salt: usize, budget: usize, levels: usize) -> Vec<((Term, Term), usize)> {
    let c = crate::classes::Classes::get();
    fn within(t: Term, ops: &[usize]) -> bool {
        match *t.node() {
            Node::Op(o, a, b) => ops.contains(&o) && within(a, ops) && within(b, ops),
            _ => true,
        }
    }
    let mut seeds: Vec<Term> = c.reps().filter(|t| within(*t, ops)).collect();
    seeds.sort_unstable();
    fn ops_of(t: Term, out: &mut std::collections::BTreeSet<usize>) {
        if let Node::Op(o, a, b) = *t.node() {
            out.insert(o);
            ops_of(a, out);
            ops_of(b, out);
        }
    }
    // the leaf positions of a term (a shift's second operand is not one), and the term with leaf `k` replaced by `g`
    fn leaf_count(t: Term) -> usize {
        match *t.node() {
            Node::Op(SHL1 | SHR1, a, _) => leaf_count(a),
            Node::Op(_, a, b) => leaf_count(a) + leaf_count(b),
            _ => 1,
        }
    }
    fn replaced(t: Term, k: &mut Option<usize>, g: Term) -> Term {
        match *t.node() {
            Node::Op(o @ (SHL1 | SHR1), a, b) => Term::op(o, replaced(a, k, g), b),
            Node::Op(o, a, b) => {
                let a = replaced(a, k, g);
                Term::op(o, a, replaced(b, k, g))
            }
            _ => match *k {
                Some(0) => {
                    *k = None;
                    g
                }
                Some(i) => {
                    *k = Some(i - 1);
                    t
                }
                None => t,
            },
        }
    }
    let mut grown_ops = std::collections::BTreeSet::new();
    seeds.iter().for_each(|t| ops_of(*t, &mut grown_ops));
    let leaves = &leaves3();
    let grow: Vec<Term> = grown_ops
        .iter()
        .flat_map(|&o| if o == SHL1 || o == SHR1 { leaves.iter().map(|a| mk(o, a, &Term::ZERO)).collect::<Vec<_>>() } else { leaves.iter().flat_map(|a| leaves.iter().map(move |b| mk(o, a, b))).collect() })
        .collect();
    // without the grafts that equal a leaf: a class is its first term, and the leaves come first
    let classes = value_classes(&leaves.iter().chain(&grow).copied().collect::<Vec<_>>(), 4, 3);
    let grow: Vec<Term> = grow.into_iter().zip(&classes[leaves.len()..]).filter(|(_, c)| **c as usize >= leaves.len()).map(|(g, _)| g).collect();
    let mut level: hashbrown::HashMap<Term, usize> = seeds.iter().map(|t| (*t, 0)).collect();
    // the pool, in growth order: a term's rank is its level, and a group's head the least by (level, text)
    let mut pool: Vec<(usize, Term)> = seeds.iter().map(|t| (0, *t)).collect();
    let (mut base, mut i) = (seeds.clone(), 0u64);
    for l in 1..=levels {
        let total: usize = base.iter().map(|t| leaf_count(*t)).sum::<usize>() * grow.len();
        let mut next = vec![];
        for t in &base {
            for p in 0..leaf_count(*t) {
                for g in &grow {
                    i += 1;
                    if (tatic_rng::mix64(i ^ tatic_rng::mix64(salt as u64 + 13 * l as u64)) % total.max(1) as u64) < budget as u64 {
                        let w = replaced(*t, &mut Some(p), *g);
                        if !level.contains_key(&w) {
                            level.insert(w, l);
                            next.push(w);
                            pool.push((l, w));
                        }
                    }
                }
            }
        }
        base = next;
    }
    let laws: Vec<(Term, Term)> =
        pool_conjectures(pool, 4, 3).into_iter().filter(|(a, b)| level[a].max(level[b]) > 0 && (0..3).all(|v| a.has_var(v) || b.has_var(v))).collect();
    shuffled(laws, salt).into_iter().map(|(a, b)| ((a, b), level[&a].max(level[&b]))).collect()
}

/// A stream's filter state: the normal forms and width-8 values its candidates share.
struct Filter {
    memo: crate::classes::NormalForms,
    r8: ValueMemo<u8>,
}

impl Filter {
    fn new() -> Filter {
        Filter { memo: Default::default(), r8: width8() }
    }
    /// Whether `(a, b)` is kept: the table leaves it open (its sides' normal forms differ) and it agrees on `width8`'s
    /// inputs. Run in `tatic_kernel::scoped`.
    fn keeps(&mut self, job: &Job, a: &Term, b: &Term) -> bool {
        let c = crate::classes::Classes::get();
        c.normalize(job, 4, 3, a, &mut self.memo) != c.normalize(job, 4, 3, b, &mut self.memo) && self.r8.agree(a, b)
    }
}

/// One stream (spec §9; the probe `open_law_counts`, `docs/runs/2026-10-23/patches/open_law_counts_table.patch`): the
/// candidates of `stream_candidates` kept when the table leaves them open (normal forms differ) and they agree on
/// `width8`'s inputs. Each law comes with its depth, the level of its deeper side. The
/// eager oracle of `LazyStream`, which `stream_sequences` reads only as far as its consumers do (tests only).
///
/// The laws of depth at most `d` are the stream grown `d` times, in its order (`at_depth`;
/// `a_deeper_stream_restricted_is_the_shallow_one`): levels up to `d` draw the same terms, a group's head is its least
/// member by level so a deeper member never heads a shallower one, and `shuffled` sorts by a key of the law alone.
#[cfg(test)]
pub fn stream_laws(ops: &[usize], salt: usize, budget: usize, levels: usize) -> Vec<((Term, Term), usize)> {
    let cands = stream_candidates(ops, salt, budget, levels);
    let job = &mut Job::new(Setup::process());
    let mut filter = Filter::new();
    let mut out = vec![];
    tatic_kernel::scoped(|| {
        for (law, level) in cands {
            if filter.keeps(job, &law.0, &law.1) {
                out.push((law, level));
            }
        }
    });
    out
}

/// A stream's laws of depth at most `d`, in its order.
#[cfg(test)]
pub fn at_depth(laws: &[((Term, Term), usize)], d: usize) -> Vec<(Term, Term)> {
    laws.iter().filter(|(_, l)| *l <= d).map(|(law, _)| *law).collect()
}

/// The law sequence for `salt` with the table's representatives grown `levels` times (spec §9; the loops use
/// `STREAM_LEVELS`): the 56 streams (`stream_sets`, `STREAM_BUDGET`) interleaved round-robin, a law kept at its first
/// appearance. One growth count of `stream_sequences`.
pub fn stream_sequence(salt: usize, levels: usize) -> std::sync::Arc<LazySeq> {
    stream_sequences(salt, &[levels]).pop().unwrap()
}

/// The sequences for `salt` at each of `levels`, from one build of the streams at the deepest of them that is not built
/// yet: a process that needs several asks for them together, deepest work done once (the shallower are its laws of
/// lower depth, `at_depth`). Each is built once per process, salt and growth count, on `STREAM_THREADS` threads
/// (default 4, so three gate processes fill the 12-core cap; clamped to 1..=12). The build grows and groups the streams'
/// candidates; the filter runs later, only as far as a sequence is read (`LazySeq`).
pub fn stream_sequences(salt: usize, levels: &[usize]) -> Vec<std::sync::Arc<LazySeq>> {
    stream_sequences_over(&stream_sets(), salt, levels)
}

/// `stream_sequences` over the streams of `sets`; the set list is part of the memo key.
pub fn stream_sequences_over(sets: &[Vec<usize>], salt: usize, levels: &[usize]) -> Vec<std::sync::Arc<LazySeq>> {
    type Key = (Vec<Vec<usize>>, usize, usize);
    static MEMO: crate::task::SharedMemo<Key, std::sync::Arc<LazySeq>> = crate::task::SharedMemo::new();
    let threads = Setup::process().or("STREAM_THREADS", 4).clamp(1, 12);
    let key = |l: usize| (sets.to_vec(), salt, l);
    let deepest = levels.iter().copied().filter(|&l| MEMO.get(&key(l)).is_none()).max();
    let streams = std::cell::OnceCell::new();
    levels
        .iter()
        .map(|&l| MEMO.with(key(l), || std::sync::Arc::new(LazySeq::new(streams.get_or_init(|| build_lazy_streams(sets, salt, STREAM_BUDGET, deepest.unwrap(), threads)).clone(), l, threads)), |s| s.clone()))
        .collect()
}

/// A stream whose filter runs on demand: its candidates (`stream_candidates`) in order, and the verdict of each as it
/// is asked. A verdict is a pure function of the law, so any order of asking gives the stream `stream_laws` gives.
struct LazyStream {
    cands: Vec<((Term, Term), usize)>,
    /// `kept[i]`: whether candidate `i` is kept (`Filter::keeps`), `None` until asked.
    kept: Vec<Option<bool>>,
    /// Candidates not asked yet.
    unasked: usize,
    /// The filter's memos, dropped with the last verdict: a sequence read whole keeps the verdicts, not 56 filters.
    filter: Option<Filter>,
}

/// A view of one stream at one depth: the kept laws of depth at most the view's, read up to candidate `pos`.
#[derive(Default)]
struct View {
    pos: usize,
    laws: Vec<(Term, Term)>,
}

impl LazyStream {
    /// Advances `view` over the candidates until it holds `want` laws of depth at most `levels` or the stream ends.
    /// Runs the filter on the candidates it reads and no other.
    fn extend(&mut self, view: &mut View, levels: usize, want: usize) {
        if view.laws.len() >= want || view.pos >= self.cands.len() {
            return;
        }
        let job = &Job::new(Setup::process());
        tatic_kernel::scoped(|| {
            while view.laws.len() < want && view.pos < self.cands.len() {
                let (law, depth) = self.cands[view.pos];
                if depth <= levels {
                    let kept = match self.kept[view.pos] {
                        Some(k) => k,
                        None => {
                            let k = self.filter.get_or_insert_with(Filter::new).keeps(job, &law.0, &law.1);
                            self.kept[view.pos] = Some(k);
                            self.unasked -= 1;
                            k
                        }
                    };
                    if kept {
                        view.laws.push(law);
                    }
                }
                // after the verdict is stored: a filter that unwinds leaves the candidate unread, not skipped
                view.pos += 1;
            }
        });
        if self.unasked == 0 {
            self.filter = None;
        }
    }
}

/// The streams of `sets` on `threads` threads, each taking the next stream when free (their costs differ), in `sets` order,
/// as `LazyStream`s: grown, grouped and shuffled, not yet filtered. A stream's candidates are a pure function of its
/// operators, salt, budget and growth count, so the result is the same at any thread count.
fn build_lazy_streams(sets: &[Vec<usize>], salt: usize, budget: usize, levels: usize, threads: usize) -> std::sync::Arc<Vec<std::sync::Mutex<LazyStream>>> {
    let t0 = std::time::Instant::now();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut streams: Vec<Option<LazyStream>> = sets.iter().map(|_| None).collect();
    std::thread::scope(|sc| {
        let worker = || {
            let mut built = vec![];
            loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(ops) = sets.get(i) else { break built };
                let cands = stream_candidates(ops, salt, budget, levels);
                built.push((i, LazyStream { kept: vec![None; cands.len()], unasked: cands.len(), cands, filter: None }));
            }
        };
        let handles: Vec<_> = (0..threads.min(sets.len())).map(|_| std::thread::Builder::new().stack_size(tatic_kernel::CHECK_STACK).spawn_scoped(sc, worker).unwrap()).collect();
        for h in handles {
            for (i, s) in h.join().unwrap() {
                streams[i] = Some(s);
            }
        }
    });
    println!("STREAMS salt {salt}, {levels} growths: {} streams in {:.1}s on {threads} threads", streams.len(), t0.elapsed().as_secs_f64());
    std::sync::Arc::new(streams.into_iter().map(|s| std::sync::Mutex::new(s.unwrap())).collect())
}

/// The sequence of a build's laws of depth at most `levels`: the streams' kept laws (`LazyStream`) interleaved round-robin,
/// a law kept at its first appearance, as `merge_streams` does for whole streams. It filters only as far as it is read:
/// `range` asks for a prefix, and each stream's filter runs until the rounds that prefix needs are merged (whole rounds,
/// so up to one round of 56 laws more than asked).
pub struct LazySeq {
    streams: std::sync::Arc<Vec<std::sync::Mutex<LazyStream>>>,
    /// Each stream's candidate count (fixed at the build): a reader that needs no filtering takes no stream's lock.
    lens: Vec<usize>,
    levels: usize,
    threads: usize,
    state: std::sync::Mutex<SeqState>,
}

#[derive(Default)]
struct SeqState {
    views: Vec<std::sync::Mutex<View>>,
    /// Rounds merged: round `i` is every stream's `i`-th kept law.
    rounds: usize,
    seen: HashSet<(Term, Term)>,
    seq: Vec<(Term, Term)>,
    /// Every round that has a law is merged: `seq` is the whole sequence.
    done: bool,
}

impl LazySeq {
    fn new(streams: std::sync::Arc<Vec<std::sync::Mutex<LazyStream>>>, levels: usize, threads: usize) -> LazySeq {
        let views = streams.iter().map(|_| Default::default()).collect();
        let lens = streams.iter().map(|s| s.lock().unwrap_or_else(|e| e.into_inner()).cands.len()).collect();
        LazySeq { streams, lens, levels, threads, state: std::sync::Mutex::new(SeqState { views, ..Default::default() }) }
    }

    /// The sequence of no law.
    pub fn empty() -> LazySeq {
        LazySeq::new(Default::default(), 0, 1)
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, SeqState> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Merges rounds until `n` laws are in `seq` or no round is left.
    fn ensure(&self, n: usize) {
        let mut guard = self.lock();
        let st = &mut *guard;
        let cap = self.lens.iter().copied().max().unwrap_or(0);
        while st.seq.len() < n && !st.done {
            // the rounds the shortfall needs if no law repeats: one more round gives one law per stream
            let more = (n - st.seq.len()).div_ceil(self.streams.len().max(1)).max(1);
            let mut target = st.rounds.saturating_add(more).min(cap);
            self.extend_views(st, target);
            // every stream has ended: the rounds left merge at once, not one request at a time
            if self.ended(st) {
                target = cap;
            }
            for i in st.rounds..target {
                for v in &st.views {
                    let law = v.lock().unwrap_or_else(|e| e.into_inner()).laws.get(i).copied();
                    if let Some(l) = law {
                        if st.seen.insert(l) {
                            st.seq.push(l);
                        }
                    }
                }
            }
            st.rounds = target;
            st.done = target >= cap;
        }
    }

    /// Every view has read its whole stream.
    fn ended(&self, st: &SeqState) -> bool {
        self.lens.iter().zip(&st.views).all(|(&len, v)| v.lock().unwrap_or_else(|e| e.into_inner()).pos >= len)
    }

    /// Every stream's view holds `want` laws, or its stream ended: on `threads` threads, each taking the next stream.
    fn extend_views(&self, st: &SeqState, want: usize) {
        if self.ended(st) {
            return;
        }
        let next = std::sync::atomic::AtomicUsize::new(0);
        let worker = || {
            while let Some((stream, view)) = {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                self.streams.get(i).zip(st.views.get(i))
            } {
                let (mut s, mut v) = (stream.lock().unwrap_or_else(|e| e.into_inner()), view.lock().unwrap_or_else(|e| e.into_inner()));
                s.extend(&mut v, self.levels, want);
            }
        };
        std::thread::scope(|sc| {
            let handles: Vec<_> = (0..self.threads.min(self.streams.len())).map(|_| std::thread::Builder::new().stack_size(tatic_kernel::CHECK_STACK).spawn_scoped(sc, worker).unwrap()).collect();
            handles.into_iter().for_each(|h| h.join().unwrap());
        });
    }

    /// The laws at positions `from..to` of the sequence, fewer where it ends sooner.
    pub fn range(&self, from: usize, to: usize) -> Vec<(Term, Term)> {
        self.ensure(to);
        let st = self.lock();
        st.seq[from.min(st.seq.len())..to.min(st.seq.len())].to_vec()
    }

    /// Phase `phase`'s window (`residue`): its class at `STREAM_STRIDE`, `laws` of them from `skip`, read from the
    /// first `phase + STREAM_STRIDE * (skip + laws)` laws of the sequence.
    pub fn window(&self, phase: usize, skip: usize, laws: usize) -> Vec<(Term, Term)> {
        residue(&self.range(0, phase.saturating_add(STREAM_STRIDE.saturating_mul(skip.saturating_add(laws)))), phase, skip, laws)
    }

    /// The whole sequence: runs every stream's filter to its end.
    #[cfg(test)]
    pub fn all(&self) -> Vec<(Term, Term)> {
        self.range(0, usize::MAX)
    }

    /// The laws of the sequence merged so far: what its readers have caused to be filtered, rounded up to whole rounds.
    pub fn read(&self) -> usize {
        self.lock().seq.len()
    }

    /// The length of the whole sequence (runs the filter to its end, as `all`).
    pub fn total(&self) -> usize {
        self.ensure(usize::MAX);
        self.read()
    }
}

/// The laws of `streams`, each filtered by `stream_laws`, at depth at most `levels` (`at_depth`) interleaved round-robin,
/// a law kept at its first appearance: the sequence `LazySeq` reads a prefix of, built eagerly.
#[cfg(test)]
pub(crate) fn merge_streams(streams: &[Vec<((Term, Term), usize)>], levels: usize) -> Vec<(Term, Term)> {
    let streams: Vec<Vec<(Term, Term)>> = streams.iter().map(|s| at_depth(s, levels)).collect();
    let (mut seen, mut seq) = (HashSet::new(), vec![]);
    for i in 0..streams.iter().map(Vec::len).max().unwrap_or(0) {
        for s in &streams {
            if let Some(l) = s.get(i) {
                if seen.insert(*l) {
                    seq.push(*l);
                }
            }
        }
    }
    seq
}

/// The streams of `sets` filtered whole, on `threads` threads (`stream_laws`): what the lazy build must read a prefix of.
#[cfg(test)]
pub(crate) fn build_streams(sets: &[Vec<usize>], salt: usize, budget: usize, levels: usize, threads: usize) -> Vec<Vec<((Term, Term), usize)>> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut streams: Vec<Vec<((Term, Term), usize)>> = vec![vec![]; sets.len()];
    std::thread::scope(|sc| {
        let worker = || {
            let mut built = vec![];
            loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(ops) = sets.get(i) else { break built };
                built.push((i, stream_laws(ops, salt, budget, levels)));
            }
        };
        let handles: Vec<_> = (0..threads.min(sets.len())).map(|_| std::thread::Builder::new().stack_size(tatic_kernel::CHECK_STACK).spawn_scoped(sc, worker).unwrap()).collect();
        for h in handles {
            for (i, s) in h.join().unwrap() {
                streams[i] = s;
            }
        }
    });
    streams
}

/// A lazy sequence read in chunks is the eager one's prefix at each depth (at a smaller budget than the loops'), reads
/// less than the whole until asked for it, and is the whole eager sequence when asked for all, on any thread count. The
/// four-thread pass goes first, so the shared memos it reads (`VERDICTS`, `TREE_ENCS`, the class lookups) start as cold
/// as the process allows, and an order-dependent fill would show against the one-thread pass.
#[test]
fn a_lazy_sequence_reads_the_eager_prefix() {
    let sets = stream_sets();
    let eager = build_streams(&sets, 1, 2000, 3, 4);
    for threads in [4, 1] {
        let lazy = build_lazy_streams(&sets, 1, 2000, 3, threads);
        for levels in [2, 3] {
            let want = merge_streams(&eager, levels);
            let seq = LazySeq::new(lazy.clone(), levels, threads);
            let mut at = 0;
            for step in [1, 7, 56, 100, 400] {
                assert!(seq.range(at, at + step) == want[at..at + step], "{threads} threads, depth {levels}: laws {at}..{}", at + step);
                at += step;
            }
            assert!(seq.read() < want.len(), "{threads} threads, depth {levels}: the prefix read all {} laws", want.len());
            assert!(seq.window(2, 3, 20) == residue(&want, 2, 3, 20));
            assert!(seq.all() == want && seq.total() == want.len(), "{threads} threads, depth {levels}: the whole sequence differs");
            assert!(seq.range(want.len() - 2, want.len() + 5) == want[want.len() - 2..]);
        }
    }
}

/// The set list is part of the sequence memo's key: two one-stream lists at one salt and growth count give two sequences.
#[test]
fn the_set_list_joins_the_sequence_memo() {
    let a = stream_sequences_over(&[vec![LT, ADD]], 1, &[STREAM_LEVELS]);
    let b = stream_sequences_over(&[vec![LT, AND]], 1, &[STREAM_LEVELS]);
    let (a, b) = (a[0].all(), b[0].all());
    assert!(!a.is_empty() && a != b);
}

/// A stream grown deeper and restricted to depth 2 is the stream grown twice, law for law in order (`stream_laws`' note),
/// at three salts for a pair and a triple; and the merged sequence of the deeper streams at depth 2 is the 2-growth
/// sequence, so `stream_sequences` may derive one from the other.
#[test]
fn a_deeper_stream_restricted_is_the_shallow_one() {
    for salt in [0, 1, crate::classes::HELD_SALT] {
        for ops in [&[ADD, SHR1][..], &[ADD, SUB, SHL1]] {
            let shallow: Vec<(Term, Term)> = stream_laws(ops, salt, 2000, 2).into_iter().map(|(law, _)| law).collect();
            let deep = stream_laws(ops, salt, 2000, 3);
            assert!(deep.len() > shallow.len(), "salt {salt}: the third growth added no law");
            assert!(at_depth(&deep, 2) == shallow, "salt {salt}, {} ops: restricted differs", ops.len());
        }
    }
    assert!(merge_streams(&build_streams(&stream_sets(), 1, 2000, 3, 4), 2) == merge_streams(&build_streams(&stream_sets(), 1, 2000, 2, 4), 2));
}

/// FNV-1a 64 of the laws' text, one `lhs = rhs` line each: what the pinned sequences are pinned by.
#[cfg(test)]
fn laws_digest(laws: &[(Term, Term)]) -> u64 {
    use std::fmt::Write;
    Fnv::of(|h| {
        laws.iter().try_for_each(|(a, b)| {
            a.show_into(h)?;
            h.write_str(" = ")?;
            b.show_into(h)?;
            h.write_str("
")
        })
    })
}

/// The sequences at the loops' and the extras' growth counts (`STREAM_LEVELS`, and the deepest held band's) at `salt`,
/// from one build as a sweep's parent asks for them (`stream_sequences`), and checked against the pinned length and
/// digest of their laws' text.
#[cfg(test)]
fn assert_sequences_pinned(salt: usize, pinned: [(usize, usize, u64); 2]) {
    let seqs = stream_sequences(salt, &pinned.map(|(levels, ..)| levels));
    let got: Vec<(usize, usize, u64)> = pinned
        .iter()
        .zip(&seqs)
        .map(|(&(levels, ..), seq)| {
            let seq = seq.all();
            let fnv = laws_digest(&seq);
            println!("PINNED salt {salt}, {levels} growths: {} laws, digest {fnv:#018x}", seq.len());
            (levels, seq.len(), fnv)
        })
        .collect();
    assert_eq!(got, pinned, "a sequence changed");
}

/// The two sequences a sweep builds at salt 1 (the loops' at `STREAM_LEVELS` growths, the extras' at the deepest held
/// band's), pinned by length and an FNV-1a digest of their laws' text: a cheaper way to group, order or filter the
/// streams' terms must leave them byte-identical (docs/tier-cycle/, "Grouping the streams' terms, and the 2-growth build
/// inside the 4-growth one"). Its own run is the workload for counting a build's instructions.
#[test]
#[ignore]
pub fn stream_sequences_are_pinned() {
    let deep = crate::classes::held_levels(crate::classes::HELD_BANDS.into_iter().max().unwrap());
    // staged table (2026-12-08, run `2026-12-08-stg-streams`)
    assert_sequences_pinned(1, [(STREAM_LEVELS, 59190, 0x3eb6_cf61_bd9d_4453), (deep, 227825, 0x9795_4ce3_e09c_9022)]);
}

/// The same two sequences at salt 0, the order a bare `loop_stream` or `rule_miner` run (`RULEMINER_SHUFFLE` unset) gets.
#[test]
#[ignore]
pub fn stream_sequences_are_pinned_at_salt_0() {
    let deep = crate::classes::held_levels(crate::classes::HELD_BANDS.into_iter().max().unwrap());
    // staged table (2026-12-08, run `2026-12-08-stg-streams`)
    assert_sequences_pinned(0, [(STREAM_LEVELS, 59012, 0x5214_3fa2_6c3f_bc89), (deep, 227539, 0xe498_e80a_d13c_7518)]);
}

/// Small streams (a pair, 2000 terms a level over 2 levels; a triple, 4000 over 3) at salts 0, 1 and the held salt, pinned
/// by length and digest: the guard every suite run carries beside the ignored `stream_sequences_are_pinned` and
/// `stream_sequences_are_pinned_at_salt_0`, which pin the loops' scale.
#[test]
pub fn small_streams_are_pinned() {
    const HELD: usize = crate::classes::HELD_SALT;
    const PAIR: (&[usize], usize, usize) = (&[ADD, SHR1], 2000, 2);
    const TRIPLE: (&[usize], usize, usize) = (&[ADD, SUB, SHL1], 4000, 3);
    // staged table (2026-12-08, run `2026-12-08-stg-suite1`)
    let pinned: [(usize, (&[usize], usize, usize), usize, u64); 6] = [
        (0, PAIR, 184, 0x5375_7336_451d_54a7),
        (1, PAIR, 171, 0xdf32_3ebf_8fbd_389e),
        (HELD, PAIR, 211, 0x0d90_ebba_7ea3_cae4),
        (0, TRIPLE, 438, 0x144d_89de_f12b_3b66),
        (1, TRIPLE, 407, 0x3bde_fc4a_7f7c_a58a),
        (HELD, TRIPLE, 403, 0xa6af_39bb_9480_3062),
    ];
    let got: Vec<(usize, (&[usize], usize, usize), usize, u64)> = pinned
        .iter()
        .map(|&(salt, (ops, budget, levels), ..)| {
            let laws = at_depth(&stream_laws(ops, salt, budget, levels), levels);
            (salt, (ops, budget, levels), laws.len(), laws_digest(&laws))
        })
        .collect();
    assert_eq!(got, pinned, "a small stream changed");
}

/// Phase `phase`'s window of a sequence: its residue class at `STREAM_STRIDE`, `laws` of them from `skip`.
pub fn residue(seq: &[(Term, Term)], phase: usize, skip: usize, laws: usize) -> Vec<(Term, Term)> {
    seq.iter().skip(phase).step_by(STREAM_STRIDE).skip(skip).take(laws).cloned().collect()
}

/// Builds `stream_sequence(STREAMS_SALT)` (default 1) and prints what a sweep pays for its loops' laws (spec §9, Risks)
/// when it builds no deeper one (`driver::extras::scope_extras` asks for both at once): the candidate build, the phase 1
/// window of 300 laws, and, beside them, the full eager-equivalent size, which forces every stream's filter to the end
/// (the cost the lazy sequence spares a sweep).
#[test]
#[ignore]
pub fn stream_sequence_cost() {
    let salt = Setup::process().or("STREAMS_SALT", 1usize);
    let t = std::time::Instant::now();
    let seq = stream_sequence(salt, STREAM_LEVELS);
    let built = t.elapsed().as_secs_f64();
    let t = std::time::Instant::now();
    let window = seq.window(1, 0, 300).len();
    let windowed = t.elapsed().as_secs_f64();
    let t = std::time::Instant::now();
    let total = seq.total();
    println!("SEQUENCE salt {salt}: built in {built:.1}s; phase 1 window of {window} laws in {windowed:.1}s; the whole {total} laws in {:.1}s more", t.elapsed().as_secs_f64());
}
