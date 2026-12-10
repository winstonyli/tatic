use super::*;

/// Whether a candidate left side `l` matches a subterm of the straggler's normalized terms.
pub(super) fn reaches(l: &Term, s: &Scored) -> bool {
    let mut subs = vec![];
    s.3[0].subterms(&mut subs);
    s.3[1].subterms(&mut subs);
    subs.iter().any(|t| matches(l, t))
}

/// The candidate rules for the stragglers (P3, P4), one per left side, and the other right sides of each left side (`rivals`).
pub(super) fn candidates(laws: &Laws, words: &[usize], no_dup_lhs: bool, base: &[(Term, Term)], extra: &[(Term, Term)]) -> (Vec<(Term, Term)>, hashbrown::HashMap<Term, Vec<(Term, Term)>>) {
    let (n, kv, stragglers) = (laws.n, laws.kv, &laws.stragglers);
    // the pool's rules go down in the rule order, ties broken by `tie_greater` (reassociation rules; section 70); the step
    // budget and the same-term check in `rule_step` still back up termination, and soundness is unaffected
    // goal-directed candidates: abstract each arithmetic or `lt`-holding subterm of a straggler's normalized terms into a pattern over
    // at most `POOL_VARS` variables (cutting subterms into variables), and look for a smaller term over the same variables
    // with the same values (`Pool`)
    let pool = Pool::new(n, words);
    // patterns seen (`None`), and cross-side rules seen (`Some(rhs)`)
    let mut seen_pat: hashbrown::HashSet<(Term, Option<Term>)> = Default::default();
    let mut pats: Vec<Term> = vec![];
    for st in stragglers {
        let mut subs = vec![];
        st.3[0].subterms(&mut subs);
        st.3[1].subterms(&mut subs);
        for sub in subs.iter().filter(|t| t.contains_op(LT) || t.uses_add() && t.size() >= 3) {
            for (pat, _) in abstractions(sub, POOL_VARS) {
                let Node::Op(..) = *pat.node() else { continue };
                if !seen_pat.insert((pat, None)) || pat.size() > 9 {
                    continue;
                }
                pats.push(pat);
            }
        }
    }
    let mut cands: Vec<(Term, Term)> = vec![];
    let functions = pool.equal(&pats, |pat, equal| {
        cands.extend(equal.iter().filter(|r| rule_order_or_tie(pat, r) && (0..POOL_VARS).all(|v| !r.has_var(v) || pat.has_var(v))).map(|r| (*pat, *r)));
    });
    println!("RULEMINER pool of {} terms, {} distinct functions", pool.terms.len(), functions);
    // cross-side candidates: a subterm of one normalized side and a subterm of the other with the same value, both
    // abstracted by the same cuts (up to four variables): the rule `abstract(s) -> abstract(s')`
    for st in stragglers {
        let (mut sl, mut sr) = (vec![], vec![]);
        st.3[0].subterms(&mut sl);
        st.3[1].subterms(&mut sr);
        for (xs, ys) in [(&sl, &sr), (&sr, &sl)] {
            for x in xs.iter().filter(|t| t.uses_add() && t.size() >= 3 && t.size() <= 13) {
                for y in ys.iter().filter(|t| t.size() <= 13 && *t != x) {
                    if !(1..=4).all(|w| x.plausibly_equals(y, w, kv)) {
                        continue;
                    }
                    for (pat, cuts) in abstractions(x, CROSS_VARS) {
                        let Node::Op(..) = *pat.node() else { continue };
                        if cuts.len() <= 2 || pat.size() > 13 {
                            continue; // up to two variables is the pool route's job; at three both routes look (the pool's right sides are up to 5 nodes, these any size)
                        }
                        // express y with the same cuts, through placeholders V(4+j)
                        let mut yy = *y;
                        for (j, c) in cuts.iter().enumerate() {
                            yy = replace_term(&yy, c, &Term::v(4 + j));
                        }
                        // renumbered only when bare: a cut-free variable below 4 has no index to take
                        if !bare(&yy) {
                            continue;
                        }
                        let rhs = renum_placeholders(&yy);
                        // `x = y` holds for the straggler's variables, but the cuts become free variables, so the rule itself is checked:
                        // one that only held through a relation between the cuts would be scored every round and then fail its proof
                        if yy.size() < pat.size() + 4 && seen_pat.insert((pat, Some(rhs))) && (1..=4).all(|w| pat.plausibly_equals(&rhs, w, cuts.len())) {
                            // not ordered: orienting cross-side rules by the rule order raised M in every family (docs/tier-cycle/,
                            // "A rewrite cycle"); a growing one can cycle with the built-in rules until the step budget runs out
                            cands.push((pat, rhs));
                        }
                    }
                }
            }
        }
    }
    // extra candidates join the miner's own before the one-per-left-side pass
    cands.extend_from_slice(extra);
    // `RULEMINER_NODUPLHS` (default on, 0 = off): drop candidates whose left side already has a rule in force (`RULEMINER_BASE`); the one-per-left-side pass
    // below only sees this mine's candidates, so a later mine could otherwise add a second, competing rewrite for the same pattern
    if no_dup_lhs {
        let before = cands.len();
        let in_force: hashbrown::HashSet<&Term> = base.iter().map(|(l, _)| l).collect();
        cands.retain(|(l, _)| !in_force.contains(l));
        println!("RULEMINER dropped {} candidates whose left side is already in force", before - cands.len());
    }
    // per left side, the smallest right side only, ties by `Term`'s order. Scoring every right side instead (each left side's rival
    // orientations) fixed add3's `sub` chains but raised M on cmp3d and sbo3 and made cmp3d's mine 4.5x slower (docs/tier-cycle/, "Why add3 did better with sbo3's library")
    // an identity (a pattern's pool group holds the pattern itself) never gains, and as the smallest right side it would displace
    // its left side's real candidates
    cands.retain(|(l, r)| l != r);
    cands.sort_by_key(|(l, r)| (l.size(), *l, r.size(), *r));
    cands.dedup();
    // rivals: the other right sides of each left side; a round's winner gives way to a rival that gains more on the same laws
    // (`Rounds::pick`; docs/tier-cycle/, "Preferences and rival orientations in the miner")
    let mut rivals: hashbrown::HashMap<Term, Vec<(Term, Term)>> = Default::default();
    for (l, r) in &cands {
        rivals.entry(*l).or_default().push((*l, *r));
    }
    rivals.values_mut().for_each(|v| {
        v.remove(0);
    });
    cands.dedup_by(|a, b| a.0 == b.0);
    println!("RULEMINER {} oriented candidates (one per left side)", cands.len());
    (cands, rivals)
}

/// The first `cap` candidates of each group naming the same of the `words` on top (a bit set over `words`), in the
/// candidates' order: with no words, one cap over all; with `lt` on top, the `lt` candidates take no lt-free one's place
/// (docs/tier-cycle/, "`lt` served on top of main's laws: the control still rises (j1, 2026-11-27)", its n1 bullet). The
/// lt-free group takes `cap`, each group naming a word on top `top_cap`.
pub(super) fn capped(cands: Vec<(Term, Term)>, words: &[usize], cap: usize, top_cap: usize) -> Vec<(Term, Term)> {
    let group = |(l, r): &(Term, Term)| words.iter().enumerate().filter(|&(_, &w)| l.contains_op(w) || r.contains_op(w)).fold(0usize, |m, (i, _)| m | 1 << i);
    let mut taken: hashbrown::HashMap<usize, usize> = Default::default();
    cands.into_iter().filter(|c| {
        let g = group(c);
        let n = taken.entry(g).or_default();
        *n += 1;
        *n <= if g == 0 { cap } else { top_cap }
    }).collect()
}

/// The pool route's variables: over three the miner finds small rules that carry to unseen laws (held-out M -6.9% against
/// two, docs/tier-cycle/, "A pool route over three variables finds them").
const POOL_VARS: usize = 3;

/// The pool route's terms: every term of up to 5 nodes over `POOL_VARS` variables and the constants, the words on top
/// (`lt`, a 0/1 word, with `LT_ON_TOP`) among the operators, and those words' roots over two terms of up to 3 nodes past
/// that. With no word on top it holds no `lt` term, so a plain mine proposes no rule naming one (x1, 2026-11-27).
pub(super) struct Pool {
    n: usize,
    terms: Vec<Term>,
}

impl Pool {
    pub(super) fn new(n: usize, words: &[usize]) -> Pool {
        let size = 5;
        let mut by_size: Vec<Vec<Term>> = vec![vec![]; size + 1];
        by_size[1] = (0..POOL_VARS).map(Term::v).chain([Term::ZERO, Term::ONES]).collect();
        for sz in 2..=size {
            let mut level = vec![];
            for x in &by_size[sz - 1] {
                level.push(Term::op(SHL1, *x, Term::ZERO));
                level.push(Term::op(SHR1, *x, Term::ZERO));
            }
            for i in 1..sz - 1 {
                for l in &by_size[i] {
                    for r in &by_size[sz - 1 - i] {
                        for o in (0usize..5).chain(words.iter().copied()) {
                            level.push(Term::op(o, *l, *r));
                        }
                    }
                }
            }
            by_size[sz] = level;
        }
        // the words' roots over operands of up to 3 nodes whose sizes sum to 5 or more (the smaller ones are in `by_size`)
        let big = (1..=3).flat_map(|i| (1..=3).filter(move |j| i + j >= 5).map(move |j| (i, j)));
        let lts: Vec<Term> = words.iter().flat_map(|&w| big.clone().flat_map(|(i, j)| by_size[i].iter().flat_map(|a| by_size[j].iter().map(|b| Term::op(w, *a, *b))).collect::<Vec<_>>()).collect::<Vec<_>>()).collect();
        Pool { n, terms: by_size.iter().flatten().chain(&lts).copied().collect() }
    }

    /// `each(pat, equal)` for each of `pats` (over at most `POOL_VARS` variables) in turn, `equal` the pool's terms with
    /// its values on every width-n input, in the pool's order (`value_classes` over the pool and the patterns together).
    /// Returns the count of the pool's distinct functions.
    pub(super) fn equal(&self, pats: &[Term], mut each: impl FnMut(&Term, &[Term])) -> usize {
        let all: Vec<Term> = self.terms.iter().chain(pats).copied().collect();
        let classes = value_classes(&all, self.n, POOL_VARS);
        let mut index: hashbrown::HashMap<u32, Vec<Term>> = Default::default();
        for (t, c) in self.terms.iter().zip(&classes) {
            index.entry(*c).or_default().push(*t);
        }
        for (pat, c) in pats.iter().zip(&classes[self.terms.len()..]) {
            each(pat, index.get(c).map_or(&[], |g| g.as_slice()));
        }
        index.len()
    }

    /// `equal` for one pattern.
    #[cfg(test)]
    pub(super) fn equal_to(&self, pat: &Term) -> Vec<Term> {
        let mut out = vec![];
        self.equal(&[*pat], |_, equal| out = equal.to_vec());
        out
    }
}

/// The patterns obtained from `t` by cutting subterms into variables: (pattern, cut subterms in variable order).
fn abstractions(t: &Term, cap: usize) -> Vec<(Term, Vec<Term>)> {
    let mut out = vec![];
    if !matches!(*t.node(), Node::Zero | Node::Ones) {
        out.push((Term::v(0), vec![*t]));
    } else {
        out.push((*t, vec![]));
    }
    if let Node::Op(o, a, b) = *t.node() {
        for (pa, ca) in abstractions(&a, cap) {
            for (pb, cb) in abstractions(&b, cap) {
                // renumber the right pattern's variables after the left's, merging equal cut subterms
                let mut cuts = ca.clone();
                let mut map = vec![];
                for c in &cb {
                    let at = cuts.iter().position(|x| x == c).unwrap_or_else(|| {
                        cuts.push(*c);
                        cuts.len() - 1
                    });
                    map.push(at);
                }
                if cuts.len() > cap {
                    continue;
                }
                out.push((Term::op(o, pa, renum_vars(&pb, &map)), cuts));
            }
        }
    }
    out.retain(|(_, c)| c.len() <= cap);
    out
}

/// `p` with each variable `i` renamed to `map[i]`.
fn renum_vars(p: &Term, map: &[usize]) -> Term {
    match *p.node() {
        Node::V(i) => Term::v(map[i]),
        _ => p.map_children(|c| renum_vars(&c, map)),
    }
}

/// Whether every variable of `t` is a placeholder (`V(4+j)`).
fn bare(t: &Term) -> bool {
    match *t.node() {
        Node::V(i) => i >= 4,
        Node::Op(_, a, b) => bare(&a) && bare(&b),
        _ => true,
    }
}

/// `t` with each placeholder `V(4+j)` renamed to `V(j)`.
fn renum_placeholders(t: &Term) -> Term {
    match *t.node() {
        Node::V(i) => Term::v(i - 4),
        _ => t.map_children(|c| renum_placeholders(&c)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One index over `lt` and words (lt-word stage 1): a word meets an `lt`, an `lt` meets a constant, an `lt` below a root
    /// is found, and no class lists a term twice (the `lt` roots past 5 nodes join the operator loop's without overlap).
    #[test]
    fn the_pool_over_lt_meets_words_without_duplicates() {
        let pool = Pool::new(4, &[LT]);
        let p = parse_term;
        assert!(pool.equal_to(&p("and(lt(x, y), sub(0, -1))")).contains(&p("lt(x, y)")), "a word meets an lt");
        assert!(pool.equal_to(&p("lt(x, x)")).contains(&Term::ZERO), "an lt meets a constant");
        assert!(pool.equal_to(&p("xor(lt(x, y), y)")).contains(&p("xor(y, lt(x, y))")), "an lt below a root");
        let set: hashbrown::HashSet<&Term> = pool.terms.iter().collect();
        assert_eq!(set.len(), pool.terms.len(), "the pool lists a term twice");
    }

    /// With no word on top the pool holds no `lt` term (x1): a plain mine proposes no rule naming `lt`.
    #[test]
    fn the_pool_offers_lt_only_on_top() {
        let p = parse_term;
        assert!(!Pool::new(4, &[]).equal_to(&p("sub(0, -1)")).contains(&p("lt(0, -1)")), "lt off: no lt term");
        assert!(Pool::new(4, &[LT]).equal_to(&p("sub(0, -1)")).contains(&p("lt(0, -1)")), "lt on top: lt terms");
        assert!(Pool::new(4, &[]).terms.iter().all(|t| !t.contains_op(LT)));
    }
}
