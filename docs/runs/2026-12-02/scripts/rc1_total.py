# rc1_total.py: tallies the RC1 install census (plan 2026-12-02-cleanup, item RC1). Run in the census folder, the
# `census` directory of run 2026-12-02-rc1-census-tests: per corpus, calls and distinct terms by gate verdict and by the
# first model prover that accepts a NotCovered term. TSV fields: hash, verdict, reason, prover, arity, thread, source.
import collections, re, sys
files = ['tests.tsv', 'benches-main.tsv', 'repl.tsv', 'ignored.tsv']
FUZZ = ('compiled_and_interpreted_agree_on_random_terms', 'a_branch_that_goes_wrong_off_the_samples_is_never_installed',
        'over_application_block_terms_compile_and_mostly_get_kernel_checked_proofs', 'specialisation_is_checked_and_preserves_meaning_on_random_terms')
def cls(p):
    if p[1] != 'NotCovered':
        return p[1]
    return 'NotCovered/' + ('none(interpreted)' if p[3] == 'none' else p[3])
corp = {}
for f in files:
    rows = []
    for line in open(f, encoding='utf-8', errors='replace'):
        p = line.rstrip('\n').split('\t')
        if len(p) >= 7:
            rows.append(p)
    corp[f] = rows
corp['tests.tsv:fuzz'] = [p for p in corp['tests.tsv'] if p[5] in FUZZ]
corp['tests.tsv:unit'] = [p for p in corp['tests.tsv'] if p[5] not in FUZZ]
corp['TOTAL(tests+benches+repl+ignored)'] = corp['tests.tsv'] + corp['benches-main.tsv'] + corp['repl.tsv'] + corp['ignored.tsv']
for name, rows in corp.items():
    keyed = {}
    for p in rows:
        keyed.setdefault((p[0], cls(p)), p)
    hashes = {k[0] for k in keyed}
    cc = collections.Counter(cls(p) for p in rows)
    dc = collections.Counter(k[1] for k in keyed)
    print(f"{name}: calls={len(rows)} distinct_hashes={len(hashes)} distinct(hash,outcome)={len(keyed)}")
    print("   calls", dict(cc))
    print("   distinct", dict(dc))
    po = [k for k in keyed if k[1] in ('NotCovered/prove_closure_expr', 'NotCovered/prove_tail_recursive_universal', 'NotCovered/prove_closure_expr_instance')]
    ar = collections.Counter(keyed[k][4] for k in po)
    print("   prover-only installs by arity", dict(ar))
