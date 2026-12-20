"""r3 step 3: the distinct well-typed-at-own-count terms of a j-sweep out.log (j_sweep.sh) that decline at the entry's own
name (first own decline 'var-self-entry'), same classification as h_tab.py. Writes hash, source per line (TSV, sorted by
source length then text). Usage: python -P r3_extract.py <out.log> <out.tsv> < /dev/null"""
import sys, io

TAB = chr(9)


def main(path, outp):
    terms, cur, src = {}, None, None
    with io.open(path, 'r', encoding='utf-8', errors='replace') as f:
        for raw in f:
            f_ = raw.rstrip(chr(10)).rstrip(chr(13)).split(TAB)
            if f_[0] == 'h2term':
                src = f_[1]
            elif f_[0] == 'vpipe' and f_[1] == 'begin':
                cur = {'h': f_[2], 'wt': f_[3] == 'wt=true', 'own': [], 'src': src}
            elif f_[0] == 'vpipe' and f_[1] == 'end' and cur is not None:
                cur['out'] = 'declined' if f_[3] == 'declined' else f_[4]
                terms.setdefault(cur['h'], cur)
                cur = None
            elif cur is not None and f_[0] == 'vdecl' and f_[3] == cur['h']:
                cur['own'].append(f_[4])
            elif cur is not None and f_[0] == 'vfail' and f_[4] == cur['h']:
                cur['own'].append('sites-fail')
    keep = [t for t in terms.values() if t['out'] == 'declined' and t['wt'] and t['own'] and t['own'][0] == 'var-self-entry']
    keep.sort(key=lambda t: (len(t['src']), t['src']))
    with io.open(outp, 'w', encoding='utf-8', newline=chr(10)) as o:
        for t in keep:
            o.write(t['h'] + TAB + t['src'] + chr(10))
    print(len(terms), 'distinct;', len(keep), 'kept;', len(set(t['src'] for t in keep)), 'distinct sources')


main(sys.argv[1], sys.argv[2])
