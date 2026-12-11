# r1_cap.py DIR_A DIR_B: of the rows Accepted over 2^21 gate work in replay A, how many B brings to or under the cap,
# leaves over it, or no longer compiles; and total work with B's rows falling back to A's where B did not compile.
import io, sys
def rows(d):
    return [l.rstrip('\n').split('\t') for l in io.open(d + '/replay.tsv', encoding='utf-8') if l.strip()]
a, b = rows(sys.argv[1]), rows(sys.argv[2])
cap = 1 << 21
over = [(x, y) for x, y in zip(a, b) if x[1] == 'Accepted' and int(x[3]) > cap]
print('over the cap in A', len(over),
      'under in B', sum(1 for x, y in over if y[1] == 'Accepted' and int(y[3]) <= cap),
      'still over', sum(1 for x, y in over if y[1] == 'Accepted' and int(y[3]) > cap),
      'not compiled in B', sum(1 for x, y in over if y[1] != 'Accepted'))
wa = sum(int(x[3]) for x in a if x[1] == 'Accepted')
wb = sum(int(y[3]) if y[1] == 'Accepted' else int(x[3]) for x, y in zip(a, b) if x[1] == 'Accepted')
print('total work A', wa, 'B with fallback', wb, 'ratio %.4f' % (wb / wa))
