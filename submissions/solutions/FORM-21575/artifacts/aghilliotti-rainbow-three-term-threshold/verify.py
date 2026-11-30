"""Exact certificate for the all-order rainbow 3-AP threshold."""
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).parent
RED = {
    15: frozenset((1, 2, 4, 7, 8, 11, 13, 14)),
    17: frozenset((1, 2, 4, 8, 9, 13, 15, 16)),
}
OUTLIERS = {8: '01121220', 16: '0100202220020221'}
CUTOFF = 159


def color(d, residue):
    i = residue % d
    return 'G' if i == 0 else 'R' if i in RED[d] else 'B'


def periodic_cap(n):
    q, r = divmod(n, 17)
    return min(max(q * (1 if c == 'G' else 8)
                   + sum(color(17, shift+j) == c for j in range(r))
                   for c in 'RGB') for shift in range(17))


def predicted_value(n):
    return periodic_cap(n) - (n in OUTLIERS)


def red15(n):
    q, r = divmod(n, 15)
    return 8*q + min(sum(color(15, shift+j) == 'R' for j in range(r))
                     for shift in range(15))


def low_cap(largest):
    return max(largest.count(c) for c in set(largest))


def rainbow_free(s):
    return all(len({s[a], s[a+d], s[a+2*d]}) <= 2
               for a in range(len(s)) for d in range(1, (len(s)-a-1)//2+1))


def restrictions(n):
    cap = periodic_cap(n) - 1
    threshold = (n+4)//6
    return (n-5*threshold, cap-2*threshold, n-2*cap-3, n//2-cap, red15(n)-cap)


def margins(n):
    cap = periodic_cap(n) - 1
    return (23*n-80-48*cap, 21*(n-2*cap)-54-n)


def check_patterns():
    assert rainbow_free(''.join(color(17, i) for i in range(51)))
    for d in range(4, 21):
        # A nonzero residue belongs to one equality component of doubling.
        components = [{i} for i in range(1, d)]
        for i in range(1, d):
            j = 2*i % d
            if j:
                u = next(c for c in components if i in c)
                v = next(c for c in components if j in c)
                if u is not v:
                    u.update(v)
                    components.remove(v)
        prescribed_red = {1, 2, d-2, d-1}
        options = [('R',) if c & prescribed_red else ('R','B') for c in components]
        patterns = set()
        for labels in product(*options):
            s = ''.join(label for i in range(1,d)
                        for label,c in zip(labels,components) if i in c)
            if 'BB' in s:
                patterns.add(s)
        correct = {''.join(color(d,i) for i in range(1,d))} if d in RED else set()
        assert patterns == correct, (d, patterns, correct)
    for d in RED:
        for r in range(1, d):
            assert color(d,r) == color(d,-r) == color(d,2*r)
            has_blue_nearby = any(color(d,r-u) == 'B' for u in (1,2))
            has_both_predecessors = any({color(d,r-u),color(d,r-2*u)} == {'R','B'}
                                        for u in range(1,d//2+1))
            assert has_blue_nearby or has_both_predecessors, (d,r)


def check_reductions_and_tail():
    for n in range(23, CUTOFF + 510):
        a,b,c,d,e = restrictions(n)
        assert a>0 and b>=0 and c>=0 and d>0 and e>0, n
    for n in range(CUTOFF, CUTOFF + 510):
        assert all(m>0 for m in margins(n)), n
        assert periodic_cap(n+510) == periodic_cap(n) + 240
        assert red15(n+510) == red15(n) + 272
    # The floor-expression offsets used to invert Q at the end of the proof.
    assert [periodic_cap(17+i)-8 for i in range(18)] == [
        0,0,1,2,2,3,3,3,4,4,5,5,6,6,7,7,8,8
    ]


def run():
    check_patterns()
    check_reductions_and_tail()
    for n,s in OUTLIERS.items():
        assert len(s)==n and low_cap(s)==predicted_value(n) and rainbow_free(s)
    targets = []
    previous = 0
    for n in range(1,CUTOFF):
        val = predicted_value(n)
        assert previous <= val
        if n>=23 and val>previous and not all(m>0 for m in margins(n)):
            targets.append(n)
        previous = val
    with TemporaryDirectory() as temp:
        paths = {name: Path(temp)/name for name in ('small','green_patterns')}
        for name,path in paths.items():
            subprocess.run(['g++','-std=c++20','-O3',str(ROOT/(name+'.cpp')),
                            '-o',str(path)],check=True)
        small_result = subprocess.run([str(paths['small']),'22'],text=True,
                                      capture_output=True,check=True).stdout.splitlines()
        assert len(small_result)==22
        for n,line in enumerate(small_result,1):
            a,fc,nodes,outcome=line.split()
            assert (int(a),int(fc),outcome)==(n,predicted_value(n),'UNSAT')
            assert int(nodes)>0
        outcomes = subprocess.run([str(paths['green_patterns']),*map(str,targets)],
                                  text=True,capture_output=True,check=True).stdout.splitlines()
        assert len(outcomes)==len(targets)
        totals = [0,0]
        for n,line in zip(targets,outcomes):
            a,cap,boundary,prefix,outcome=line.split()
            assert (int(a),int(cap),outcome)==(n,predicted_value(n)-1,'UNSAT')
            totals[0] += int(boundary)
            totals[1] += int(prefix)
    print('Confirmed all unrestricted partitions through 22')
    print('Confirmed',len(targets),'residual sizes with',totals[0],'boundary and',
          totals[1],'prefix patterns')
    print('Confirmed the unbounded tail by 510 arithmetic residue classes')
    print('Only periodic-construction exceptions: size 8 has cap 3; size 16 has cap 7')


if __name__ == '__main__':
    run()
