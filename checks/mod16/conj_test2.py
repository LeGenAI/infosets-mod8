"""Random codes with exact hull dimension h in [HMIN, HMAX] and e = n - 2h <= EMAX: count N not divisible by 16.
Usage: python3 -I conj_test2.py SEED COUNT HMIN HMAX EMAX [KMAX]"""
import sys, subprocess
from collections import Counter
sys.path.insert(0, '.')
import clib as L
L.rng.seed(int(sys.argv[1])); COUNT = int(sys.argv[2]); HMIN, HMAX, EMAX = map(int, sys.argv[3:6])
KMAX = int(sys.argv[6]) if len(sys.argv) > 6 else 14
rows = []
while len(rows) < COUNT:
    h = L.rng.randint(HMIN, HMAX); e = L.rng.randint(0, EMAX); n = 2 * h + e
    H = L.rand_so(n, h)
    if H is None: continue
    a = L.rng.randint(0, min(e, KMAX - h))
    G = L.rand_code_with_hull(H, n, a)
    if G is None: continue
    assert L.rank(G) == len(G)
    rows.append((h, e, n, G))
inp = ''.join(f"{n} {len(G)} " + ' '.join(format(g, 'x') for g in G) + '\n' for h, e, n, G in rows)
out = [int(x) for x in subprocess.run(['./ncount'], input=inp, capture_output=True, text=True).stdout.split()]
bad = Counter(); tot = Counter(); zero = 0
for (h, e, n, G), N in zip(rows, out):
    tot[(h, e)] += 1; zero += (N == 0)
    if N % 16: bad[(h, e)] += 1; print("COUNTEREXAMPLE", h, e, n, len(G), N, [format(g, 'x') for g in G], flush=True)
print("tested", len(rows), "N=0 cases", zero, "failures", dict(bad))
print("by (h,e):", dict(sorted(tot.items())))
