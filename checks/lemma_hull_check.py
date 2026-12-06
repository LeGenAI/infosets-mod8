"""Brute-force check of the lemma on a coordinate in the support of the hull (paper, Section 3).
For random binary codes with hull H of dimension h >= 1 and every j in B(C) (union of supports of H):
  C/j has dimension k-1, hull {x\\j : x in H, x_j = 0}, characteristic vectors {r\\j : r in R, r_j = 0};
  C\\j has dimension k,   hull {x\\j : x in H, x_j = 0}, characteristic vectors {r\\j : r in R, r_j = 1};
  W_{C/j}(1,i) = W_{C0}, W_C = (1 + i^wt(w)) W_{C0}, W_{C\\j} = (1 + i^(wt(w)-1)) W_{C0}.
Run: python3 -I lemma_hull_check.py
"""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from examples import wt, dot, rank, span

def drop(x, j):
    return (x & ((1 << j) - 1)) | ((x >> (j + 1)) << j)

def basis(vs):
    b = []
    for v in vs:
        if rank(b + [v]) > len(b):
            b.append(v)
    return b

def data(rows):
    words = span(rows)
    H = [c for c in words if all(dot(c, g) == 0 for g in rows)]
    R = [c for c in words if all(dot(c, g) == wt(g) % 2 for g in rows)]
    W = sum(1j ** (wt(c) % 4) for c in words)
    return words, set(H), set(R), W

rng = random.Random(11)
cases = fails = 0
for _ in range(3000):
    n = rng.randint(3, 11); k = rng.randint(1, min(7, n))
    rows = [rng.randrange(1, 1 << n) for _ in range(k)]
    if rank(rows) < k:
        continue
    words, H, R, W = data(rows)
    if len(H) == 1:
        continue
    supB = 0
    for x in H:
        supB |= x
    for j in range(n):
        if not (supB >> j) & 1:
            continue
        w = next(x for x in H if (x >> j) & 1)
        C0 = [c for c in words if not (c >> j) & 1]
        W0 = sum(1j ** (wt(c) % 4) for c in C0)
        S = basis([drop(c, j) for c in C0])
        P = basis([drop(c, j) for c in words])
        _, HS, RS, WS = data(S)
        _, HP, RP, WP = data(P)
        H0 = {drop(x, j) for x in H if not (x >> j) & 1}
        ok = (len(S) == k - 1 and len(P) == k and HS == H0 and HP == H0
              and RS == {drop(r, j) for r in R if not (r >> j) & 1}
              and RP == {drop(r, j) for r in R if (r >> j) & 1}
              and abs(WS - W0) < 1e-9 and abs(W - (1 + 1j ** (wt(w) % 4)) * W0) < 1e-9
              and abs(WP - (1 + 1j ** ((wt(w) - 1) % 4)) * W0) < 1e-9)
        cases += 1
        fails += not ok
print(f"lemma (coordinate in the support of the hull): {cases} instances, {fails} failures")
