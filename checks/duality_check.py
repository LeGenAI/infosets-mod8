"""Duality for every h: C and C^perp have the same h, s, eps; t(C^perp) = n - s - t;
beta(C^perp) = n - beta, gamma(C^perp) = -gamma - h when eps = 1."""
import sys, random
sys.path.insert(0, '.')
from lib2 import *
rng = random.Random(11)
def perp_basis(G, n):
    B = []
    for v in range(1 << n):
        if all(dot(v, g) == 0 for g in G) and rank(B + [v]) > len(B): B.append(v)
    return B
bad = cnt = 0
for trial in range(800):
    n = rng.randint(3, 10); k = rng.randint(1, n - 1)
    G = []
    for _ in range(60):
        v = rng.getrandbits(n)
        if rank(G + [v]) > len(G): G.append(v)
        if len(G) == k: break
    if len(G) < k: continue
    D = perp_basis(G, n); I = invariants(G, n); J = invariants(D, n)
    ok = J['h'] == I['h'] and J['s'] == I['s'] and J['t'] == n - I['s'] - I['t'] and J['eps'] == I['eps']
    if I['eps']:
        ok = ok and J['beta'] == (n - I['beta']) % 8 and J['gamma'] == (-I['gamma'] - I['h']) % 4
    cnt += 1; bad += not ok
print("duality checks", cnt, "failures", bad)
