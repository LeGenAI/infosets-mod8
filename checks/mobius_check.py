"""Check N(C) = sum over subcodes D of C of (-1)^dim(D) 2^binom(dim D, 2) binom(n - |supp D|, k)."""
import itertools, random
from math import comb
rng = random.Random(3)
def wt(x): return bin(x).count("1")
def rank(vs):
    b = []
    for v in vs:
        for x in b: v = min(v, v ^ x)
        if v: b.append(v)
    return len(b)
def span(rows):
    out = [0]
    for r in rows: out += [x ^ r for x in out]
    return out
def subspaces(words):
    seen = set()
    nz = [w for w in words if w]
    for d in range(0, 7):
        for basis in itertools.combinations(nz, d):
            if rank(list(basis)) < d: continue
            S = frozenset(span(list(basis)))
            if S not in seen:
                seen.add(S); yield d, S
bad = tot = 0
for _ in range(120):
    n = rng.randint(3, 9); k = rng.randint(1, min(4, n - 1))
    rows = [rng.randrange(1, 1 << n) for _ in range(k)]
    if rank(rows) < k: continue
    N = sum(1 for S in itertools.combinations(range(n), k)
            if rank([sum(((rows[i] >> j) & 1) << i for i in range(k)) for j in S]) == k)
    tot_m = 0
    for d, D in subspaces(span(rows)):
        supp = 0
        for c in D: supp |= c
        tot_m += (-1) ** d * 2 ** (d * (d - 1) // 2) * comb(n - wt(supp), k)
    tot += 1
    bad += (tot_m != N)
print(f"Moebius formula: {tot - bad}/{tot} exact")
