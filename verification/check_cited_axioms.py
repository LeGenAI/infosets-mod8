"""Numerical check, with the exact definitions of Defs.lean, of the two identities that entered the formalisation as
named axioms of Cited.lean: the spanning-tree identity (up to run 20261204-docfix) and Greene's theorem at (1,i)
(up to run 20261205-spanningtrees). Both are now proved in Lean (SpanningTrees.lean, numSpanningTrees_eq_N;
Greene.lean, greene) and Cited.lean is removed; the script is kept as a record.
Greene (formerly Cited.greene): W_C(1,i) = i^(n-k) (1-i)^k T(i,-i), T(x,y) = sum_A (x-1)^(k - rk A) (y-1)^(|A| - rk A),
  rk A = dim C - dim {c in C : c vanishes on A}.
spanning trees (formerly Cited.spanningTrees): for a connected graph, #spanning trees (|T| = |V|-1 and T connects all vertices)
  = N(cut space), the cut space spanned by the incidence rows over F_2 (a loop counts twice)."""
import itertools, random
rng = random.Random(1)
def rank(vs):
    B = []
    for v in vs:
        for b in B: v = min(v, v ^ b)
        if v: B.append(v)
    return len(B)
def span(G):
    S = {0}
    for g in G: S |= {s ^ g for s in S}
    return S
def gmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def gpow(a, e):
    r = (1, 0)
    for _ in range(e): r = gmul(r, a)
    return r
def gadd(a, b): return (a[0]+b[0], a[1]+b[1])
I = (0, 1)
def check_greene(n, G):
    C = span(G); k = rank(G)
    W = (0, 0)
    for c in C: W = gadd(W, gpow(I, bin(c).count('1')))
    T = (0, 0)
    for mask in range(1 << n):
        A = [j for j in range(n) if mask >> j & 1]
        van = [c for c in C if all(not (c >> j) & 1 for j in A)]
        rkA = k - (len(van).bit_length() - 1)
        term = gmul(gpow((-1, 1), k - rkA), gpow((-1, -1), len(A) - rkA))  # (i-1), (-i-1)
        T = gadd(T, term)
    rhs = gmul(gmul(gpow(I, n - k), gpow((1, -1), k)), T)
    return W == rhs
bad = 0
for t in range(300):
    n = rng.randint(1, 8); k = rng.randint(0, n)
    G = [rng.getrandbits(n) for _ in range(k)]
    bad += not check_greene(n, G)
print("greene: 300 random codes, failures", bad)
def connects(v, ends, T):
    parent = list(range(v))
    def f(x):
        while parent[x] != x: x = parent[x]
        return x
    for e in T:
        a, b = ends[e]; parent[f(a)] = f(b)
    return len({f(x) for x in range(v)}) == 1
def N(n, G):
    C = span(G); k = rank(G); cnt = 0
    for S in itertools.combinations(range(n), k):
        if all(c == 0 or any((c >> j) & 1 for j in S) for c in C): cnt += 1
    return cnt
bad = 0; tested = 0
for t in range(400):
    v = rng.randint(1, 5); m = rng.randint(0, 8)
    ends = [(rng.randrange(v), rng.randrange(v)) for _ in range(m)]
    if not connects(v, ends, range(m)): continue
    rows = []
    for a in range(v):
        r = 0
        for e in range(m):
            val = (ends[e][0] == a) + (ends[e][1] == a)
            if val % 2: r |= 1 << e
        rows.append(r)
    tau = sum(1 for T in itertools.combinations(range(m), v - 1) if connects(v, ends, T)) if v - 1 <= m else 0
    tested += 1; bad += tau != N(m, rows)
print("spanning trees: connected graphs tested", tested, "failures", bad)
