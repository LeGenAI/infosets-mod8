"""Clean helpers for binary codes (bit j of an integer = coordinate j).  All rank tests use a proper xor basis."""
import random
rng = random.Random(0)
def wt(x): return bin(x).count('1')
def dot(a, b): return wt(a & b) & 1
class Basis:
    """xor basis with distinct leading bits"""
    def __init__(self, vs=()):
        self.piv = {}
        for v in vs: self.add(v)
    def reduce(self, v):
        while v:
            p = v.bit_length() - 1
            if p in self.piv: v ^= self.piv[p]
            else: return v
        return 0
    def add(self, v):
        v = self.reduce(v)
        if v: self.piv[v.bit_length() - 1] = v; return True
        return False
    def __len__(self): return len(self.piv)
def rank(vs): return len(Basis(vs))
def nullspace(G, n):
    """basis of {x in F_2^n : x.g = 0 for all g in G}"""
    rows = []
    B = {}
    for g in G:
        v = g
        for p in sorted(B, reverse=True):
            if (v >> p) & 1: v ^= B[p]
        if v:
            p = v.bit_length() - 1
            for q in list(B):
                if (B[q] >> p) & 1: B[q] ^= v
            B[p] = v
    # now B is reduced row echelon (each pivot bit appears only in its row)
    free = [j for j in range(n) if j not in B]
    out = []
    for f in free:
        x = 1 << f
        for p, r in B.items():
            if (r >> f) & 1: x |= 1 << p
        out.append(x)
    return out
def hull(G, n):
    """basis of span(G) cap span(G)^perp"""
    k = len(G)
    gram = [sum(dot(G[i], G[j]) << j for j in range(k)) for i in range(k)]
    ker = nullspace(gram, k)          # coefficient vectors lam with lam * Gram = 0 (Gram symmetric)
    out = []
    for lam in ker:
        v = 0
        for i in range(k):
            if (lam >> i) & 1: v ^= G[i]
        out.append(v)
    return out
def rand_so(n, h, tries=20000):
    H = []; B = Basis()
    for _ in range(tries):
        v = rng.getrandbits(n)
        if v and wt(v) % 2 == 0 and all(dot(v, x) == 0 for x in H) and B.add(v):
            H.append(v)
            if len(H) == h: return H
    return None
def rand_code_with_hull(H, n, a, tries=400):
    """C = H + a random vectors of H^perp, returned only if rank = h + a and the hull is exactly H"""
    P = nullspace(H, n)
    G = list(H); B = Basis(H)
    for _ in range(tries):
        if len(G) == len(H) + a: break
        v = 0
        for p in P:
            if rng.getrandbits(1): v ^= p
        if B.add(v): G.append(v)
    if len(G) != len(H) + a: return None
    if len(hull(G, n)) != len(H): return None
    return G
