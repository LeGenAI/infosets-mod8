#!/usr/bin/env python3
"""Check Corollary 6.5 (spanning trees modulo 8) against the matrix-tree theorem.

For a connected graph Gamma = (V, E) (loops and multiple edges allowed) we compute
  tau      the number of spanning trees (matrix-tree theorem, exact integer determinant),
  b, B     the bicycle space (cut space ∩ cycle space), its dimension and the union of its supports,
  U        supp(r) \\ B for a characteristic cut r (|r ∩ D| ≡ |D| mod 2 for every cut D),
  Sigma    sum over all 2^{|V|-1} cuts D of i^{|D|}, as an exact Gaussian integer,
and test both the original statement of the corollary (through beta and gamma) and the form
  (a) b = 0:  Sigma (1-i)^{|U|} = ±2^{(|V|+|U|-1)/2},  tau ≡ |V|-|U| (mod 4),
              tau ≡ ±1 (mod 8) for the sign +, tau ≡ ±3 (mod 8) for the sign -;
  (b) b = 1, bicycle space {0, D0}:  tau ≡ 2(|V|-|U|) - |D0| + 4 delta (mod 8), where delta = 1 if
              Sigma (1-i)^{|V|-2} = ±2^{|V|-1} and delta = 0 otherwise (then Sigma (1-i)^{|V|-2} is 0 or ±i 2^{|V|-1});
  (c) b = 2:  tau ≡ 4(|V| + |U| + [Sigma != 0]) - 2|B| (mod 8).
Graphs: all connected simple graphs with 2..7 vertices (networkx atlas), and random connected multigraphs with
loops. Usage: python3 trees_mod8_check.py [number of random multigraphs] [seed] [max vertices]
"""
import random
import sys
from fractions import Fraction
from itertools import product

import networkx as nx


def det(M):
    """Exact determinant of an integer matrix (fraction-free elimination over Q)."""
    A = [[Fraction(x) for x in row] for row in M]
    n, d = len(A), Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            if f:
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return int(d)


def tau(nv, edges):
    L = [[0] * nv for _ in range(nv)]
    for a, b in edges:
        if a != b:
            L[a][a] += 1
            L[b][b] += 1
            L[a][b] -= 1
            L[b][a] -= 1
    return det([row[1:] for row in L[1:]])


def gmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def gpow(x, e):
    r = (1, 0)
    for _ in range(e):
        r = gmul(r, x)
    return r


I_POW = [(1, 0), (0, 1), (-1, 0), (0, -1)]


def data(nv, edges):
    m = len(edges)
    rows = []
    for v in range(nv - 1):  # the rows of all but one vertex span the cut space of a connected graph
        x = 0
        for j, (a, b) in enumerate(edges):
            if (a == v) != (b == v):  # a loop lies in no cut
                x |= 1 << j
        rows.append(x)
    cuts = []
    for coeffs in product((0, 1), repeat=nv - 1):
        x = 0
        for c, r in zip(coeffs, rows):
            if c:
                x ^= r
        cuts.append(x)
    wt = lambda x: bin(x).count("1")
    dot = lambda x, y: wt(x & y) & 1
    hull = [x for x in cuts if all(dot(x, y) == 0 for y in rows)]
    b = len(hull).bit_length() - 1
    Bset = 0
    for x in hull:
        Bset |= x
    r = next(x for x in cuts if all(dot(x, y) == wt(y) & 1 for y in rows))
    U = wt(r & ~Bset)
    S = (0, 0)
    for x in cuts:
        S = (S[0] + I_POW[wt(x) % 4][0], S[1] + I_POW[wt(x) % 4][1])
    return m, b, hull, wt(Bset), U, S


def beta_of(S, k):
    """beta with S = sqrt2^k e^{pi i beta/4}, or None if S = 0."""
    if S == (0, 0):
        return None
    for beta in range(8):
        w = gmul(gpow((1, 1), beta), (1, 0))  # (1+i)^beta = sqrt2^beta e^{pi i beta/4}
        # S * conj((1+i)^beta) must equal 2^{(k+beta)/2}... compare directions instead
        cross = S[0] * w[1] - S[1] * w[0]
        inner = S[0] * w[0] + S[1] * w[1]
        if cross == 0 and inner > 0:
            return beta
    raise AssertionError("Sigma is not sqrt2^k times an eighth root of unity")


def check(nv, edges, stats):
    t = tau(nv, edges)
    m, b, hull, s, U, S = data(nv, edges)
    k = nv - 1
    one_minus_i = (1, -1)
    if b == 0:
        P = gmul(S, gpow(one_minus_i, U))
        e2 = nv + U - 1
        assert e2 % 2 == 0 and P[1] == 0 and abs(P[0]) == 2 ** (e2 // 2), (nv, edges, S, U)
        assert (t - (nv - U)) % 4 == 0
        assert (t % 8 in (1, 7)) == (P[0] > 0)
        beta = beta_of(S, k)  # original form
        gamma = Fraction(k - beta, 2)
        assert gamma.denominator == 1 and (t - (nv - U + 2 * gamma * (gamma + 1))) % 8 == 0
        stats["a+" if P[0] > 0 else "a-"] += 1
    elif b == 1:
        D0 = next(x for x in hull if x)
        d0 = bin(D0).count("1")
        Q = gmul(S, gpow(one_minus_i, nv - 2))
        delta = 1 if (Q[1] == 0 and Q[0] != 0) else 0
        if delta:
            assert abs(Q[0]) == 2 ** (nv - 1)
        else:
            assert Q[0] == 0 and abs(Q[1]) in (0, 2 ** (nv - 1))
        assert (S != (0, 0)) == (d0 % 4 == 0)
        assert (t - (2 * (nv - U) - d0 + 4 * delta)) % 8 == 0, (nv, edges)
        eps = 1 if d0 % 4 == 0 else 0  # original form
        if eps:
            beta = beta_of(S, k + 1)
            g = Fraction(nv - 2 - beta, 2)
            assert g.denominator == 1 and (t - (2 * (nv - U) - d0 + 4 * (g + 1))) % 8 == 0
        else:
            assert (t - (2 * (nv - U) - d0)) % 8 == 0
        stats["b1" if delta else "b0"] += 1
    elif b == 2:
        eps = 1 if S != (0, 0) else 0
        assert eps == (1 if all(bin(x).count("1") % 4 == 0 for x in hull) else 0)
        assert (t - (4 * (nv + U + eps) - 2 * s)) % 8 == 0
        stats["c"] += 1
    else:
        assert t % 8 == 0 or b < 3 or t % (2 ** b) == 0
        stats["b>=3"] += 1


def main():
    nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 20261204
    maxv = int(sys.argv[3]) if len(sys.argv) > 3 else 9
    stats = {"a+": 0, "a-": 0, "b0": 0, "b1": 0, "c": 0, "b>=3": 0}
    simple = 0
    for G in nx.graph_atlas_g():
        if G.number_of_nodes() >= 2 and nx.is_connected(G):
            check(G.number_of_nodes(), list(G.edges()), stats)
            simple += 1
    rng = random.Random(seed)
    done = 0
    while done < nrand:
        nv = rng.randint(2, maxv)
        m = rng.randint(nv - 1, 2 * nv + 4)
        edges = [(rng.randrange(nv), rng.randrange(nv)) for _ in range(m)]
        G = nx.MultiGraph()
        G.add_nodes_from(range(nv))
        G.add_edges_from(edges)
        if not nx.is_connected(G):
            continue
        check(nv, edges, stats)
        done += 1
    print(f"connected simple graphs with 2..7 vertices: {simple}; random connected multigraphs with loops: {done} (2..{maxv} vertices, seed {seed})")
    print("cases:", stats)
    print("all checks passed")


if __name__ == "__main__":
    main()
