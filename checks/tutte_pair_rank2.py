"""The example after Corollary 5.6: two binary matroids of rank 2 on 7 elements with the same rank, number of
elements, bicycle dimension b and sizes s, t of the classes B, U of the principal tripartition, but with different
values T_M(i,-i) and different numbers of bases modulo 8.

M_1, M_2 are represented by the 2 x 7 matrices in which the nonzero vectors 10, 01, 11 of F_2^2 occur as columns
5, 1, 1 times and 3, 3, 1 times.  Everything is computed from the definitions (rank expansion of the Tutte
polynomial, cocycle space C = row space, cycle space = dual of C); the formula of Corollary 5.6 is then compared.

Usage: python3 -I tutte_pair_rank2.py
"""
from itertools import combinations
from math import comb


def rank(vectors):
    basis = []
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def span(rows):
    words = {0}
    for r in rows:
        words |= {w ^ r for w in words}
    return words


def gmul(a, b):                      # Gaussian integers as pairs (re, im)
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gpow(a, e):
    r = (1, 0)
    for _ in range(e):
        r = gmul(r, a)
    return r


def data(mult):
    cols = [v for v, m in zip((0b10, 0b01, 0b11), mult) for _ in range(m)]     # columns as vectors of F_2^2
    n, k = len(cols), rank(cols)
    # rank expansion: T(x,y) = sum over subsets A of (x-1)^(k-r(A)) (y-1)^(|A|-r(A))
    t11, tii = 0, (0, 0)
    for size in range(n + 1):
        for A in combinations(range(n), size):
            r = rank([cols[j] for j in A])
            if r == k and size == k:
                t11 += 1                                     # at (1,1) only the bases remain
            term = gmul(gpow((-1, 1), k - r), gpow((-1, -1), size - r))      # x-1 = i-1, y-1 = -i-1
            tii = (tii[0] + term[0], tii[1] + term[1])
    rows = [sum(((c >> (1 - l)) & 1) << j for j, c in enumerate(cols)) for l in range(2)]
    C = span(rows)                                                       # cocycle space
    D = {w for w in range(1 << n) if all(bin(w & c).count("1") % 2 == 0 for c in C)}   # cycle space
    bicycles = C & D
    b = len(bicycles).bit_length() - 1
    B = {j for j in range(n) if any((w >> j) & 1 for w in bicycles)}
    U = {j for j in range(n) if j not in B and any((c >> j) & 1 and (c ^ (1 << j)) in D for c in C)}
    return n, k, b, len(B), len(U), tii, t11


THETA = {(1, 0): 0, (0, 1): 2, (-1, 0): 4, (0, -1): 6}       # b = 0: T_M(i,-i) = e^{pi i theta/4}

results = []
for mult in ((5, 1, 1), (3, 3, 1)):
    n, k, b, s, t, tii, N = data(mult)
    assert b == 0 and tii in THETA
    gamma = (2 * k - n - (b + THETA[tii]) // 2) % 4
    formula = (2 ** b * (1 + k - t) + 4 * comb(gamma + 1, 2 - b)) % 8     # 2^(b-1) s = 0 when b = 0
    print(f"columns {mult}: n={n} k={k} b={b} s={s} t={t} T_M(i,-i)={tii[0]}{tii[1]:+d}i "
          f"bases={N} = {N % 8} mod 8, Corollary 5.6 gives {formula}")
    assert N % 8 == formula
    results.append((n, k, b, s, t, tii, N))
(a, b_) = results
assert a[:5] == b_[:5] == (7, 2, 0, 0, 0)
assert a[5] == (-1, 0) and b_[5] == (1, 0) and (a[6], b_[6]) == (11, 15)
print("same n, k, b, s, t; T_M(i,-i) = -1 and 1; 11 and 15 bases: OK")
