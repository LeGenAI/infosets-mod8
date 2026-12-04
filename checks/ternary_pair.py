"""Closing remark of the paper: two ternary LCD [7,3] codes with the same weight distribution and
Gram determinant 1, but N = 19 and N = 16 (so N mod 9 is not a function of the weights and the hull).
Run: python3 -I ternary_pair.py
"""
import itertools
from collections import Counter


def rank3(rows):
    rows = [r[:] for r in rows]
    r = 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(r, len(rows)) if rows[i][c] % 3), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = 1 if rows[r][c] == 1 else 2
        rows[r] = [(x * inv) % 3 for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % 3:
                f = rows[i][c]
                rows[i] = [(a - f * b) % 3 for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def det3(M):
    a, b, c = M
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0])) % 3


def data(G):
    n, k = len(G[0]), len(G)
    N = sum(1 for S in itertools.combinations(range(n), k)
            if rank3([[g[j] for j in S] for g in G]) == k)
    wd = Counter()
    for m in itertools.product(range(3), repeat=k):
        w = [sum(a * g[j] for a, g in zip(m, G)) % 3 for j in range(n)]
        wd[sum(1 for x in w if x)] += 1
    gram = [[sum(x * y for x, y in zip(g, h)) % 3 for h in G] for g in G]
    return N, [wd[i] for i in range(n + 1)], det3(gram)


G1 = [[2, 0, 0, 0, 0, 2, 2], [2, 2, 1, 2, 1, 1, 2], [2, 1, 2, 1, 0, 0, 1]]
G2 = [[1, 1, 0, 2, 0, 2, 1], [2, 2, 1, 2, 1, 0, 0], [0, 0, 1, 1, 1, 0, 0]]
d1, d2 = data(G1), data(G2)
print("code 1: N =", d1[0], "weights", d1[1], "Gram det", d1[2])
print("code 2: N =", d2[0], "weights", d2[1], "Gram det", d2[2])
assert d1[1] == d2[1] and d1[2] == d2[2] == 1 and (d1[0], d2[0]) == (19, 16)
print("OK")
