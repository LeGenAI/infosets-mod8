"""Two binary LCD [14,6] codes with the same weight modulo 8 for every message, the same integer Gram matrix,
and numbers of information sets that differ modulo 16 (Section 7 of the paper).

Columns are integers; bit i of a column is its entry in row i (row 1 = least significant bit).
Run: python3 -I mod16_pair.py
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from examples import predicted, rank, wt  # noqa: E402

k = 6
common = [3, 2, 4, 8, 16, 32]
cols1 = common + [49, 50, 52, 55, 56, 59, 61, 62]
cols2 = common + [48, 51, 53, 54, 57, 58, 60, 63]


def rows_of(cols):
    return [sum(((c >> i) & 1) << j for j, c in enumerate(cols)) for i in range(k)]


def N_info(cols):
    return sum(1 for S in itertools.combinations(cols, k) if rank(list(S)) == k)


def codeword(rows, m):
    x = 0
    for i in range(k):
        if (m >> i) & 1:
            x ^= rows[i]
    return x


R1, R2 = rows_of(cols1), rows_of(cols2)
n = len(cols1)
print("generator rows (coordinate 1 first):")
for name, R in (("C1", R1), ("C2", R2)):
    for r in R:
        print(" ", name, format(r, f"0{n}b")[::-1])
w1 = [wt(codeword(R1, m)) for m in range(1 << k)]
w2 = [wt(codeword(R2, m)) for m in range(1 << k)]
print("weights mod 8 agree for every message:", all((a - b) % 8 == 0 for a, b in zip(w1, w2)))
print("exact weights agree for every message:", w1 == w2)
print("messages whose weights differ (by 8):", sum(a != b for a, b in zip(w1, w2)))
G1 = [[wt(a & b) for b in R1] for a in R1]
G2 = [[wt(a & b) for b in R2] for a in R2]
print("integer Gram matrices equal:", G1 == G2)
print("weight distributions equal:", sorted(w1) == sorted(w2))
N1, N2 = N_info(cols1), N_info(cols2)
print(f"N(C1) = {N1} = {N1 % 8} mod 8 = {N1 % 16} mod 16")
print(f"N(C2) = {N2} = {N2 % 8} mod 8 = {N2 % 16} mod 16")
for name, R in (("C1", R1), ("C2", R2)):
    mod, res, inv = predicted(R, n)
    print(f"{name}: hull dim {inv['h']}, wt(u) = {wt(inv['R'][0])}, beta = {inv['beta']}, Theorem 1.1 gives {res} mod 8")
