"""Residues of N mod 8 that occur, by hull dimension h, over all binary codes of length <= 7 (RREF enumeration);
and the examples with 8 || N for h = 4, 5."""
import sys, itertools
sys.path.insert(0, '.')
from lib2 import *
from collections import defaultdict
def rref_codes(n, k):
    for piv in itertools.combinations(range(n), k):
        free = [(i, j) for i in range(k) for j in range(n) if j > piv[i] and j not in piv]
        for bits in itertools.product((0, 1), repeat=len(free)):
            rows = [1 << (n - 1 - piv[i]) for i in range(k)]
            for (i, j), b in zip(free, bits):
                if b: rows[i] |= 1 << (n - 1 - j)
            yield rows
occ = defaultdict(set); total = 0
for n in range(1, 8):
    for k in range(1, n + 1):
        for G in rref_codes(n, k):
            C = span(G)
            H = [c for c in C if all(dot(c, g) == 0 for g in G)]
            h = len(H).bit_length() - 1
            occ[h].add(N(G, n) % 8); total += 1
print("codes", total)
for h in sorted(occ): print("h", h, sorted(occ[h]))
ex = [("extended Hamming [8,4]", 8, ["11110000", "11001100", "10101010", "11111111"]),
      ("SO [15,5]", 15, ['111111000010001', '001111101001010', '111101110011010', '001100110111001', '011001001101101'])]
for name, n, rows in ex:
    G = rows_int(rows); I = invariants(G, n); print(name, "h", I['h'], "N", N(G, n))
