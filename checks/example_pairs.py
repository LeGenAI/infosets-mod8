"""Example 1.3: the two binary [10,4] codes (hull of dimension 1) and the two binary LCD [9,5] codes.
Each pair has the same weight enumerator but different N mod 8; Theorem 1.1 gives the right residue for all four.
Run: python3 -I example_pairs.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from examples import wt, span, N_info, predicted

PAIRS = [
    ("[10,4], hull of dimension 1", 10,
     ["0011010111", "0111001100", "0100011100", "1011101101"],
     ["0011110110", "0011001001", "1110010110", "1001010000"], (94, 98)),
    ("[9,5], LCD", 9,
     ["101001010", "101010000", "001010100", "101101000", "110110111"],
     ["000010011", "101100010", "010101100", "111100000", "100010000"], (51, 55)),
]
for name, n, A, B, expected in PAIRS:
    wds, Ns = [], []
    for rows_s in (A, B):
        rows = [int(r, 2) for r in rows_s]
        cols_nonzero = all(any((r >> j) & 1 for r in rows) for j in range(n))
        wd = [0] * (n + 1)
        for c in span(rows):
            wd[wt(c)] += 1
        N = N_info(rows, n)
        _, res, inv = predicted(rows, n)
        print(f"{name}: N = {N} (mod 8: {N % 8}), formula {res}, h = {inv['h']}, "
              f"char weights {sorted(wt(r) for r in inv['R'])}, weights {wd}, no zero coordinate: {cols_nonzero}")
        assert cols_nonzero and N % 8 == res
        wds.append(wd); Ns.append(N)
    assert wds[0] == wds[1] and tuple(Ns) == expected and Ns[0] % 8 != Ns[1] % 8
print("OK")
