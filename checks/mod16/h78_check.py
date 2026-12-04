"""Codes of the closing questions with hull dimension 7 (n = 20) and 8 (n = 21) whose numbers of information sets
are 8 modulo 16.  Input format of ncount (rows in hexadecimal, bit j = coordinate j).
Found by: python3 -I conj_test2.py 7 400 7 8 9.   Run: python3 -I h78_check.py  (needs ./ncount)"""
import subprocess, sys
sys.path.insert(0, '.')
import clib as L
lines = open('h78_examples.txt').read().split('\n')
lines = [l for l in lines if l.strip()]
out = subprocess.run(['./ncount'], input='\n'.join(lines) + '\n', capture_output=True, text=True).stdout.split()
for l, N in zip(lines, out):
    f = l.split(); n, k = int(f[0]), int(f[1]); G = [int(x, 16) for x in f[2:]]
    assert L.rank(G) == k
    h = len(L.hull(G, n))
    print(f"n={n} k={k} h={h} N={N} N mod 16 = {int(N) % 16}")
    assert int(N) % 16 == 8
