"""The [18,9] code of the closing questions: hull dimension 6 and N = 17048 = 8 * 2131.  Run: python3 -I example18.py"""
import itertools
P = ["010111100", "010111011", "011010001", "110111001", "000010110", "000010111", "001011010", "101010110", "111101100"]
rows = [[1 if j == i else 0 for j in range(9)] + [int(c) for c in P[i]] for i in range(9)]
n, k = 18, 9
def rank(vs):
    B = []
    for v in vs:
        for b in B: v = min(v, v ^ b)
        if v: B.append(v)
    return len(B)
R = [int(''.join(map(str, r)), 2) for r in rows]
cols = [sum(((R[i] >> (n - 1 - j)) & 1) << i for i in range(k)) for j in range(n)]
N = sum(1 for S in itertools.combinations(range(n), k) if rank([cols[j] for j in S]) == k)
C = [0]
for g in R: C = C + [x ^ g for x in C]
H = [c for c in C if all(bin(c & g).count('1') % 2 == 0 for g in R)]
print("hull dimension", len(H).bit_length() - 1, "N =", N, "N mod 16 =", N % 16)
assert len(H) == 64 and N == 17048
