"""Self-dual codes: N(C) = 2 N(C\\j) and N(C) = 2 F(C\\j) (mod 16), F = right-hand side of Theorem 1.1 (mod 8).
The program checks the congruence modulo 16 on every class of length 2..24 (Harada-Munemasa classification): for
every coordinate j when n <= 16, and for the three coordinates j = 0, n/2, n-1 when 18 <= n <= 24."""
import gzip, json, subprocess, sys, math, cmath
sys.path.insert(0, '.')
DB = sys.argv[1]  # folder with the files classes-bin-n<length>.jsonl.gz
def wt(x): return bin(x).count('1')
def dot(a, b): return wt(a & b) & 1
def span(G):
    S = [0]
    for g in G: S = S + [x ^ g for x in S]
    return S
def rank(vs):
    B = []
    for v in vs:
        for b in B: v = min(v, v ^ b)
        if v: B.append(v)
    return len(B)
def F(G, n):
    """right-hand side of (1) mod 8"""
    C = span(G); k = rank(G)
    H = [c for c in C if all(dot(c, g) == 0 for g in G)]; h = len(H).bit_length() - 1
    R = [r for r in C if all(dot(r, g) == wt(g) & 1 for g in G)]
    Bm = 0
    for x in H: Bm |= x
    s = wt(Bm); t = wt(R[0] & ~Bm)
    eps = all(wt(x) % 4 == 0 for x in H); corr = 0
    if eps:
        W = sum(1j ** wt(c) for c in C); beta = round(cmath.phase(W) / (math.pi / 4)) % 8
        g = ((k - h - beta) // 2) % 4
        corr = 4 * (math.comb(g + 1, 2 - h) % 2) if h <= 2 else 0
    return (2 ** h * (1 + k - t) - (2 ** (h - 1) * s if h else 0) + corr) % 8, h
def puncture(G, n, j):
    return [((g >> (j + 1)) << j) | (g & ((1 << j) - 1)) for g in G]
bad = tot = 0
for n in range(2, 26, 2):
    try: rows = [json.loads(l) for l in gzip.open(f'{DB}/classes-bin-n{n}.jsonl.gz', 'rt')]
    except FileNotFoundError: continue
    codes = [[sum(b << j for j, b in enumerate(row)) for row in r['rows']] for r in rows]
    inp = ''.join(f"{n} {len(G)} " + ' '.join(format(g, 'x') for g in G) + '\n' for G in codes)
    Ns = [int(x) for x in subprocess.run(['./ncount'], input=inp, capture_output=True, text=True).stdout.split()]
    for G, Nv in zip(codes, Ns):
        for j in ([0, n // 2, n - 1] if n > 16 else range(n)):
            P = puncture(G, n, j)
            f, hp = F(P, n - 1)
            tot += 1
            if Nv % 16 != (2 * f) % 16 or hp != n // 2 - 1: bad += 1; print("FAIL", n, j, Nv, f, hp)
    print(f"n={n}: {len(codes)} classes, N mod 16 values {sorted(set(x % 16 for x in Ns))}", flush=True)
print("checks", tot, "failures", bad)
