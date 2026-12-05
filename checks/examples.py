"""Examples for the paper and an independent check of the Tutte form.

Part 1. For every binary code of length n <= 6 (and random codes of length 7 and 8), compute the
Tutte polynomial of its matroid from the rank expansion
    T(x, y) = sum_{A subset E} (x-1)^{k - r(A)} (y-1)^{|A| - r(A)},
and check
  * Greene's identity  sum_{c in C} i^{wt c} = i^{n-k} (1-i)^k T(i, -i);
  * the Tutte form of the congruences (Corollary in the paper):
      b >= 2:  T(1,1) = 0 (mod 4);
      b = 1:   T(1,1) = 2 (mod 4) iff T(i,-i) = 0, and = 0 (mod 4) otherwise;
      b = 0:   T(i,-i) = i^s,  T(1,1) = 1 + 2(n + s) (mod 4),
               T(1,1) = 1 + k - |F1| + 2g(g+1) (mod 8) with g = 2k - n - s,
               where E = F1 + F2 with F1 in the row space and F2 in the dual code.
Part 2. Print the table of examples used in the paper.

Run: python3 -I examples.py
"""
import cmath
import itertools
import math
import random


def wt(x):
    return bin(x).count("1")


def dot(x, y):
    return wt(x & y) & 1


def rank(vs):
    piv = {}
    r = 0
    for v in vs:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                r += 1
                break
    return r


def span(rows):
    out = [0]
    for r in rows:
        out += [x ^ r for x in out]
    return out


def columns(rows, n):
    k = len(rows)
    return [sum(((rows[i] >> j) & 1) << i for i in range(k)) for j in range(n)]


def N_info(rows, n):
    k = len(rows)
    cols = columns(rows, n)
    return sum(1 for S in itertools.combinations(range(n), k) if rank([cols[j] for j in S]) == k)


def invariants(rows, n):
    words = span(rows)
    hull = [c for c in words if all(dot(c, g) == 0 for g in rows)]
    R = [c for c in words if all(dot(c, g) == wt(g) % 2 for g in rows)]
    gam = sum(1j ** (wt(c) % 4) for c in words)
    h = len(hull).bit_length() - 1
    beta = None if abs(gam) < 1e-9 else round(cmath.phase(gam) / (math.pi / 4)) % 8
    return dict(h=h, hull=hull, R=R, gamma=gam, beta=beta)


def predicted(rows, n):
    """value of the main theorem modulo 8:
    N = 2^h (1 + k) - sum_{r in R} wt(r) + 4 eps binom(g + 1, 2 - h),
    eps = [hull doubly-even], g = (k - h - beta)/2"""
    k = len(rows)
    inv = invariants(rows, n)
    h = inv["h"]
    eps = all(wt(c) % 4 == 0 for c in inv["hull"])
    corr = 0
    if eps:
        beta = inv["beta"]
        assert abs(abs(inv["gamma"]) - 2 ** ((k + h) / 2)) < 1e-6
        g = ((k - h - beta) // 2) % 4
        b = math.comb(g + 1, 2 - h) if h <= 2 else 0
        corr = 4 * (b % 2)
    else:
        assert abs(inv["gamma"]) < 1e-9
    res = (2 ** h * (1 + k) - sum(wt(r) for r in inv["R"]) + corr) % 8
    inv["eps"] = eps
    # the right-hand side as an integer (Table 1, column F), with gamma in {0, 1, 2, 3}
    F = 2 ** h * (1 + k) - sum(wt(r) for r in inv["R"])
    if eps and h <= 2:
        F += 4 * math.comb(((k - h - inv["beta"]) // 2) % 4 + 1, 2 - h)
    inv["F"] = F
    return 8, res, inv


def tutte_at(rows, n, x, y):
    k = len(rows)
    cols = columns(rows, n)
    tot = 0
    for A in range(1 << n):
        sel = [cols[j] for j in range(n) if (A >> j) & 1]
        r = rank(sel)
        tot += (x - 1) ** (k - r) * (y - 1) ** (len(sel) - r)
    return tot


def all_codes(n):
    """all binary codes of length n, by reduced row echelon generator matrices"""
    for k in range(n + 1):
        for piv in itertools.combinations(range(n), k):
            free = [(i, j) for i in range(k) for j in range(piv[i] + 1, n) if j not in piv]
            for bits in range(1 << len(free)):
                rows = [1 << p for p in piv]
                for t, (i, j) in enumerate(free):
                    if (bits >> t) & 1:
                        rows[i] |= 1 << j
                yield rows


def check_tutte(rows, n):
    """Corollary (Tutte form) for every bicycle dimension b, with T computed from the rank expansion."""
    k = len(rows)
    inv = invariants(rows, n)
    T11 = tutte_at(rows, n, 1, 1)
    Tii = tutte_at(rows, n, 1j, -1j)
    N = N_info(rows, n)
    ok = T11 == N
    ok &= abs(inv["gamma"] - (1j ** (n - k)) * ((1 - 1j) ** k) * Tii) < 1e-6   # Greene
    b = inv["h"]
    supB = 0
    for c in inv["hull"]:
        supB |= c
    s_, t_ = wt(supB), wt(inv["R"][0] & ~supB)
    main = 2 ** b * (1 + k - t_) - (2 ** (b - 1) * s_ if b >= 1 else 0)
    if abs(Tii) < 1e-9:
        ok &= b >= 1 and N % 8 == main % 8
    else:
        ok &= abs(abs(Tii) - 2 ** (b / 2)) < 1e-6                              # Vertigan
        theta = round(cmath.phase(Tii) / (math.pi / 4)) % 8
        ok &= (theta - b) % 2 == 0
        g = (2 * k - n - (b + theta) // 2) % 4
        corr = 4 * (math.comb(g + 1, 2 - b) % 2) if b <= 2 else 0
        ok &= N % 8 == (main + corr) % 8
        if b == 0:
            sig = [q for q in range(4) if abs(Tii - 1j ** q) < 1e-9]
            ok &= len(sig) == 1 and N % 4 == (1 + 2 * (n + sig[0])) % 4
    if b == 1:
        ok &= (N % 4 == 2) == (abs(Tii) < 1e-9)
    if b >= 2:
        ok &= N % 4 == 0
    if b == 0:  # E = U + (complement), U in the row space, complement in the dual
        u = inv["R"][0]
        ok &= all(dot(((1 << n) - 1) ^ u, g) == 0 for g in rows)
    return ok


def graph_rows(V, edges):
    """cut space: incidence rows of all vertices but the last"""
    n = len(edges)
    rows = []
    for v in range(V - 1):
        r = 0
        for j, (a, b) in enumerate(edges):
            if v in (a, b):
                r |= 1 << j
        rows.append(r)
    return rows, n


def cyclic_rows(n, g):
    """generator rows x^i g(x), g given as a bitmask of coefficients"""
    deg = g.bit_length() - 1
    return [g << i for i in range(n - deg)], n


def poly_mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def P(*exps):
    return sum(1 << e for e in exps)


def main():
    # Part 1
    cnt = fails = 0
    for n in range(0, 7):
        for rows in all_codes(n):
            cnt += 1
            if not check_tutte(rows, n):
                fails += 1
    rng = random.Random(2026)
    for _ in range(300):
        n = rng.randint(7, 8)
        k = rng.randint(1, n)
        while True:
            rows = [rng.randrange(1, 1 << n) for _ in range(k)]
            if rank(rows) == k:
                break
        cnt += 1
        if not check_tutte(rows, n):
            fails += 1
    print(f"Tutte form: {cnt} codes checked, {fails} failures")

    # Part 2
    ex = []
    K = lambda m: [(a, b) for a in range(m) for b in range(a + 1, m)]
    ex.append(("K4", graph_rows(4, K(4))))
    ex.append(("K5", graph_rows(5, K(5))))
    ex.append(("K33", graph_rows(6, [(a, b) for a in range(3) for b in range(3, 6)])))
    pet = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + \
          [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    ex.append(("Petersen", graph_rows(10, pet)))
    cube = [(a, b) for a in range(8) for b in range(a + 1, 8) if wt(a ^ b) == 1]
    ex.append(("Q3", graph_rows(8, cube)))
    wheel = [(i, (i + 1) % 5) for i in range(5)] + [(i, 5) for i in range(5)]
    ex.append(("W5", graph_rows(6, wheel)))
    ex.append(("C8", graph_rows(8, [(i, (i + 1) % 8) for i in range(8)])))
    prism = [(i, (i + 1) % 3) for i in range(3)] + [(3 + i, 3 + (i + 1) % 3) for i in range(3)] + \
            [(i, i + 3) for i in range(3)]
    ex.append(("prism", graph_rows(6, prism)))
    ham = [P(0, 1, 3), P(1, 2, 4), P(2, 3, 5), P(3, 4, 6)]  # cyclic, g = 1 + x + x^3
    ex.append(("Hamming[7,4]", (ham, 7)))
    ex.append(("ExtHamming[8,4]", ([r | ((wt(r) & 1) << 7) for r in ham], 8)))
    ex.append(("cyclic[9,3] g=x^6+x^3+1", cyclic_rows(9, P(0, 3, 6))))
    m1, m7 = P(0, 1, 4), P(0, 3, 4)
    ex.append(("cyclic[15,7] g=m1*m7", cyclic_rows(15, poly_mul(m1, m7))))
    # quadratic residue code of length 17: zeros at the quadratic residues
    QR = sorted({(x * x) % 17 for x in range(1, 17)})
    # generator polynomial: product of (x - a^r), computed via the cyclotomic coset idea:
    # find the degree-8 factor of x^17 - 1 over F_2 whose roots are a^r, r in QR.
    ex.append(("QR[17,9]", cyclic_rows(17, qr17_generator(QR))))
    ex.append(("C6", graph_rows(6, [(i, (i + 1) % 6) for i in range(6)])))
    ex.append(("simplex[7,3]", ([P(0, 1, 2, 4), P(1, 2, 3, 5), P(2, 3, 4, 6)], 7)))
    gol = P(0, 2, 4, 5, 6, 10, 11)
    g23 = [gol << i for i in range(12)]
    ex.append(("Golay[23,12]", (g23, 23)))
    ex.append(("Golay[24,12]", ([r | ((wt(r) & 1) << 23) for r in g23], 24)))
    ex.append(("even weight [12,11]", ([P(0, j) for j in range(1, 12)], 12)))

    print(f"{'example':28s} {'n':>3s} {'k':>3s} {'h':>2s}  data                    pred         N   N mod 8        F      N-F")
    for name, (rows, n) in ex:
        k = len(rows)
        if rank(rows) != k:
            rows = [r for r in rows]
            print("rank defect", name)
        mod, res, inv = predicted(rows, n)
        N = N_info(rows, n) if n <= 17 else None
        H = inv["hull"]
        supH = 0
        for c in H:
            supH |= c
        r = inv["R"][0]
        t = wt(r & ~supH)
        if inv["h"] == 0:
            data = f"wt(u)={wt(r)}, beta={inv['beta']}"
        else:
            data = f"s={wt(supH)}, t={t}, eps={int(inv['eps'])}" + (f", beta={inv['beta']}" if inv["eps"] else "")
        if n > 17:
            import subprocess
            N = int(subprocess.run(["./ninfo", str(n)] + [format(x, "x") for x in rows],
                                   capture_output=True, text=True).stdout)
        flag = "ok" if N % mod == res else "MISMATCH"
        F = inv["F"]
        assert F % 8 == res and (N - F) % 8 == 0
        print(f"{name:28s} {n:3d} {k:3d} {inv['h']:2d}  {data:34s} {res} mod {mod}  {N:7d}  {N % 8}  {flag:8s} {F:5d} {N - F:8d}")


def qr17_generator(QR):
    """the generator polynomial of the binary QR code of length 17 (degree 8),
    found as the factor of x^17 - 1 vanishing at alpha^r for r in QR, alpha of order 17 in GF(2^8)"""
    # GF(2^8) with modulus x^8 + x^4 + x^3 + x + 1 (0x11B); an element of order 17 is g^15 for a generator g.
    MOD = 0x11B

    def gmul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            if a & 0x100:
                a ^= MOD
            b >>= 1
        return r

    def gpow(a, e):
        r = 1
        while e:
            if e & 1:
                r = gmul(r, a)
            a = gmul(a, a)
            e >>= 1
        return r

    gen = next(g for g in range(2, 256) if all(gpow(g, 255 // p) != 1 for p in (3, 5, 17)))
    alpha = gpow(gen, 15)
    # multiply (x - alpha^r) over GF(2^8); coefficients end up in GF(2)
    poly = [1]
    for r in QR:
        root = gpow(alpha, r)
        new = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            new[i + 1] ^= c
            new[i] ^= gmul(c, root)
        poly = new
    assert all(c in (0, 1) for c in poly)
    return sum(c << i for i, c in enumerate(poly))


if __name__ == "__main__":
    main()
