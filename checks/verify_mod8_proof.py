"""Brute-force checks for the mod-8 theorem on information sets and every lemma used in its proof.

Notation (binary [n,k] code C, coordinate j):
  N(C)        number of information sets
  u           characteristic vector of an LCD code: u.c = c.c for all c in C
  beta(C)     Brown invariant: sum_{c in C} i^wt(c) = |.| e^{i pi beta / 4}
  z_j         for LCD C: the unique codeword with z_j . c = c_j for all c in C
  C\\j, C/j    puncturing and shortening at j

Theorem A (LCD):    N = 1 + k - wt(u) + 2*g*(g+1)            (mod 8),  g = (k - beta)/2
Theorem B (hull <w>): N = 2 + 2k - (wt(r) + wt(r+w)) + 4*[wt(w) = 0 mod 4]*(1 + (k-1-beta)/2)  (mod 8)
                    where r, r+w are the two vectors of C with r.c = c.c for all c in C,
                    and beta = Brown invariant of C (it equals that of C/<w> when 4 | wt(w)).
Lemmas checked:
  L1 (LCD, odd-like, j in supp(u), e_j not in C): with z = z_j and e = wt(z) mod 4,
      C/j is LCD, u(C/j) = (u+z) without j, beta(C/j) = beta + e - 2;
      C\\j has hull <z without j>, its characteristic vectors are u\\j and (u+z)\\j.
  L2 (LCD, even, j not a zero column): with z = z_j (z_j-coordinate 0), q = wt(z)/2 mod 2,
      C\\j is LCD with u = z\\j and beta(C\\j) = beta - 2q;  C/j has hull <z>, characteristic vectors {0, z}.
  L3 (hull <w>, j in supp(w)): with r0 the characteristic vector vanishing at j, r1 = r0 + w,
      D/j is LCD with u = r0\\j and beta = beta0; D\\j is LCD with u = r1\\j and
      beta = beta0 - 1 (4 | wt(w)) or beta0 + 1 (wt(w) = 2 mod 4), beta0 = Brown of {c in D : c_j = 0}.
"""
import cmath, itertools, math, random, sys

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 2026)


def wt(x):
    return bin(x).count("1")


def dot(x, y):
    return wt(x & y) & 1


def span(rows):
    out = [0]
    for r in rows:
        out += [x ^ r for x in out]
    return out


def basis_of(vs):
    b = []
    for v in vs:
        w = v
        for x in b:
            w = min(w, w ^ x)
        if w:
            b.append(w)
    return b


def N_info(rows, n):
    k = len(rows)
    cols = [sum(((rows[i] >> j) & 1) << i for i in range(k)) for j in range(n)]
    return sum(1 for S in itertools.combinations(range(n), k) if len(basis_of([cols[j] for j in S])) == k)


def brown(words):
    s = sum(1j ** wt(c) for c in words)
    if abs(s) < 1e-9:
        return None
    return round(cmath.phase(s) / (math.pi / 4)) % 8


def hull(words):
    return [c for c in words if all(dot(c, x) == 0 for x in words)]


def char_vectors(words):
    return [r for r in words if all(dot(r, c) == wt(c) % 2 for c in words)]


def drop(x, j):
    """remove coordinate j from bitmask x"""
    low = x & ((1 << j) - 1)
    high = x >> (j + 1)
    return low | (high << j)


def puncture(rows, j):
    return basis_of([drop(r, j) for r in rows])


def shorten(rows, j):
    words = span(rows)
    return basis_of([drop(c, j) for c in words if not (c >> j) & 1])


def F_lcd(k, wu, beta):
    g = ((k - beta) // 2) % 4
    return (1 + k - wu + 2 * g * (g + 1)) % 8


def F_hull1(k, rw_sum, wtw, beta):
    extra = 0
    if wtw % 4 == 0:
        extra = 4 * (1 + ((k - 1 - beta) // 2))
    return (2 + 2 * k - rw_sum + extra) % 8


def random_code(n, k):
    while True:
        rows = [rng.randrange(1, 1 << n) for _ in range(k)]
        if len(basis_of(rows)) == k:
            return rows


def main():
    stats = dict(lcd=0, lcd_even=0, hull1=0, L1=0, L1coloop=0, L2=0, L3=0)
    fails = []
    for _ in range(4000):
        n = rng.randint(2, 11)
        k = rng.randint(1, min(6, n))
        rows = random_code(n, k)
        words = span(rows)
        H = hull(words)
        h = len(basis_of([c for c in H if c]))
        if h >= 2:
            continue
        N = N_info(rows, n)
        if h == 0:
            u = char_vectors(words)[0]
            beta = brown(words)
            ok = N % 8 == F_lcd(k, wt(u), beta)
            stats["lcd"] += 1
            stats["lcd_even"] += (u == 0)
            if not ok:
                fails.append(("A", n, k, rows))
            for j in range(n):
                z = next(c for c in words if all(dot(c, x) == (x >> j) & 1 for x in words))
                if u and (u >> j) & 1:
                    if z == (1 << j):          # coloop
                        stats["L1coloop"] += 1
                        continue
                    e = wt(z) % 4
                    S = shorten(rows, j); Sw = span(S)
                    P = puncture(rows, j); Pw = span(P)
                    c1 = (len(basis_of([c for c in hull(Sw) if c])) == 0
                          and char_vectors(Sw) == [drop(u ^ z, j)]
                          and brown(Sw) == (beta + e - 2) % 8)
                    HP = [c for c in hull(Pw) if c]
                    c2 = (HP == [drop(z, j)]
                          and sorted(char_vectors(Pw)) == sorted([drop(u, j), drop(u ^ z, j)]))
                    stats["L1"] += 1
                    if not (c1 and c2):
                        fails.append(("L1", n, k, rows, j))
                if u == 0 and any((x >> j) & 1 for x in rows):
                    q = (wt(z) // 2) % 2
                    P = puncture(rows, j); Pw = span(P)
                    S = shorten(rows, j); Sw = span(S)
                    c1 = (len(P) == k and not [c for c in hull(Pw) if c]
                          and char_vectors(Pw) == [drop(z, j)] and brown(Pw) == (beta - 2 * q) % 8)
                    HS = [c for c in hull(Sw) if c]
                    c2 = HS == [drop(z, j)] and sorted(char_vectors(Sw)) == sorted([0, drop(z, j)])
                    stats["L2"] += 1
                    if not (c1 and c2):
                        fails.append(("L2", n, k, rows, j))
        else:
            w = next(c for c in H if c)
            reps = char_vectors(words)
            beta = brown(words) if wt(w) % 4 == 0 else 0
            ok = N % 8 == F_hull1(k, sum(wt(r) for r in reps), wt(w), beta)
            stats["hull1"] += 1
            if not ok:
                fails.append(("B", n, k, rows))
            for j in range(n):
                if not (w >> j) & 1:
                    continue
                r0 = next(r for r in reps if not (r >> j) & 1)
                r1 = r0 ^ w
                D0 = [c for c in words if not (c >> j) & 1]
                beta0 = brown(D0)
                S = shorten(rows, j); Sw = span(S)
                P = puncture(rows, j); Pw = span(P)
                shift = -1 if wt(w) % 4 == 0 else 1
                c1 = (not [c for c in hull(Sw) if c] and char_vectors(Sw) == [drop(r0, j)]
                      and brown(Sw) == beta0)
                c2 = (len(P) == k and not [c for c in hull(Pw) if c]
                      and char_vectors(Pw) == [drop(r1, j)] and brown(Pw) == (beta0 + shift) % 8)
                stats["L3"] += 1
                if not (c1 and c2):
                    fails.append(("L3", n, k, rows, j))
    print(stats)
    print("failures:", len(fails), fails[:3])


if __name__ == "__main__":
    main()
