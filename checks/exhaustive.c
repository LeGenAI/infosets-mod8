/*
 * Exhaustive check of the congruences for the number N(C) of information sets
 * of a binary linear code, over ALL binary codes of length n <= NMAX.
 *
 * Every code is enumerated once, by its generator matrix in reduced row echelon form.
 * For each code we compute
 *   N      the number of information sets (k-sets of coordinates with invertible columns),
 *   h      the dimension of the hull C cap C^perp,
 *   R      the characteristic vectors {r in C : r.c = c.c for all c in C},
 *   Gamma  sum_{c in C} i^{wt(c)} as a Gaussian integer, and beta = its argument / (pi/4),
 * and check:
 *   h >= 2                     N = 0 (mod 4)
 *   h = 0  (LCD, R = {u})      N = 1 + k - wt(u) + 2 g (g + 1) (mod 8),  g = (k - beta)/2,
 *                              |Gamma|^2 = 2^k, wt(u) = beta (mod 4)
 *   h = 1  (hull <w>, R = {r, r+w})
 *                              N = 2 + 2k - wt(r) - wt(r+w) + 4 [4 | wt w] (1 + (k-1-beta)/2) (mod 8),
 *                              Gamma = 0 if wt(w) = 2 (mod 4), |Gamma|^2 = 2^(k+1) otherwise.
 *
 * Usage: ./exhaustive NMAX     (NMAX <= 12; NMAX = 9 takes about a minute)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int popc(uint32_t x) { return __builtin_popcount(x); }

static int nbits_g;

static int rank_vecs(const uint32_t *v, int m)
{
    uint32_t piv[32] = {0};
    int r = 0;
    for (int i = 0; i < m; i++) {
        uint32_t x = v[i];
        for (int b = nbits_g - 1; b >= 0 && x; b--) {
            if (!((x >> b) & 1)) continue;
            if (piv[b]) x ^= piv[b];
            else { piv[b] = x; r++; x = 0; }
        }
    }
    return r;
}

/* beta in {0..7} from a nonzero Gaussian integer a + b i lying on one of the 8 rays */
static int beta_of(long a, long b)
{
    if (b == 0 && a > 0) return 0;
    if (a == b && a > 0) return 1;
    if (a == 0 && b > 0) return 2;
    if (a == -b && b > 0) return 3;
    if (b == 0 && a < 0) return 4;
    if (a == b && a < 0) return 5;
    if (a == 0 && b < 0) return 6;
    if (a == -b && a > 0) return 7;
    return -1;
}

static int mod(int x, int m) { return ((x % m) + m) % m; }

static long ncodes, nlcd, nh1, nh2, nfail;

static void check_code(const uint32_t *rows, int n, int k)
{
    /* N: number of information sets */
    long N = 0;
    if (k == 0) N = 1;
    else {
        uint32_t cols[32];
        for (int j = 0; j < n; j++) {
            uint32_t c = 0;
            for (int i = 0; i < k; i++) c |= ((rows[i] >> j) & 1u) << i;
            cols[j] = c;
        }
        nbits_g = k;
        uint32_t s = (1u << k) - 1;
        while (s < (1u << n)) {
            uint32_t sel[32];
            int m = 0;
            for (int j = 0; j < n; j++) if ((s >> j) & 1) sel[m++] = cols[j];
            if (rank_vecs(sel, m) == k) N++;
            uint32_t c = s & (~s + 1), r = s + c;
            s = (((r ^ s) >> 2) / c) | r;
        }
    }

    /* words: hull, characteristic vectors, Gamma */
    long cnt[4] = {0, 0, 0, 0};
    uint32_t hullv[1024], charv[1024];
    int nh = 0, nc = 0;
    uint32_t w = 0;
    int rw[32];
    for (int i = 0; i < k; i++) rw[i] = popc(rows[i]) & 1;
    for (uint32_t t = 0; t < (1u << k); t++) {
        int wt = popc(w);
        cnt[wt & 3]++;
        int inhull = 1, ischar = 1;
        for (int i = 0; i < k; i++) {
            int d = popc(w & rows[i]) & 1;
            if (d) inhull = 0;
            if (d != rw[i]) ischar = 0;
        }
        if (inhull) hullv[nh++] = w;
        if (ischar) charv[nc++] = w;
        if (t + 1 < (1u << k)) w ^= rows[__builtin_ctz(t + 1)];
    }
    long ga = cnt[0] - cnt[2], gb = cnt[1] - cnt[3];
    int h = 0;
    while ((1 << h) < nh) h++;
    int ok = 1;
    if (nc != nh) ok = 0; /* R must be a coset of the hull */
    ncodes++;
    /* general formula, every hull dimension h:
       N = 2^h (1 + k) - sum_{r in R} wt(r) + 4 eps binom(g + 1, 2 - h)  (mod 8),
       eps = [hull doubly-even], W_C(1,i) = 2^{(k+h)/2} e^{i pi beta/4}, g = (k - h - beta)/2 */
    {
        int eps = 1;
        for (int t = 0; t < nh; t++) if (popc(hullv[t]) % 4) eps = 0;
        long sumR = 0;
        for (int t = 0; t < nc; t++) sumR += popc(charv[t]);
        int corr = 0;
        if (eps) {
            int beta = beta_of(ga, gb);
            if (beta < 0 || ga * ga + gb * gb != (1L << (k + h))) ok = 0;
            else {
                int g = mod((k - h - beta) / 2, 4);
                int bin = h == 0 ? ((g + 1) * g / 2) : h == 1 ? (g + 1) : h == 2 ? 1 : 0;
                corr = 4 * (bin & 1);
            }
        } else if (ga != 0 || gb != 0) ok = 0;
        int F = mod((int)(((1L << h) * (1 + k) - sumR) % 8) + corr, 8);
        if (mod(N, 8) != F) ok = 0;
        if (h == 3 || h >= 4) { /* consequences: N = 4 |supp H| (h = 3), N = 0 (h >= 4) mod 8 */
            uint32_t sup = 0;
            for (int t = 0; t < nh; t++) sup |= hullv[t];
            int want = h == 3 ? (4 * popc(sup)) % 8 : 0;
            if (mod(N, 8) != want) ok = 0;
        }
    }
    if (h >= 2) {
        nh2++;
        if (N % 4 != 0) ok = 0;
    } else if (h == 0) {
        nlcd++;
        uint32_t u = charv[0];
        int beta = beta_of(ga, gb);
        if (beta < 0 || ga * ga + gb * gb != (1L << k)) ok = 0;
        else {
            int g = mod((k - beta) / 2, 4);
            int F = mod(1 + k - popc(u) + 2 * g * (g + 1), 8);
            if (mod(N, 8) != F) ok = 0;
            if (mod(popc(u) - beta, 4) != 0) ok = 0;
            if (mod(N, 4) != mod(1 + k - popc(u), 4)) ok = 0;
        }
    } else {
        nh1++;
        uint32_t wv = hullv[0] ? hullv[0] : hullv[1];
        int sumw = popc(charv[0]) + popc(charv[1]);
        int extra = 0;
        if (popc(wv) % 4 == 0) {
            int beta = beta_of(ga, gb);
            if (beta < 0 || ga * ga + gb * gb != (1L << (k + 1))) ok = 0;
            else extra = 4 * mod(1 + (k - 1 - beta) / 2, 2);
        } else if (ga != 0 || gb != 0) ok = 0;
        int F = mod(2 + 2 * k - sumw + extra, 8);
        if (mod(N, 8) != F) ok = 0;
        if (mod(N, 4) != mod(popc(wv), 4)) ok = 0;
    }
    if (!ok) {
        nfail++;
        if (nfail <= 5) {
            printf("FAIL n=%d k=%d h=%d N=%ld rows:", n, k, h, N);
            for (int i = 0; i < k; i++) printf(" %x", rows[i]);
            printf("\n");
        }
    }
}

/* enumerate all reduced row echelon generator matrices of dimension k, length n */
static void enum_rref(int n, int k)
{
    int piv[32];
    for (int i = 0; i < k; i++) piv[i] = i;
    for (;;) {
        /* free positions: row i, column j > piv[i], j not a pivot */
        int isp[32] = {0};
        for (int i = 0; i < k; i++) isp[piv[i]] = 1;
        int fr[64], fc[64], F = 0;
        for (int i = 0; i < k; i++)
            for (int j = piv[i] + 1; j < n; j++)
                if (!isp[j]) { fr[F] = i; fc[F] = j; F++; }
        for (uint64_t m = 0; m < (1ULL << F); m++) {
            uint32_t rows[32];
            for (int i = 0; i < k; i++) rows[i] = 1u << piv[i];
            for (int f = 0; f < F; f++)
                if ((m >> f) & 1) rows[fr[f]] |= 1u << fc[f];
            check_code(rows, n, k);
        }
        /* next combination of pivots */
        int i = k - 1;
        while (i >= 0 && piv[i] == n - k + i) i--;
        if (i < 0) break;
        piv[i]++;
        for (int t = i + 1; t < k; t++) piv[t] = piv[t - 1] + 1;
    }
}

int main(int argc, char **argv)
{
    int NMAX = argc > 1 ? atoi(argv[1]) : 7;
    for (int n = 1; n <= NMAX; n++) {
        long c0 = ncodes, f0 = nfail, l0 = nlcd, a0 = nh1, b0 = nh2;
        for (int k = 0; k <= n; k++) enum_rref(n, k);
        printf("n=%d codes=%ld (LCD %ld, hull dim 1 %ld, hull dim >=2 %ld) failures=%ld\n", n,
               ncodes - c0, nlcd - l0, nh1 - a0, nh2 - b0, nfail - f0);
        fflush(stdout);
    }
    printf("total codes=%ld failures=%ld\n", ncodes, nfail);
    return nfail != 0;
}
