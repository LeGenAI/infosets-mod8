/* Batch counter of information sets of binary codes.
 * stdin: one code per line: n k row_1 ... row_k (rows as hexadecimal bitmasks, bit j = coordinate j, n <= 40, k <= 32)
 * stdout: N per line. Enumerates all k-subsets of columns (fine for C(n,k) up to ~1e8). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static int n, k; static uint32_t cols[64];
static long long cnt;
static void rec(int j, int r, uint32_t *piv) {
    if (r == k) { cnt++; return; }
    if (n - j < k - r) return;
    /* choose column j */
    uint32_t x = cols[j];
    for (int b = k - 1; b >= 0 && x; b--) if ((x >> b) & 1) { if (piv[b]) x ^= piv[b]; else break; }
    if (x) {
        int b = 31 - __builtin_clz(x);
        piv[b] = x; rec(j + 1, r + 1, piv); piv[b] = 0;
    }
    rec(j + 1, r, piv);
}
int main(void) {
    char line[4096];
    while (fgets(line, sizeof line, stdin)) {
        char *p = line; n = (int)strtol(p, &p, 10); k = (int)strtol(p, &p, 10);
        uint64_t rows[32];
        for (int i = 0; i < k; i++) rows[i] = strtoull(p, &p, 16);
        for (int j = 0; j < n; j++) { uint32_t c = 0; for (int i = 0; i < k; i++) c |= (uint32_t)((rows[i] >> j) & 1u) << i; cols[j] = c; }
        uint32_t piv[32] = {0}; cnt = 0; rec(0, 0, piv);
        printf("%lld\n", cnt); fflush(stdout);
    }
    return 0;
}
