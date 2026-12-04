/* Count the information sets of a binary code given by generator rows.
 * Usage: ./ninfo n row1 row2 ...   (rows as hexadecimal bitmasks, bit j = coordinate j, n <= 32)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv)
{
    int n = atoi(argv[1]), k = argc - 2;
    uint32_t rows[32], cols[32];
    for (int i = 0; i < k; i++) rows[i] = (uint32_t)strtoul(argv[2 + i], 0, 16);
    for (int j = 0; j < n; j++) {
        uint32_t c = 0;
        for (int i = 0; i < k; i++) c |= ((rows[i] >> j) & 1u) << i;
        cols[j] = c;
    }
    long long N = 0;
    uint64_t s = (1ULL << k) - 1;
    while (s < (1ULL << n)) {
        uint32_t piv[32] = {0};
        int r = 0;
        for (int j = 0; j < n; j++) {
            if (!((s >> j) & 1)) continue;
            uint32_t x = cols[j];
            for (int b = k - 1; b >= 0 && x; b--) {
                if (!((x >> b) & 1)) continue;
                if (piv[b]) x ^= piv[b];
                else { piv[b] = x; r++; x = 0; }
            }
        }
        if (r == k) N++;
        uint64_t c = s & (~s + 1), rr = s + c;
        s = (((rr ^ s) >> 2) / c) | rr;
    }
    printf("%lld\n", N);
    return 0;
}
