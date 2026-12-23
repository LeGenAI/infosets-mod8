# Checks for the mod-16 statements (Corollary 6.2 and the closing questions)

Build the counter first: `cc -O3 -o ncount ncount.c` (reads `n k row_1 ... row_k`, rows in hexadecimal, bit j = coordinate j).

| program | what it checks |
|---|---|
| `python3 -I example18.py` | the [18,9] code with hull dimension 6 and N = 17048 = 8 * 2131 |
| `python3 -I conj_test2.py SEED COUNT 5 10 4` | Question 7.7: 16 \| N for random codes with exact hull dimension 5 <= h <= 10 and n <= 2h + 4. Version 4 of the paper quotes seed 1 with 3000 codes and seed 2 with 100000 codes, 103000 in all, with no failure (logs `random_seed1_3000.log`, `random_seed2_100000.log`; each pair (h, n - 2h) occurs at least 2772 times) |
| `python3 -I conj_test2.py 7 400 7 8 9` | search for codes with h = 7, 8 and N not divisible by 16 (log `h78_search_seed7.log`) |
| `python3 -I h78_check.py` | the two codes of Question 7.7 with h = 7, n = 20 (N = 61512) and h = 8, n = 21 (N = 75464), from `h78_examples.txt` |
| `python3 -I sd_check.py DB 10 12 ... 28` | N mod 16 and v2(N) for every self-dual code of the given lengths; `DB` is a folder with one file `classes-bin-n<length>.jsonl.gz` per length: one JSON object per line, with the generator matrix of one class of the Harada–Munemasa database as a list of 0/1 rows under the key `rows` |
| `python3 -I sd_mod16.py DB` | Corollary 6.2: N(C) = 2 F(C\j) (mod 16) for every self-dual code of length <= 24 (every coordinate for n <= 16; the coordinates 0, n/2, n-1 for 18 <= n <= 24) |

`clib.py` generates codes with a prescribed hull (exact hull dimension; all rank tests use a proper echelon basis).

Results of `sd_check.py` for lengths 26 and 28 (103 and 261 classes): N = 0 mod 16 for all, minimum v2(N) = 7 (about 2 minutes in total).
