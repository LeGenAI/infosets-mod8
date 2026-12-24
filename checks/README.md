# Computer checks and examples

Python 3 (`networkx` for `trees_mod8_check.py`) and a C compiler. Run each program from this folder, for example
`python3 -I examples.py`. `examples.py` calls `./ninfo` (`cc -O3 -o ninfo ninfo.c`).

| program | what it checks or computes | paper |
|---|---|---|
| `exhaustive.c` | Theorem 1.1 for every binary linear code of length $n \le 10$, enumerated by generator matrices in reduced echelon form: `cc -O3 -o exhaustive exhaustive.c && ./exhaustive 10` (output `exhaustive_n10.log`, about 20 minutes) | Remark 6.8 |
| `examples.py` | Greene's identity and Corollary 5.6 against the Tutte polynomial from its rank expansion, for all codes of length $\le 6$; the examples of Table 1 | Remark 6.8, Table 1 |
| `verify_mod8_proof.py`, `lemma_hull_check.py` | the lemmas of Section 3 on random codes of length $\le 11$ | Section 3, Remark 6.8 |
| `example_pairs.py` | the two pairs of codes with equal weight enumerators and different $N \bmod 8$ | Example 5.2 |
| `tutte_pair_rank2.py` | two binary matroids of rank 2 on 7 elements with the same $b$, $s$, $t$ of Corollary 5.6, with $T_M(i,-i) = -1$ and $1$, and with 11 and 15 bases; everything is computed from the definitions | the example after Corollary 5.6 |
| `trees_mod8_check.py` | Corollary 6.5 against the matrix-tree theorem, on all connected simple graphs with 2 to 7 vertices and on random multigraphs with loops (`python3 -I trees_mod8_check.py 20000 20261204 12`) | Corollary 6.5 |
| `sharpness.py` | the residues of $N \bmod 8$ that occur for each hull dimension, over all codes of length $\le 7$ | Remark 7.2 |
| `duality_check.py` | the invariants of $C^\perp$ in terms of those of $C$ | Remark 7.3 |
| `mobius_check.py` | the Möbius formula for $N(C)$ over the subcodes of $C$ | Remark 7.4 |
| `mod16_pair.py` | two LCD $[14,6]$ codes whose values of $N$ differ modulo 16 | Example 7.5 |
| `ternary_pair.py` | two ternary LCD $[7,3]$ codes with the same weight distribution and $N = 19$, $N = 16$ | Section 7 |
| `mod16/` | Corollary 6.2 on self-dual codes, and the closing questions on $N$ modulo 16 (see `mod16/README.md`) | Corollary 6.2, Section 7 |
| `ninfo.c`, `lib2.py` | counter of information sets; helpers | |
