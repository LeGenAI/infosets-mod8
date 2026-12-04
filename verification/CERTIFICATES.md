# Comparator receipts

Each run is `run_linux_comparator.sh <tag>`; its logs are in `linux-comparator-<tag>/`. A statement is certified when
the Linux Comparator (Lean 4.29.0-rc6, Mathlib `1ea3462`, Lean default kernel replay) accepts the solution for it with
the listed axioms.

| run | suite | statements | result |
|---|---|---|---|
| **20261204-docfix** | standard (`propext`, `Quot.sound`, `Classical.choice`) | all 47 statements that use no cited theorem | **PASS** |
| **20261204-docfix** | cited (also `Cited.greene`, `Cited.spanningTrees`) | cor_1_5_i, cor_1_5_ii, cor_1_5_b0, cor_1_5_b1, cor_6_5_a, cor_6_5_b, cor_6_5_c | **PASS** |
| **20261203-full** | standard (`propext`, `Quot.sound`, `Classical.choice`) | all 47 statements that use no cited theorem | **PASS** |
| **20261203-full** | cited (also `Cited.greene`, `Cited.spanningTrees`) | cor_1_5_i, cor_1_5_ii, cor_1_5_b0, cor_1_5_b1, cor_6_5_a, cor_6_5_b, cor_6_5_c | **PASS** |

Run `20261204-docfix` (2026-12-04, 00:47 UTC) is the current certificate. It replays the same proofs as
`20261203-full`; four files of the closure differ from that run only in docstrings, where the equation numbers
were corrected to those of the paper (Greene's formula is (4), the congruence of Remark 3.2(1) is (6)):
`Cited.lean`, `Det.lean`, `InfoSetsMod8Challenge.lean`, `InfoSetsMod8Solution.lean`. The 24 files
(`linux-comparator-20261204-docfix/sources.sha256`) had the same hashes on the Linux host before and after the run
and in the local tree afterwards, and `#print axioms` gave the same result as below.

Run `20261203-full` (2026-12-03, 09:12 UTC): the 24 files of the closure of the challenge, solution and audit modules
(`linux-comparator-20261203-full/sources.sha256`) had the same hashes on the Linux host before and after the run and in
the local tree afterwards. `#print axioms` in the same run (`linux-run.log`, section `### axioms`): 47 statements
depend on `[propext, Classical.choice, Quot.sound]` only, the four parts of Corollary 1.5 also on
`InfoSetsMod8.Cited.greene`, and the three parts of Corollary 6.5 also on `InfoSetsMod8.Cited.spanningTrees`.

Definition nodes of `dag.json` count as certified with the run: they are the definitions the certified statements
are written in (`Defs.lean`, frozen).
