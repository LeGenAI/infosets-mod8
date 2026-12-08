# Comparator receipts

Each run is `run_linux_comparator.sh <tag>`; its logs are in `linux-comparator-<tag>/`. A statement is certified when
the Linux Comparator (Lean 4.29.0-rc6, Mathlib `1ea3462`, Lean default kernel replay) accepts the solution for it with
the listed axioms.

| run | suite | statements | result |
|---|---|---|---|
| **20261206-v8** | standard (`propext`, `Quot.sound`, `Classical.choice`) | all 54 statements (replay of `20261205-header`) | **PASS** |
| **20261205-header** | standard (`propext`, `Quot.sound`, `Classical.choice`) | all 54 statements | **PASS** |
| **20261205-greene** | standard (`propext`, `Quot.sound`, `Classical.choice`) | all 54 statements | **PASS** |
| **20261205-spanningtrees** | standard (`propext`, `Quot.sound`, `Classical.choice`) | all 50 statements that use no cited theorem (now including cor_6_5_a, cor_6_5_b, cor_6_5_c) | **PASS** |
| **20261205-spanningtrees** | cited (also `Cited.greene`) | cor_1_5_i, cor_1_5_ii, cor_1_5_b0, cor_1_5_b1 | **PASS** |
| **20261204-docfix** | standard (`propext`, `Quot.sound`, `Classical.choice`) | all 47 statements that use no cited theorem | **PASS** |
| **20261204-docfix** | cited (also `Cited.greene`, `Cited.spanningTrees`) | cor_1_5_i, cor_1_5_ii, cor_1_5_b0, cor_1_5_b1, cor_6_5_a, cor_6_5_b, cor_6_5_c | **PASS** |
| **20261203-full** | standard (`propext`, `Quot.sound`, `Classical.choice`) | all 47 statements that use no cited theorem | **PASS** |
| **20261203-full** | cited (also `Cited.greene`, `Cited.spanningTrees`) | cor_1_5_i, cor_1_5_ii, cor_1_5_b0, cor_1_5_b1, cor_6_5_a, cor_6_5_b, cor_6_5_c | **PASS** |

Run `20261205-header` (2026-12-04, 16:36 UTC; 2026-12-05 in Korea) is the current certificate. After a check of each
of the 54 statements against the paper (definitions, hypotheses, quantifiers and conventions; no statement differs
from the paper), the header comment of `InfoSetsMod8Challenge.lean` was completed: its list of what is not
formalised now matches Appendix A of the paper, and a new paragraph lists the sentences that are not stated
separately because they follow at once from the 54 statements, and notes that Greene's theorem and
`τ(Γ) = N(C(Γ))` are proved and used but are not among the statements. Only that comment changed: the statements,
the generated `InfoSetsMod8Solution.lean` and `InfoSetsMod8Audit.lean`, the suite and every proof file are as in
`20261205-greene`, and the 24 files of the closure (`linux-comparator-20261205-header/sources.sha256`) differ from
that run only in the hash of the challenge. They had the same hashes on the Linux host before and after the run and
in the local tree afterwards. `#print axioms`: all 54 statements depend on `[propext, Classical.choice, Quot.sound]`
only.

Run `20261206-v8` (2026-12-06, 04:42 UTC) replays `20261205-header` after the renumbering of the paper, which
changed no statement: the 24 files of the closure have the same hashes as in `20261205-header` (the two
`sources.sha256` are identical), they were unchanged on the Linux host and in the local tree afterwards, and the
Comparator result and the `#print axioms` output are the same.

Run `20261205-greene` (2026-12-04, 16:22 UTC; 2026-12-05 in Korea). The last named
axiom, `Cited.greene` (Greene's theorem at `(1, i)`, equation (4) of the paper), is proved as `Formal.greene` in the
new file `Greene.lean`, with the same statement; `Tutte.lean` imports `Greene.lean` in place of `Cited.lean`, and
`Cited.lean` and the cited suite `InfoSetsMod8Cited.json` are removed. The challenge `InfoSetsMod8Challenge.lean`
changes in two places only: its import line (`Defs` in place of `Cited`, which imported `Defs` and declared the
axioms) and the header sentence describing that import; the 54 statements are unchanged character for character
(`make_solution.py` checks this), and the generated `InfoSetsMod8Solution.lean` and `InfoSetsMod8Audit.lean` are
byte-for-byte unchanged. The single suite `InfoSetsMod8.json` lists all 54 statements with the standard axioms, and
the Comparator accepted the solution once. The 24 files of the closure
(`linux-comparator-20261205-greene/sources.sha256`: the 25 of the previous run without `Cited.lean` and
`InfoSetsMod8Cited.json`, with `Greene.lean`) had the same hashes on the Linux host before and after the run and in
the local tree afterwards. `#print axioms` in the same run: all 54 statements depend on
`[propext, Classical.choice, Quot.sound]` only.

Run `20261205-spanningtrees` (2026-12-04, 16:00 UTC; 2026-12-05 in Korea). The named
axiom `Cited.spanningTrees` (for a connected graph, the number of spanning trees equals the number of information
sets of the cut space) is removed from `Cited.lean` and proved as `Formal.numSpanningTrees_eq_N` in the new file
`SpanningTrees.lean`; `MacWilliams.lean` gains `cutSpace_dim_of_pos` (the dimension of the cut space for `v ≥ 1`,
from which `cutSpace_dim` now follows), and `Section6.lean` uses the theorem in place of the axiom. The challenge
`InfoSetsMod8Challenge.lean` and the generated `InfoSetsMod8Solution.lean` and `InfoSetsMod8Audit.lean` are
byte-for-byte unchanged; the suites moved the three parts of Corollary 6.5 from `InfoSetsMod8Cited.json` to
`InfoSetsMod8.json`, and the cited suite permits `Cited.greene` only. The 25 files of the closure
(`linux-comparator-20261205-spanningtrees/sources.sha256`, the 24 of the previous run and `SpanningTrees.lean`) had
the same hashes on the Linux host before and after the run and in the local tree afterwards. `#print axioms` in the
same run: 50 statements depend on `[propext, Classical.choice, Quot.sound]` only and the four parts of Corollary 1.5
also on `InfoSetsMod8.Cited.greene`; no statement depends on `Cited.spanningTrees`, which no longer exists.

Run `20261204-docfix` (2026-12-04, 00:47 UTC). It replays the same proofs as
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
