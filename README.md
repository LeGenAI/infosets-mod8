# The number of bases of a binary matroid modulo 8 in terms of invariants of its code: formalisation and programs

Companion repository of the paper

> J.-H. Baek and J.-L. Kim, *The number of bases of a binary matroid modulo 8 in terms of invariants of its code*, manuscript,
> 2026.

The paper determines the number of bases of a binary matroid modulo $8$ in terms of invariants of its code, the row
space of a binary matrix that represents it. For a binary linear code $C$, the bases of its matroid $M$ are the
information sets of $C$, and their number is $N(C) = T_M(1,1)$. This repository contains the Lean 4 formalisation of
the results, the logs of the Comparator runs that check it, and the programs of the computer checks.

| folder | content | paper |
|---|---|---|
| `lean/` | Lean 4 formalisation (54 statements), Comparator challenge, solution and suites | Appendix A |
| `verification/` | logs of the Comparator runs, dependency DAG of the formal proofs | Appendix A |
| `checks/` | programs of the computer checks and of the examples | Remark 6.8, Table 1, Examples 5.2 and 7.5, Section 7 |
| `figures/` | the figures below (`main_results.tex` is the source of the first) | Theorem 1.1, Table 1, Appendix A |

## Main results

![Theorem 1.1, its cases by the dimension of the hull, and its main consequences](figures/main_results.png)

## Examples

Table 1 of the paper: $N$ counted by enumeration, the integer $F$ on the right-hand side of Theorem 1.1 (with
$\gamma \in \{0,1,2,3\}$), and $N - F$, which is divisible by $8$ in every row. Theorem 1.1 determines $N$ only
modulo $8$: $F$ is not an approximation to $N$, and the two are equal only for the cut space of $C_6$. Program:
`checks/examples.py`.

![Table 1: examples of Theorem 1.1](figures/table1.png)

## Dependencies among the formal proofs

The boxes are the formalised results of the paper and two auxiliary theorems. An arrow points from a box to a box
whose formal proofs use one of its Lean statements, as read off the proof terms (`verification/formal_dag.lean`).
Arrows implied by other arrows are omitted, and the thick frame marks Theorem 1.1.

The colour of a box gives the section of the paper in which its results are stated: green for Theorem 1.1, grey-blue
for Section 2, orange for Section 3, blue for Section 5, purple for Section 6 and olive for Section 7. A box that names
both a section and a corollary has the colour of the corollary.

The two grey boxes are cited results that the formalisation proves as auxiliary theorems. They are not among the 54
statements. The first is Greene's theorem, which Corollary 5.6 uses
(`lean/CodingTheoryLib/research/InfoSetsMod8/Greene.lean`). The second is the identity
$\tau(\Gamma) = N(\mathcal C(\Gamma))$, that is, the bases of the cycle matroid of a connected graph are its spanning
trees, which Corollary 6.5 uses (`lean/CodingTheoryLib/research/InfoSetsMod8/SpanningTrees.lean`).

![Dependencies among the formal proofs: the formalised results of the paper and the two auxiliary theorems](figures/figureA1_dag.png)

## Formal verification (`lean/`)

Lean `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Mathlib v4.36.0) on this branch
(`lean-v4.36`); the certified sources on `main` use Lean `v4.29.0-rc6` and Mathlib `1ea3462` (see
[`lean/README.md`](lean/README.md#branch-lean-v436)). In `lean/`:

```
lake exe cache get
lake build
lake env lean ComparatorChallenges/InfoSetsMod8Audit.lean   # axioms of every statement
```

The statements are in `lean/ComparatorChallenges/InfoSetsMod8Challenge.lean`, written to follow the paper, with the
definitions of `lean/CodingTheoryLib/research/InfoSetsMod8/Defs.lean` (codes are subspaces of $\mathbb F_2^n$). Their
names and docstrings follow an earlier numbering of the paper: `thm_1_1` is Theorem 1.1, `lem_2_2_a` is Lemma 2.2(a),
`cor_6_5_a` is Corollary 6.5(a), and so on. Some results have since moved to other sections, with unchanged statements;
for these the names and the paper numbers differ as follows.

| Lean names | paper |
|---|---|
| `cor_1_2_a`, ..., `cor_1_2_e` | Corollary 5.1(a)–(e) |
| `cor_1_4_i`, `cor_1_4_ii`, `cor_1_4_iii` | Corollary 5.3(i)–(iii) |
| `cor_1_5_i`, `cor_1_5_ii`, `cor_1_5_b0`, `cor_1_5_b1` | Corollary 5.6 |
| `lem_3_1` | Lemma 5.4 |
| `rem_3_2_1` | Remark 5.5(1), equation (9) |
| `lem_4_1_pre`, `lem_4_1_count`, `lem_4_1_a`, `lem_4_1_b`, `lem_4_1_c` | Lemma 3.1 |
| `lem_4_2`, `lem_4_3` | Lemmas 3.2 and 3.3 |

The paper numbers in `verification/CERTIFICATES.md` are those of the same earlier numbering. All 54 statements were
checked by the Lean Comparator in run `20261205-header`: the proofs are replayed in the Lean kernel, the proved statements
coincide with the challenge, and all 54 use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
The verification report, with the runs, the axioms and links to the lines of the logs, is
[`verification/README.md`](verification/README.md).

Two cited results that are not in Mathlib are proved along the way and are not among the 54 statements: Greene's
theorem at $(1,i)$, $W_C(1,i) = i^{n-k}(1-i)^k T_M(i,-i)$, used for Corollary 5.6 (`Greene.lean`), and the fact that
the bases of the cycle matroid of a connected graph are its spanning trees, used for Corollary 6.5
(`SpanningTrees.lean`). Before runs `20261205-greene` and `20261205-spanningtrees` they entered as named axioms; see
`verification/CERTIFICATES.md`.

Not formalised: Example 5.2, Table 1, Example 7.5 and the numerical examples in the text (computations; the programs
in `checks/` are the record), Proposition 6.7 (complexity), Remarks 5.5(2), 6.6, 6.8 and 7.2, the discussion of the
conjectures of Las Vergnas in Section 1, the paragraphs on the congruences of van der Blij and Ledermann, the sentence
on Berman's theorem in Corollary 6.5, the closing questions of Section 7, and a few sentences inside the formalised
remarks. See `lean/README.md` and `verification/CERTIFICATES.md`.

## Computer checks (`checks/`)

Python 3 and a C compiler; see `checks/README.md`. Theorem 1.1 was checked for all 238,488,763 binary linear codes of
length at most 10 (`checks/exhaustive.c`, output `checks/exhaustive_n10.log`). The computations on $N$ modulo 16
after Question 7.7, with the generator matrices of the codes found there, are in `checks/mod16/`.

## Licence

Apache License 2.0 (`LICENSE`).
