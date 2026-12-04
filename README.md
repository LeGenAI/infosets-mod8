# The number of information sets of a binary code modulo 8: formalisation and programs

Companion repository of the paper

> J.-H. Baek and J.-L. Kim, *The number of information sets of a binary code modulo 8*, manuscript, 2026.

For every binary linear code $C$, the paper determines modulo $8$ the number $N(C)$ of its information sets, that is,
the number of bases of its matroid, or $T_M(1,1)$. This repository contains the Lean 4 formalisation of its results,
the Comparator receipts that certify it, and the programs of its computer checks.

| folder | content | paper |
|---|---|---|
| `lean/` | Lean 4 formalisation (54 statements), Comparator challenge, solution and suites | Appendix A |
| `verification/` | Comparator receipts, dependency DAG of the formal proofs, numerical check of the two cited axioms | Appendix A, Figure 1 |
| `checks/` | programs of the computer checks and of the examples | Remark 6.8, Table 1, Examples 1.3 and 7.5, Section 7 |
| `figures/` | the figures below (`main_results.tex` is the source of the first) | Theorem 1.1, Table 1, Figure 1 |

## Main results

![Theorem 1.1, its cases by the dimension of the hull, and its main consequences](figures/main_results.png)

## Examples

Table 1 of the paper: $N$ counted by enumeration, and $N$ modulo $8$ from the count and from Theorem 1.1. Program:
`checks/examples.py`.

![Table 1: examples of Theorem 1.1](figures/table1.png)

## Dependencies among the formal proofs

Figure 1 of the paper. An arrow points from a box to a box whose formal proofs use one of its Lean statements, as read
off the proof terms (`verification/formal_dag.lean`); arrows implied by other arrows are omitted. The dashed boxes are
the two cited results that enter the formalisation as axioms, an asterisk marks a box whose formal proofs use one of
them, and the thick frame marks Theorem 1.1.

![Figure 1: dependencies among the formal proofs](figures/figure1_dag.png)

## Formal verification (`lean/`)

Lean `leanprover/lean4:v4.29.0-rc6`, Mathlib `1ea3462986d06c85c98fb18c10082274043405e4`. In `lean/`:

```
lake exe cache get
lake build
lake env lean ComparatorChallenges/InfoSetsMod8Audit.lean   # axioms of every statement
```

The statements are in `lean/ComparatorChallenges/InfoSetsMod8Challenge.lean`, written to follow the paper, with the
definitions of `lean/CodingTheoryLib/research/InfoSetsMod8/Defs.lean` (codes are subspaces of $\mathbb F_2^n$). They are
named after the paper's numbering: `thm_1_1` is Theorem 1.1, `cor_1_2_a` is Corollary 1.2(a), `rem_3_2_1` is Remark
3.2(1), and so on. All 54 were certified by the Lean Comparator (kernel replay; the proved statements coincide with
the challenge and use only permitted axioms), run `20261204-docfix`:

* 47 statements use only the standard axioms `propext`, `Classical.choice`, `Quot.sound`;
* 7 also use one cited theorem that is not in Mathlib, stated as a named axiom in `Cited.lean`: Greene's theorem
  (`Cited.greene`, for the four parts of Corollary 1.5) and the fact that the bases of the cycle matroid of a connected
  graph are its spanning trees (`Cited.spanningTrees`, for the three parts of Corollary 6.5). Both axioms, as stated,
  are checked numerically by `verification/check_cited_axioms.py`.

Not formalised: Example 1.3, Table 1 and Example 7.5 (computations; the programs in `checks/` are the record),
Proposition 6.7 (complexity), Remarks 3.2(2), 6.6, 6.8 and 7.2, the sentence on Berman's theorem in Corollary 6.5,
the closing questions of Section 7, and a few sentences inside the formalised remarks. See `lean/README.md` and
`verification/CERTIFICATES.md`.

## Computer checks (`checks/`)

Python 3 and a C compiler; see `checks/README.md`. Theorem 1.1 was checked for all 238,488,763 binary linear codes of
length at most 10 (`checks/exhaustive.c`, output `checks/exhaustive_n10.log`).

## Licence

Apache License 2.0 (`LICENSE`).
