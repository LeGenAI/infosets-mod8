# Formal verification: the number of bases of a binary matroid modulo 8 in terms of invariants of its code

Lean 4 formalisation of the paper *The number of bases of a binary matroid modulo 8 in terms of invariants of its code*
(J.-H. Baek and J.-L. Kim): Theorem 1.1 and equation (2), Corollaries 5.1, 5.3, 5.6 and 6.1–6.5, Lemmas 2.1–2.4, 3.1–3.3
and 5.4, the formula $N(C) = T_M(1,1)$, the dimension of the cut space, and Remarks 2.5, 5.5(1), 7.1, 7.3 and 7.4
(54 statements). The names of the statements follow an earlier numbering of the paper; `../README.md` lists the names
that differ from the current numbers.

* Lean `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Mathlib v4.36.0; pinned in `lakefile.lean` and `lake-manifest.json`). This is the branch `lean-v4.36`; the certified sources are on `main`, with Lean `v4.29.0-rc6` (see [below](#branch-lean-v436)).
* `lake exe cache get && lake build` builds the default target, which contains no `sorry`.
* `lake env lean ComparatorChallenges/InfoSetsMod8Audit.lean` prints the axioms of every statement.

## Layout

| path | content |
|---|---|
| `CodingTheoryLib/research/InfoSetsMod8/Defs.lean` | definitions: codes over $\mathbb F_2$, information sets, the hull and the invariants of Theorem 1.1, the weight enumerator at $(1,i)$, the Tutte polynomial, cut spaces and spanning trees |
| `CodingTheoryLib/research/InfoSetsMod8/Greene.lean` | Greene's theorem at $(1,i)$: $W_C(1,i) = i^{n-k}(1-i)^k T_M(i,-i)$ |
| `CodingTheoryLib/research/InfoSetsMod8/SpanningTrees.lean` | the spanning trees of a connected graph are the information sets of its cut space |
| `CodingTheoryLib/research/InfoSetsMod8/*.lean` | the proofs, in namespace `InfoSetsMod8.Formal` |
| `ComparatorChallenges/InfoSetsMod8Challenge.lean` | the statements, written from the paper, with `sorry` (input of the Comparator) |
| `ComparatorChallenges/InfoSetsMod8Solution.lean` | the same statements, proved |
| `ComparatorChallenges/InfoSetsMod8.json` | the Comparator suite: all 54 statements, standard axioms only |
| `ComparatorChallenges/InfoSetsMod8Audit.lean` | `#print axioms` for every statement |

## Where the formal proofs take another route

* Remark 7.3, last clause (the right-hand side of (1) is unchanged under $C \mapsto C^\perp$): derived from Theorem 1.1
  for $C$ and $C^\perp$ and $N(C^\perp) = N(C)$, not by the direct computation of the remark.
* Corollary 6.4: derived from Corollary 5.1(a) through the orthonormal rows of $G$ directly, not through Lemma 2.3(a).
* Remark 5.5(1): in the formal statement of the congruence (9) the entries of $G$ are $0$ or $1$ and its rows are
  linearly independent modulo 2. The proof does not use the hypothesis on the entries.

## Comparator

The statements were checked with the Comparator (`lake env comparator ComparatorChallenges/InfoSetsMod8.json`), which
replays the proofs in the Lean kernel and checks that the proved statements coincide with the challenge statements and
use only the permitted axioms. Logs: `../verification/CERTIFICATES.md` and `../verification/linux-comparator-20261205-header/`. `SHA256SUMS` lists the hashes of the source files of this package. On `main` they are the hashes recorded before and
after the certified run (`sources.sha256` there). On this branch they are the hashes of the branch's files: they agree
with the certified run except for `Basic.lean` and `Brown.lean` (see below).

## Branch `lean-v4.36`

This branch builds the same 54 statements with Lean `v4.36.0` and Mathlib v4.36.0. Only two proof files differ from
`main`, and only inside proofs:

* `Basic.lean`, `dual_eq_orthogonal`: `LinearMap.BilinForm.IsOrtho` is removed from a `simp only` list.
* `Brown.lean`, `sum_code_add`: two `simp only` steps before a `rw` are removed.

The statements (`ComparatorChallenges/InfoSetsMod8Challenge.lean`) and the definitions (`Defs.lean`) are byte-identical
to `main`. On this branch `lake build` of the default target reports no `sorry`, and the audit prints
`propext`, `Classical.choice` and `Quot.sound` for all 54 statements. The Comparator runs above were made on `main`
with Lean `v4.29.0-rc6` and were not repeated for this branch.
