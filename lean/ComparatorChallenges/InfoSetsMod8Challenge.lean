import CodingTheoryLib.research.InfoSetsMod8.Defs

/-!
# The number of information sets of a binary code modulo 8: Comparator challenge

Every numbered theorem, lemma and corollary of `papers/infosets_mod8/paper.tex` that makes a mathematical
statement, and the mathematical claims of Remarks 2.5, 3.2(1), 7.1, 7.3 and 7.4, stated with the definitions of
`Defs.lean`. This file imports only the definitions (no proofs). The node names follow
`papers/infosets_mod8/verification/dag.json`.

Notation as in the paper: `k = dim C`, `h = dim (hull C)`, `s = sInv C = |B(C)|`, `t = tInv C r` for a
characteristic vector `r`, `ε = eps C`. A Brown invariant is an integer `β` with `W_C(1,i) = 2^{(k+h)/2} e^{πiβ/4}`
(`IsBrown C β`), and `γ = gammaOf C β = (k - h - β)/2`. The matroid `M(C)` of Corollary 1.5 is given by the code
`C`: its rank is `rk C univ`, its bicycle space is `hull C` (Section 2.4), `B = hullSupp C` and `U = tripU C`.

Not formalised: Example 1.3, Table 1 and Example 7.5, and the numerical examples in the text (the Hamming `[7,4]`
and extended Golay codes in Section 1, the codes after Corollaries 6.1, 6.2 and 6.3); these are computations, and the
programs in `papers/infosets_mod8/checks` are the record. Also not formalised: Proposition 6.7 (complexity),
Remarks 3.2(2), 6.6, 6.8 and 7.2, the discussion of the conjectures of Las Vergnas in Section 1, the paragraphs on
the congruences of van der Blij (after Lemma 2.4; its LCD case is in `lem_2_3_c`) and of Ledermann (after the proof
of Corollary 1.4), the sentence on Berman's theorem in Corollary 6.5 (a cited result for graphs), and the closing
questions. Within the remarks that are formalised, the following sentences are not: the totally unimodular case in
Remark 3.2(1); the sentences of Remark 7.1 on regular matroids, on graphs with `b = 3` and on the Hamming `[7,4]`
code; the explicit difference formula in Remark 7.3 (only its conclusion, the duality invariance of the right-hand
side, is stated); Jurrius's equivalence and the sentence on the term `d = 2` in Remark 7.4; the square case of
Corollary 6.4; and the identification of `β` with Brown's invariant of the `Z/4`-valued form in Section 1
(`IsBrown` is the defining property used throughout the paper).

Not stated separately, because they follow at once from statements of this file: the facts (3) and the product
formula for orthogonal sums in Section 2; the congruences for `γ` and `β = 4 Arf(Q)` in Lemma 2.3 (from the values
of `W_C(1,i)` stated there); in Remark 2.5, the description of the third class (from `rem_2_5_0`), the example
`⟨e_1⟩` (from `rem_2_5_3`) and the LCD case (from `rem_2_5_1` and `lem_2_2_c`); and the sentence after
Corollary 6.3 that `N(C)` modulo `8` determines `Arf(C)`. Greene's theorem (equation (4)) and the identity
`τ(Γ) = N(C(Γ))` of Section 6.4 are proved in `Greene.lean` and `SpanningTrees.lean` and used in the proofs of
Corollaries 1.5 and 6.5 respectively, but they are not statements of this file. The cycle space of a graph (the
edge sets of even subgraphs, Corollary 6.5(a)) is `dual (cutSpace ends)`, as in Section 6.4.
-/

namespace InfoSetsMod8

open Finset

variable {n : ℕ}

/-! ## Section 1 -/

/-- Theorem 1.1. -/
theorem thm_1_1 (C : Code n) (r : Word n) (hr : IsCharVec C r) (β : ℤ)
    (hβ : DoublyEven (hull C) → IsBrown C β) :
    (N C : ℤ) ≡ mainRHS C r β [ZMOD 8] := by
  sorry

open scoped Classical in
/-- Equation (2), the form of Theorem 1.1 with the sum over the characteristic vectors. -/
theorem thm_1_1_sum (C : Code n) (β : ℤ) (hβ : DoublyEven (hull C) → IsBrown C β) :
    (N C : ℤ) ≡ 2 ^ dim (hull C) * (1 + (dim C : ℤ)) - (∑ r ∈ univ.filter (IsCharVec C), (wt r : ℤ))
      + 4 * eps C * binom (gammaOf C β + 1) (2 - (dim (hull C) : ℤ)) [ZMOD 8] := by
  sorry

/-- The sentences after Theorem 1.1: for `m ≤ 2` the residue of `4 C(x, m)` modulo `8` depends only on `x` modulo
`4`, and the last term of (1) vanishes when `h ≥ 3`. -/
theorem thm_1_1_welldef :
    (∀ x y m : ℤ, m ≤ 2 → x ≡ y [ZMOD 4] → 4 * binom x m ≡ 4 * binom y m [ZMOD 8]) ∧
      ∀ x m : ℤ, m < 0 → binom x m = 0 := by
  sorry

/-- Corollary 1.2(a). -/
theorem cor_1_2_a (C : Code n) (hC : IsLCD C) (u : Word n) (hu : IsCharVec C u) (β : ℤ)
    (hβ : IsBrown C β) :
    (N C : ℤ) ≡ 1 + (dim C : ℤ) - (wt u : ℤ) + 2 * gammaOf C β * (gammaOf C β + 1) [ZMOD 8] := by
  sorry

/-- Corollary 1.2(b). -/
theorem cor_1_2_b (C : Code n) (w : Word n) (hw : w ≠ 0) (hH : hull C = Submodule.span (ZMod 2) {w})
    (r : Word n) (hr : IsCharVec C r) (β : ℤ) (hβ : DoublyEven (hull C) → IsBrown C β) :
    (N C : ℤ) ≡ 2 * (1 + (dim C : ℤ) - (tInv C r : ℤ)) - (wt w : ℤ) + 4 * eps C * (gammaOf C β + 1) [ZMOD 8] := by
  sorry

/-- Corollary 1.2(c). -/
theorem cor_1_2_c (C : Code n) (hh : dim (hull C) = 2) (r : Word n) (hr : IsCharVec C r) :
    (N C : ℤ) ≡ 4 * (1 + (dim C : ℤ) + (tInv C r : ℤ) + eps C) - 2 * (sInv C : ℤ) [ZMOD 8] := by
  sorry

/-- Corollary 1.2(d). -/
theorem cor_1_2_d (C : Code n) (hh : dim (hull C) = 3) : (N C : ℤ) ≡ 4 * (sInv C : ℤ) [ZMOD 8] := by
  sorry

/-- Corollary 1.2(e). -/
theorem cor_1_2_e (C : Code n) (hh : 4 ≤ dim (hull C)) : (N C : ℤ) ≡ 0 [ZMOD 8] := by
  sorry

/-- Corollary 1.4(i). -/
theorem cor_1_4_i (C : Code n) (hh : 2 ≤ dim (hull C)) : (N C : ℤ) ≡ 0 [ZMOD 4] := by
  sorry

/-- Corollary 1.4(ii). -/
theorem cor_1_4_ii (C : Code n) (w : Word n) (hw : w ≠ 0) (hH : hull C = Submodule.span (ZMod 2) {w}) :
    (N C : ℤ) ≡ (wt w : ℤ) [ZMOD 4] := by
  sorry

/-- Corollary 1.4(iii). -/
theorem cor_1_4_iii (C : Code n) (hC : IsLCD C) (u : Word n) (hu : IsCharVec C u) :
    (N C : ℤ) ≡ 1 + (dim C : ℤ) - (wt u : ℤ) [ZMOD 4] ∧
      ∀ β : ℤ, IsBrown C β → (N C : ℤ) ≡ 1 + (dim C : ℤ) - β [ZMOD 4] := by
  sorry

/-- Section 2.4: `N(C) = T_M(1,1)`. -/
theorem tutte_one_one (C : Code n) : tutte C (1 : ℤ) 1 = N C := by
  sorry

/-- Corollary 1.5(i). -/
theorem cor_1_5_i (C : Code n) (h0 : tutte C Complex.I (-Complex.I) = 0) :
    tutte C (1 : ℤ) 1 ≡ 2 ^ dim (hull C) * (1 + (rk C univ : ℤ) - (tripU C).card)
        - (if dim (hull C) = 0 then 0 else 2 ^ (dim (hull C) - 1) * ((hullSupp C).card : ℤ)) [ZMOD 8] := by
  sorry

/-- Corollary 1.5(ii). -/
theorem cor_1_5_ii (C : Code n) (h0 : tutte C Complex.I (-Complex.I) ≠ 0) :
    (∃ θ : ℤ, θ ≡ dim (hull C) [ZMOD 2] ∧ tutte C Complex.I (-Complex.I)
        = (Real.sqrt 2 : ℂ) ^ dim (hull C) * Complex.exp ((Real.pi : ℂ) * Complex.I * (θ : ℂ) / 4)) ∧
    ∀ θ : ℤ, tutte C Complex.I (-Complex.I)
        = (Real.sqrt 2 : ℂ) ^ dim (hull C) * Complex.exp ((Real.pi : ℂ) * Complex.I * (θ : ℂ) / 4) →
      tutte C (1 : ℤ) 1 ≡ 2 ^ dim (hull C) * (1 + (rk C univ : ℤ) - (tripU C).card)
        - (if dim (hull C) = 0 then 0 else 2 ^ (dim (hull C) - 1) * ((hullSupp C).card : ℤ))
        + 4 * binom (2 * (rk C univ : ℤ) - (n : ℤ) - ((dim (hull C) : ℤ) + θ) / 2 + 1) (2 - (dim (hull C) : ℤ))
        [ZMOD 8] := by
  sorry

/-- Corollary 1.5, the case `b = 0`. -/
theorem cor_1_5_b0 (C : Code n) (hb : dim (hull C) = 0) :
    (∃ ν : ℕ, tutte C Complex.I (-Complex.I) = Complex.I ^ ν) ∧
    ∀ ν : ℕ, tutte C Complex.I (-Complex.I) = Complex.I ^ ν →
      tutte C (1 : ℤ) 1 ≡ 1 + 2 * ((n : ℤ) + ν) [ZMOD 4] := by
  sorry

/-- Corollary 1.5, the case `b = 1`. -/
theorem cor_1_5_b1 (C : Code n) (hb : dim (hull C) = 1) :
    (tutte C Complex.I (-Complex.I) = 0 → tutte C (1 : ℤ) 1 ≡ 2 [ZMOD 4]) ∧
    (tutte C Complex.I (-Complex.I) ≠ 0 → tutte C (1 : ℤ) 1 ≡ 0 [ZMOD 4]) := by
  sorry

/-! ## Section 2 -/

/-- Lemma 2.1(i). -/
theorem lem_2_1_i (C : Code (n + 1)) (j : Fin (n + 1)) (hj : ∀ c ∈ C, c j = 0) :
    N C = N (puncture C j) ∧ puncture C j = shorten C j := by
  sorry

/-- Lemma 2.1(ii). -/
theorem lem_2_1_ii (C : Code (n + 1)) (j : Fin (n + 1)) (hj : (Pi.single j 1 : Word (n + 1)) ∈ C) :
    N C = N (shorten C j) := by
  sorry

/-- Lemma 2.1(iii). -/
theorem lem_2_1_iii (C : Code (n + 1)) (j : Fin (n + 1)) (h0 : ∃ c ∈ C, c j ≠ 0)
    (h1 : (Pi.single j 1 : Word (n + 1)) ∉ C) :
    dim (puncture C j) = dim C ∧ dim (shorten C j) + 1 = dim C ∧
      N C = N (puncture C j) + N (shorten C j) := by
  sorry

/-- Lemma 2.2(a): `R(C)` is a coset of the hull in `C`. -/
theorem lem_2_2_a (C : Code n) :
    (∃ r, IsCharVec C r) ∧ (∀ r, IsCharVec C r → r ∈ C) ∧
      ∀ r r', IsCharVec C r → (IsCharVec C r' ↔ r' - r ∈ hull C) := by
  sorry

open scoped Classical in
/-- Lemma 2.2(b). -/
theorem lem_2_2_b (C : Code n) :
    (∀ r r', IsCharVec C r → IsCharVec C r' → supp r \ hullSupp C = supp r' \ hullSupp C) ∧
    ∀ r₀, IsCharVec C r₀ → 1 ≤ dim (hull C) →
      ∑ r ∈ univ.filter (IsCharVec C), wt r
        = 2 ^ (dim (hull C) - 1) * sInv C + 2 ^ dim (hull C) * tInv C r₀ := by
  sorry

/-- Lemma 2.2(c), with the sentence of Section 1 that an LCD code has a single characteristic vector `u_C`. -/
theorem lem_2_2_c (C : Code n) (hC : IsLCD C) :
    IsCompl C (dual C) ∧ (∃! u, IsCharVec C u) ∧
      (∀ u, IsCharVec C u ↔ (u ∈ C ∧ (1 : Word n) - u ∈ dual C)) ∧
      ∀ u, IsCharVec C u → ∀ x ∈ C, ∀ y ∈ dual C,
        ((Disjoint (supp x) (supp y) ∧ supp x ∪ supp y = univ) ↔ (x = u ∧ y = (1 : Word n) - u)) := by
  sorry

/-- Lemma 2.2(d). -/
theorem lem_2_2_d (C : Code n) (hC : IsLCD C) (j : Fin n) :
    (∃! z : Word n, z ∈ C ∧ ∀ c ∈ C, dot z c = c j) ∧
    ∀ z : Word n, z ∈ C → (∀ c ∈ C, dot z c = c j) → z j = dot z z := by
  sorry

open scoped Classical in
/-- Lemma 2.3(a); `a` is the number of `g_l` of weight `≡ 3 (mod 4)`, so `β = k - 2a`. -/
theorem lem_2_3_a (C : Code n) (hC : IsLCD C) (hodd : ∃ x ∈ C, wt x % 2 = 1) :
    (∃ g : Fin (dim C) → Word n, (∀ l, g l ∈ C) ∧ Submodule.span (ZMod 2) (Set.range g) = C ∧
        ∀ l m, dot (g l) (g m) = if l = m then 1 else 0) ∧
    ∀ g : Fin (dim C) → Word n, (∀ l, g l ∈ C) → Submodule.span (ZMod 2) (Set.range g) = C →
      (∀ l m, dot (g l) (g m) = if l = m then 1 else 0) →
      IsCharVec C (∑ l, g l) ∧
      W C = ∏ l, (1 + Complex.I ^ wt (g l)) ∧
      W C = (Real.sqrt 2 : ℂ) ^ dim C * Complex.exp ((Real.pi : ℂ) * Complex.I
          * (((dim C : ℤ) - 2 * ((univ.filter fun l => wt (g l) % 4 = 3).card : ℤ) : ℤ) : ℂ) / 4) ∧
      (wt (∑ l, g l) : ℤ) ≡ dim C + 2 * ((univ.filter fun l => wt (g l) % 4 = 3).card : ℤ) [ZMOD 4] := by
  sorry

/-- Lemma 2.3(b); `β = 4 Arf(Q)`. -/
theorem lem_2_3_b (C : Code n) (hC : IsLCD C) (heven : ∀ c ∈ C, wt c % 2 = 0) :
    IsCharVec C 0 ∧ Even (dim C) ∧ W C = (-1) ^ arf C * 2 ^ (dim C / 2) := by
  sorry

/-- Lemma 2.3, last sentence. -/
theorem lem_2_3_c (C : Code n) (hC : IsLCD C) (u : Word n) (hu : IsCharVec C u) (β : ℤ) (hβ : IsBrown C β) :
    β ≡ dim C [ZMOD 2] ∧ (wt u : ℤ) ≡ dim C [ZMOD 2] ∧ (wt u : ℤ) ≡ β [ZMOD 4] := by
  sorry

/-- Lemma 2.4. -/
theorem lem_2_4 (C C' : Code n) (hle : C' ≤ C) (hdis : C' ⊓ hull C = ⊥) (hsup : C' ⊔ hull C = C) :
    IsLCD C' ∧ dim C' + dim (hull C) = dim C ∧ (∀ r, IsCharVec C' r → IsCharVec C r) ∧
      W C = W C' * W (hull C) ∧
      (DoublyEven (hull C) → W (hull C) = 2 ^ dim (hull C)) ∧ (¬ DoublyEven (hull C) → W (hull C) = 0) ∧
      (DoublyEven (hull C) → ∀ β : ℤ, IsBrown C β ↔ IsBrown C' β) := by
  sorry

/-- Lemma 2.4, the consequences stated after it and in Section 1: `W_C(1,i) = 0` if `ε = 0`; if `ε = 1`, a Brown
invariant exists, it is determined modulo `8`, and `β ≡ k - h (mod 2)`; `wt(r) ≡ k - h (mod 2)` for every
characteristic vector. -/
theorem lem_2_4_beta (C : Code n) :
    (¬ DoublyEven (hull C) → W C = 0) ∧ (DoublyEven (hull C) → ∃ β : ℤ, IsBrown C β) ∧
      (∀ β : ℤ, IsBrown C β → DoublyEven (hull C) ∧ β ≡ dim C - dim (hull C) [ZMOD 2] ∧
        ∀ β' : ℤ, IsBrown C β' ↔ β' ≡ β [ZMOD 8]) ∧
      ∀ r, IsCharVec C r → (wt r : ℤ) ≡ dim C - dim (hull C) [ZMOD 2] := by
  sorry

/-- Remark 2.5: for `j ∉ B(C)`, `e_j = x + y` with `x ∈ C`, `y ∈ C^⊥`; for every such decomposition `wt(x)` is
odd iff `r_j = 1`, and iff `x_j = 1`. -/
theorem rem_2_5_0 (C : Code n) (j : Fin n) (hj : j ∉ hullSupp C) :
    (∃ x ∈ C, ∃ y ∈ dual C, (Pi.single j 1 : Word n) = x + y) ∧
    ∀ x ∈ C, ∀ y ∈ dual C, (Pi.single j 1 : Word n) = x + y → ∀ r, IsCharVec C r →
      (wt x % 2 = 1 ↔ r j = 1) ∧ (wt x % 2 = 1 ↔ x j = 1) := by
  sorry

/-- Remark 2.5: `U(C) = supp(r) \ B(C)`, so `t = |U(C)|`. -/
theorem rem_2_5_1 (C : Code n) (r : Word n) (hr : IsCharVec C r) :
    tripU C = supp r \ hullSupp C := by
  sorry

/-- Remark 2.5: a coordinate `j ∉ B(C)` that is neither identically zero nor a coloop lies in `U(C)` iff puncturing
at `j` increases the dimension of the hull, and in the third class iff shortening does. -/
theorem rem_2_5_2 (C : Code (n + 1)) (j : Fin (n + 1)) (hB : j ∉ hullSupp C) (h0 : ∃ c ∈ C, c j ≠ 0)
    (h1 : (Pi.single j 1 : Word (n + 1)) ∉ C) :
    (j ∈ tripU C ↔ dim (hull C) < dim (hull (puncture C j))) ∧
      (j ∉ tripU C ↔ dim (hull C) < dim (hull (shorten C j))) := by
  sorry

/-- Remark 2.5: removing a loop or a coloop does not change the dimension of the hull; a coloop lies in `U(C)` and
a loop in the third class; the two classes outside `B(C)` are exchanged by duality. -/
theorem rem_2_5_3 (C : Code (n + 1)) :
    (∀ j, (Pi.single j 1 : Word (n + 1)) ∈ C → j ∈ tripU C ∧
        dim (hull (puncture C j)) = dim (hull C) ∧ dim (hull (shorten C j)) = dim (hull C)) ∧
      (∀ j, (∀ c ∈ C, c j = 0) → j ∉ hullSupp C ∧ j ∉ tripU C ∧
        dim (hull (puncture C j)) = dim (hull C) ∧ dim (hull (shorten C j)) = dim (hull C)) ∧
      hullSupp (dual C) = hullSupp C ∧ tripU (dual C) = (univ \ hullSupp C) \ tripU C := by
  sorry

/-! ## Section 3 -/

/-- Lemma 3.1. -/
theorem lem_3_1 {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (hsym : A.IsSymm) (hdiag : ∀ l, A l l % 2 = 1)
    (hoff : ∀ l m, l ≠ m → A l m % 2 = 0) :
    A.det ≡ (∏ l, A l l) - 2 * (∑ l, ∑ m, (if l < m then A l m else 0)) [ZMOD 8] ∧
      A.det ≡ (∏ l, A l l) + A.trace - (∑ l, ∑ m, A l m) [ZMOD 8] := by
  sorry

/-- Remark 3.2(1), equation (6), for a `0/1` generator matrix `G`. -/
theorem rem_3_2_1 {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) (h01 : ∀ l j, G l j = 0 ∨ G l j = 1)
    (hind : dim (rowCode G) = k) :
    (G * G.transpose).det ≡ N (rowCode G) + 4 * numDetTwo G [ZMOD 8] := by
  sorry

/-! ## Section 4 -/

/-- Lemma 4.1, first part. -/
theorem lem_4_1_pre (C : Code (n + 1)) (j : Fin (n + 1)) (w : Word (n + 1)) (hw : w ∈ hull C)
    (hwj : w j = 1) :
    (Pi.single j 1 : Word (n + 1)) ∉ C ∧ (∃ c ∈ C, c j ≠ 0) ∧
      (C ⊓ zeroAt j) ⊔ Submodule.span (ZMod 2) {w} = C ∧
      (C ⊓ zeroAt j) ⊓ Submodule.span (ZMod 2) {w} = ⊥ ∧
      dim (hull C ⊓ zeroAt j) + 1 = dim (hull C) := by
  sorry

open scoped Classical in
/-- Lemma 4.1, first part: `|R^0| = |R^1| = 2^{h-1}`. -/
theorem lem_4_1_count (C : Code (n + 1)) (j : Fin (n + 1)) (w : Word (n + 1)) (hw : w ∈ hull C)
    (hwj : w j = 1) :
    (univ.filter fun r => IsCharVec C r ∧ r j = 0).card = 2 ^ (dim (hull C) - 1) ∧
      (univ.filter fun r => IsCharVec C r ∧ r j = 1).card = 2 ^ (dim (hull C) - 1) := by
  sorry

/-- Lemma 4.1(a). -/
theorem lem_4_1_a (C : Code (n + 1)) (j : Fin (n + 1)) (w : Word (n + 1)) (hw : w ∈ hull C)
    (hwj : w j = 1) :
    dim (shorten C j) + 1 = dim C ∧ hull (shorten C j) = (hull C ⊓ zeroAt j).map (delLin j) ∧
      ∀ r', IsCharVec (shorten C j) r' ↔ ∃ r, IsCharVec C r ∧ r j = 0 ∧ del j r = r' := by
  sorry

/-- Lemma 4.1(b). -/
theorem lem_4_1_b (C : Code (n + 1)) (j : Fin (n + 1)) (w : Word (n + 1)) (hw : w ∈ hull C)
    (hwj : w j = 1) :
    dim (puncture C j) = dim C ∧ hull (puncture C j) = (hull C ⊓ zeroAt j).map (delLin j) ∧
      ∀ r', IsCharVec (puncture C j) r' ↔ ∃ r, IsCharVec C r ∧ r j = 1 ∧ del j r = r' := by
  sorry

/-- Lemma 4.1(c). -/
theorem lem_4_1_c (C : Code (n + 1)) (j : Fin (n + 1)) (w : Word (n + 1)) (hw : w ∈ hull C)
    (hwj : w j = 1) :
    W (shorten C j) = W (C ⊓ zeroAt j) ∧ W C = (1 + Complex.I ^ wt w) * W (C ⊓ zeroAt j) ∧
      W (puncture C j) = (1 + Complex.I ^ (wt w - 1)) * W (C ⊓ zeroAt j) := by
  sorry

/-- Lemma 4.2; `ρ = wt(z) mod 4`. -/
theorem lem_4_2 (C : Code (n + 1)) (hC : IsLCD C) (u : Word (n + 1)) (hu : IsCharVec C u) (j : Fin (n + 1))
    (huj : u j = 1) (hej : (Pi.single j 1 : Word (n + 1)) ∉ C) (z : Word (n + 1)) (hzC : z ∈ C)
    (hz : ∀ c ∈ C, dot z c = c j) :
    wt z % 2 = 1 ∧ z j = 1 ∧ (supp u ∩ supp z).card % 2 = 1 ∧
      (IsLCD (shorten C j) ∧ dim (shorten C j) + 1 = dim C ∧
        (∀ r', IsCharVec (shorten C j) r' ↔ r' = del j (u + z)) ∧ wt (del j (u + z)) = wt (u + z) ∧
        ∀ β : ℤ, IsBrown C β → IsBrown (shorten C j) (β + ((wt z % 4 : ℕ) : ℤ) - 2)) ∧
      (dim (puncture C j) = dim C ∧ hull (puncture C j) = Submodule.span (ZMod 2) {del j z} ∧
        wt (del j z) + 1 = wt z ∧
        (∀ r', IsCharVec (puncture C j) r' ↔ r' = del j u ∨ r' = del j (u + z)) ∧
        (wt z % 4 = 1 → ∀ β : ℤ, IsBrown C β → W (puncture C j)
          = (Real.sqrt 2 : ℂ) ^ (dim C + 1) * Complex.exp ((Real.pi : ℂ) * Complex.I * ((β - 1 : ℤ) : ℂ) / 4)))
    := by
  sorry

/-- Lemma 4.3; `κ = wt(z)/2 mod 2`. -/
theorem lem_4_3 (C : Code (n + 1)) (hC : IsLCD C) (heven : ∀ c ∈ C, wt c % 2 = 0) (j : Fin (n + 1))
    (hj : ∃ c ∈ C, c j ≠ 0) (z : Word (n + 1)) (hzC : z ∈ C) (hz : ∀ c ∈ C, dot z c = c j) :
    z j = 0 ∧
      (IsLCD (puncture C j) ∧ dim (puncture C j) = dim C ∧
        (∀ r', IsCharVec (puncture C j) r' ↔ r' = del j z) ∧ wt (del j z) = wt z ∧
        ∀ β : ℤ, IsBrown C β → IsBrown (puncture C j) (β - 2 * ((wt z / 2 % 2 : ℕ) : ℤ))) ∧
      (dim (shorten C j) + 1 = dim C ∧ hull (shorten C j) = Submodule.span (ZMod 2) {del j z} ∧
        wt (del j z) = wt z ∧ (∀ r', IsCharVec (shorten C j) r' ↔ r' = 0 ∨ r' = del j z) ∧
        (wt z / 2 % 2 = 0 → ∀ β : ℤ, IsBrown C β → W (shorten C j)
          = (Real.sqrt 2 : ℂ) ^ dim C * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4))) := by
  sorry

/-! ## Section 6 -/

open scoped Classical in
/-- Corollary 6.1; `s = |supp(C)|`, `ε = 1` iff `C` is doubly-even. -/
theorem cor_6_1 (C : Code n) (hso : C ≤ dual C) :
    (dim C = 2 → (N C : ℤ) ≡ 4 * (1 + (if DoublyEven C then 1 else 0)) - 2 * ((codeSupp C).card : ℤ) [ZMOD 8]) ∧
      (dim C = 3 → (N C : ℤ) ≡ 4 * ((codeSupp C).card : ℤ) [ZMOD 8]) ∧
      (4 ≤ dim C → (N C : ℤ) ≡ 0 [ZMOD 8]) := by
  sorry

/-- Corollary 6.1, last sentence. -/
theorem cor_6_1_selfdual (C : Code n) (hsd : C = dual C) (hn : 6 ≤ n) : 8 ∣ N C := by
  sorry

/-- Corollary 6.2 (for a self-dual code of length `n + 1`). -/
theorem cor_6_2 (C : Code (n + 1)) (hsd : C = dual C) (j : Fin (n + 1)) :
    N C = 2 * N (puncture C j) ∧ hull (puncture C j) = shorten C j ∧
      2 * (dim (shorten C j) + 1) = n + 1 ∧
      ∀ (r : Word n) (β : ℤ), IsCharVec (puncture C j) r →
        (DoublyEven (hull (puncture C j)) → IsBrown (puncture C j) β) →
        (N C : ℤ) ≡ 2 * mainRHS (puncture C j) r β [ZMOD 16] := by
  sorry

/-- Corollary 6.2, last sentence. -/
theorem cor_6_2_particular (C : Code (n + 1)) (hsd : C = dual C) :
    (10 ≤ n + 1 → 16 ∣ N C) ∧
      (n + 1 = 8 → ∀ j, (N C : ℤ) ≡ 8 * (codeSupp (shorten C j)).card [ZMOD 16]) := by
  sorry

open scoped Classical in
/-- Corollary 6.3; `δ_k = 1` iff `k ≡ 2, 4 (mod 8)`. -/
theorem cor_6_3 (C : Code n) (hC : IsLCD C) (heven : ∀ c ∈ C, wt c % 2 = 0) :
    (N C : ℤ) ≡ 1 + (dim C : ℤ) + 4 * (arf C : ℤ) + 4 * (if dim C % 8 = 2 ∨ dim C % 8 = 4 then 1 else 0)
      [ZMOD 8] := by
  sorry

open scoped Classical in
/-- Corollary 6.4. -/
theorem cor_6_4 {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) (h01 : ∀ l j, G l j = 0 ∨ G l j = 1)
    (horth : ∀ l m, (∑ j, G l j * G m j) % 2 = if l = m then 1 else 0) :
    (N (rowCode G) : ℤ) ≡ (3 : ℤ) ^ (univ.filter fun l => (∑ j, G l j) % 4 = 3).card + (k : ℤ)
        + 2 * ((univ.filter fun l => (∑ j, G l j) % 4 = 3).card : ℤ)
        - (wt (fun j => ((∑ l, G l j : ℤ) : ZMod 2)) : ℤ) [ZMOD 8] ∧
      numDetTwo G % 2 = (univ.filter fun j => (∑ l, G l j) % 4 = 2).card % 2 := by
  sorry

/-- Section 6.4: the cut space of a connected graph has dimension `|V| - 1`. -/
theorem cutSpace_dim {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 2 ≤ v) (hconn : Connects ends univ) :
    dim (cutSpace ends) + 1 = v := by
  sorry

/-- Corollary 6.5(a); here `U = supp(u)` for the characteristic vector `u`, and `γ = (|V| - 1 - β)/2`. -/
theorem cor_6_5_a {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 2 ≤ v) (hconn : Connects ends univ)
    (hb : dim (hull (cutSpace ends)) = 0) :
    (∀ u, IsCharVec (cutSpace ends) u →
      (∃ y ∈ dual (cutSpace ends), Disjoint (supp u) (supp y) ∧ supp u ∪ supp y = univ) ∧
      ∀ x ∈ cutSpace ends, ∀ y ∈ dual (cutSpace ends),
        Disjoint (supp x) (supp y) → supp x ∪ supp y = univ → supp x = supp u) ∧
    (∃ β : ℤ, W (cutSpace ends)
      = (Real.sqrt 2 : ℂ) ^ (v - 1) * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4)) ∧
    ∀ u, IsCharVec (cutSpace ends) u → ∀ β : ℤ, W (cutSpace ends)
        = (Real.sqrt 2 : ℂ) ^ (v - 1) * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4) →
      (numSpanningTrees ends : ℤ) ≡ (v : ℤ) - ((supp u).card : ℤ)
        + 2 * (((v : ℤ) - 1 - β) / 2) * (((v : ℤ) - 1 - β) / 2 + 1) [ZMOD 8] := by
  sorry

open scoped Classical in
/-- Corollary 6.5(b); here `U = supp(r) \ B`, `ε = 1` iff `4 ∣ |D_0|`, and `γ = (|V| - 2 - β)/2`. -/
theorem cor_6_5_b {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 2 ≤ v) (hconn : Connects ends univ)
    (D0 : Word m) (hD0 : D0 ≠ 0) (hH : hull (cutSpace ends) = Submodule.span (ZMod 2) {D0}) :
    (4 ∣ wt D0 → ∃ β : ℤ, W (cutSpace ends)
      = (Real.sqrt 2 : ℂ) ^ v * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4)) ∧
    ∀ r, IsCharVec (cutSpace ends) r → ∀ β : ℤ, (4 ∣ wt D0 → W (cutSpace ends)
        = (Real.sqrt 2 : ℂ) ^ v * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4)) →
      (numSpanningTrees ends : ℤ) ≡ 2 * ((v : ℤ) - ((supp r \ hullSupp (cutSpace ends)).card : ℤ)) - (wt D0 : ℤ)
        + 4 * (if 4 ∣ wt D0 then 1 else 0) * (((v : ℤ) - 2 - β) / 2 + 1) [ZMOD 8] := by
  sorry

/-- Corollary 6.5(c); here `ε = 1` iff every bicycle has size divisible by `4`. -/
theorem cor_6_5_c {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 2 ≤ v) (hconn : Connects ends univ)
    (hb : dim (hull (cutSpace ends)) = 2) (r : Word m) (hr : IsCharVec (cutSpace ends) r) :
    (numSpanningTrees ends : ℤ) ≡ 4 * ((v : ℤ) + ((supp r \ hullSupp (cutSpace ends)).card : ℤ) + eps (cutSpace ends))
        - 2 * ((hullSupp (cutSpace ends)).card : ℤ) [ZMOD 8] := by
  sorry

/-! ## Section 7 -/

/-- Remark 7.1, the general part: `2^{min(h,2)}` divides `N(C)`, and `8 ∣ N(C)` when `h ≥ 4`, and when `h = 3` and
`s` is even. -/
theorem rem_7_1 (C : Code n) :
    2 ^ min (dim (hull C)) 2 ∣ N C ∧ (4 ≤ dim (hull C) → 8 ∣ N C) ∧
      (dim (hull C) = 3 → Even (sInv C) → 8 ∣ N C) := by
  sorry

/-- Remark 7.3: `N(C^⊥) = N(C)`; `C` and `C^⊥` have the same hull; `t(C^⊥) = n - s - t`; the MacWilliams identity
at `(1, i)`; `β(C^⊥) = n - β(C)` and `γ(C^⊥) = -γ - h`; the right-hand side of (1) is invariant under duality. -/
theorem rem_7_3 (C : Code n) :
    N (dual C) = N C ∧ hull (dual C) = hull C ∧
      (∀ r r', IsCharVec C r → IsCharVec (dual C) r' → tInv (dual C) r' + sInv C + tInv C r = n) ∧
      W (dual C) * 2 ^ dim C = (1 + Complex.I) ^ n * (starRingEnd ℂ) (W C) ∧
      (∀ β : ℤ, IsBrown C β → IsBrown (dual C) (n - β) ∧
        gammaOf (dual C) (n - β) = -gammaOf C β - dim (hull C)) ∧
      ∀ (r r' : Word n) (β : ℤ), IsCharVec C r → IsCharVec (dual C) r' →
        (DoublyEven (hull C) → IsBrown C β) → mainRHS (dual C) r' (n - β) ≡ mainRHS C r β [ZMOD 8] := by
  sorry

open scoped Classical in
/-- Remark 7.4: the Möbius formula, and its consequences modulo `8` (through the numbers `A_d(w)` of subcodes of
dimension `d ≤ 2` with support of size `w`) and modulo `16` (subcodes of dimension `d ≤ 3`). -/
theorem rem_7_4 (C : Code n) :
    (N C : ℤ) = (∑ᶠ D : Code n, if D ≤ C then
        (-1) ^ dim D * 2 ^ (dim D).choose 2 * ((n - (codeSupp D).card).choose (dim C) : ℤ) else 0) ∧
      (N C : ℤ) ≡ (n.choose (dim C) : ℤ)
        - ∑ w ∈ range (n + 1), (Nat.card {D : Code n // D ≤ C ∧ dim D = 1 ∧ (codeSupp D).card = w} : ℤ)
            * ((n - w).choose (dim C) : ℤ)
        + 2 * ∑ w ∈ range (n + 1), (Nat.card {D : Code n // D ≤ C ∧ dim D = 2 ∧ (codeSupp D).card = w} : ℤ)
            * ((n - w).choose (dim C) : ℤ) [ZMOD 8] ∧
      (N C : ℤ) ≡ (∑ᶠ D : Code n, if D ≤ C ∧ dim D ≤ 3 then
        (-1) ^ dim D * 2 ^ (dim D).choose 2 * ((n - (codeSupp D).card).choose (dim C) : ℤ) else 0)
        [ZMOD 16] := by
  sorry

end InfoSetsMod8
