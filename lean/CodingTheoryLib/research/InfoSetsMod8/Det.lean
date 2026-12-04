import CodingTheoryLib.research.InfoSetsMod8.Defs

/-!
# The number of information sets modulo 8: determinants (Section 3)

Proofs for Section 3 of `papers/infosets_mod8/paper.tex`:

* `lem_3_1` (Lemma 3.1): the determinant of a symmetric integer matrix with odd diagonal and even
  off-diagonal entries modulo `8`, from the Leibniz expansion;
* `cauchy_binet`: the Cauchy–Binet formula `det (A B) = ∑_S det A_{:,S} det B_{S,:}` for `k × n` and
  `n × k` matrices over a commutative ring (not in Mathlib);
* `isInfoSet_iff_det_odd`: for a matrix whose rows are independent modulo `2`, a set `S` is an
  information set of the row code iff `det G_S` is odd;
* `rem_3_2_1` (Remark 3.2(1), equation (6)): `det (G Gᵀ) ≡ N(C) + 4 K(G) (mod 8)`;
* `dim_rowCode_orthonormal`, `det_gram_orthonormal`: the two facts about orthonormal `0/1` matrices used
  in the proof of Corollary 6.4.
-/

namespace InfoSetsMod8.Formal

open Finset

variable {n : ℕ}

/-! ## Lemma 3.1 -/

/-- A permutation moving at least three indices contributes a multiple of `8` to the Leibniz
expansion of a matrix with even off-diagonal entries. -/
lemma prod_perm_dvd_eight {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (hoff : ∀ l m, l ≠ m → A l m % 2 = 0) (σ : Equiv.Perm (Fin k)) (hσ : 3 ≤ σ.support.card) :
    (8 : ℤ) ∣ ∏ i, A (σ i) i := by
  have h1 : (2 : ℤ) ^ σ.support.card ∣ ∏ i ∈ σ.support, A (σ i) i := by
    have := Finset.prod_dvd_prod_of_dvd (s := σ.support) (fun _ => (2 : ℤ)) (fun i => A (σ i) i)
      (fun i hi => Int.dvd_of_emod_eq_zero (hoff _ _ (Equiv.Perm.mem_support.mp hi)))
    simpa [Finset.prod_const] using this
  have h2 : (8 : ℤ) ∣ 2 ^ σ.support.card := by
    have : (8 : ℤ) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_dvd_pow 2 hσ
  exact h2.trans (h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)))

/-- The Leibniz product of a transposition `(l m)` is `≡ 2 A_lm (mod 8)`. -/
lemma swap_prod_modEq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (hsym : A.IsSymm)
    (hdiag : ∀ l, A l l % 2 = 1) (hoff : ∀ l m, l ≠ m → A l m % 2 = 0) {l m : Fin k}
    (hlm : l ≠ m) :
    (8 : ℤ) ∣ ∏ i, A (Equiv.swap l m i) i - 2 * A l m := by
  have hml : A m l = A l m := hsym.apply l m
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero (hoff l m hlm)
  have hl : l ∈ (univ : Finset (Fin k)) := mem_univ _
  have hm : m ∈ (univ : Finset (Fin k)).erase l := mem_erase.mpr ⟨hlm.symm, mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hl, ← Finset.mul_prod_erase _ _ hm]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hRodd : Odd (∏ i ∈ ((univ : Finset (Fin k)).erase l).erase m, A (Equiv.swap l m i) i) := by
    apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
    intro i hi
    have him : i ≠ m := (mem_erase.mp hi).1
    have hil : i ≠ l := (mem_erase.mp (mem_erase.mp hi).2).1
    rw [Equiv.swap_apply_of_ne_of_ne hil him]
    exact Int.odd_iff.mpr (hdiag i)
  obtain ⟨r, hr⟩ := hRodd
  rw [hr, hml, hc]
  rcases Int.even_or_odd c with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨2 * t ^ 2 * (2 * r + 1) - t, by ring⟩
  · exact ⟨(2 * t + 1) * (2 * t * r + t + r), by ring⟩

open scoped Classical in
/-- Reindexing a sum over the transpositions by the pairs `l < m`. -/
lemma sum_isSwap_eq {k : ℕ} {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin k) → M) :
    ∑ σ ∈ ((univ : Finset (Equiv.Perm (Fin k))).erase 1).filter Equiv.Perm.IsSwap, f σ
      = ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f (Equiv.swap p.1 p.2) := by
  symm
  refine Finset.sum_bij (fun p _ => Equiv.swap p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hp' : p.1 < p.2 := (mem_filter.mp hp).2
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    refine ⟨?_, p.1, p.2, hp'.ne, rfl⟩
    rw [Ne, Equiv.swap_eq_one_iff]
    exact hp'.ne
  · intro p hp q hq h
    have hp' : p.1 < p.2 := (mem_filter.mp hp).2
    have hq' : q.1 < q.2 := (mem_filter.mp hq).2
    have h1 := congrArg (fun σ : Equiv.Perm (Fin k) => σ p.1) h
    simp only [Equiv.swap_apply_left] at h1
    rw [Equiv.swap_apply_def] at h1
    split_ifs at h1 with ha hb
    · exact Prod.ext ha h1
    · rw [← h1, ← hb] at hq'
      exact absurd hq' (lt_asymm hp')
    · exact absurd h1 hp'.ne'
  · intro σ hσ
    obtain ⟨x, y, hxy, rfl⟩ := (mem_filter.mp hσ).2
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨(x, y), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
    · exact ⟨(y, x), mem_filter.mpr ⟨mem_univ _, h⟩, Equiv.swap_comm y x⟩
  · intro p _
    rfl

/-- The first congruence of Lemma 3.1. -/
lemma lem_3_1_first {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (hsym : A.IsSymm)
    (hdiag : ∀ l, A l l % 2 = 1) (hoff : ∀ l m, l ≠ m → A l m % 2 = 0) :
    A.det ≡ ∏ l, A l l - 2 * ∑ l, ∑ m, (if l < m then A l m else 0) [ZMOD 8] := by
  classical
  set T : Equiv.Perm (Fin k) → ℤ := fun σ => (Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i with hT
  set P := univ.filter (fun p : Fin k × Fin k => p.1 < p.2) with hP
  have hdet : A.det = ∑ σ, T σ := by
    rw [Matrix.det_apply']
    simp [hT]
  have hsplit : ∑ σ, T σ = T 1 + (∑ σ ∈ (univ.erase 1).filter Equiv.Perm.IsSwap, T σ
      + ∑ σ ∈ (univ.erase 1).filter (fun σ => ¬ σ.IsSwap), T σ) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.add_sum_erase _ _ (mem_univ _)]
  have hT1 : T 1 = ∏ l, A l l := by simp [hT]
  have hswap : ∑ σ ∈ (univ.erase 1).filter Equiv.Perm.IsSwap, T σ
      = ∑ p ∈ P, T (Equiv.swap p.1 p.2) := sum_isSwap_eq T
  have hpairs : ∑ l, ∑ m, (if l < m then A l m else 0) = ∑ p ∈ P, A p.1 p.2 := by
    rw [hP, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hrest : (8 : ℤ) ∣ ∑ σ ∈ (univ.erase 1).filter (fun σ => ¬ σ.IsSwap), T σ := by
    apply Finset.dvd_sum
    intro σ hσ
    simp only [mem_filter, mem_erase, mem_univ, and_true] at hσ
    obtain ⟨hne, hns⟩ := hσ
    have h0 : σ.support.card ≠ 0 := fun h => hne (Equiv.Perm.card_support_eq_zero.mp h)
    have h1 := Equiv.Perm.card_support_ne_one σ
    have h2 : σ.support.card ≠ 2 := fun h => hns (Equiv.Perm.card_support_eq_two.mp h)
    exact Dvd.dvd.mul_left (prod_perm_dvd_eight A hoff σ (by omega)) _
  have hsw : (8 : ℤ) ∣ ∑ p ∈ P, (T (Equiv.swap p.1 p.2) + 2 * A p.1 p.2) := by
    apply Finset.dvd_sum
    intro p hp
    have hp' : p.1 ≠ p.2 := (mem_filter.mp hp).2.ne
    have h := swap_prod_modEq A hsym hdiag hoff hp'
    have e : T (Equiv.swap p.1 p.2) + 2 * A p.1 p.2
        = -(∏ i, A (Equiv.swap p.1 p.2 i) i - 2 * A p.1 p.2) := by
      simp only [hT, Equiv.Perm.sign_swap hp']
      push_cast
      ring
    rw [e]
    exact (dvd_neg).mpr h
  refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
  rw [hdet, hsplit, hT1, hswap, hpairs, Finset.mul_sum]
  have e2 : ∑ p ∈ P, (T (Equiv.swap p.1 p.2) + 2 * A p.1 p.2)
      = ∑ p ∈ P, T (Equiv.swap p.1 p.2) + ∑ p ∈ P, 2 * A p.1 p.2 := Finset.sum_add_distrib
  have := dvd_add hsw hrest
  rw [e2] at this
  convert this using 1
  ring

/-- `∑_{l,m} A_lm = tr A + 2 ∑_{l<m} A_lm` for a symmetric matrix. -/
lemma sum_sum_symm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (hsym : A.IsSymm) :
    ∑ l, ∑ m, A l m = A.trace + 2 * ∑ l, ∑ m, (if l < m then A l m else 0) := by
  have h : ∀ l m, A l m = (if l = m then A l m else 0) + (if l < m then A l m else 0)
      + (if m < l then A l m else 0) := by
    intro l m
    rcases lt_trichotomy l m with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hsw : ∑ l, ∑ m, (if m < l then A l m else 0) = ∑ l, ∑ m, (if l < m then A l m else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hsym.apply m l]
  calc ∑ l, ∑ m, A l m
      = ∑ l, ∑ m, ((if l = m then A l m else 0) + (if l < m then A l m else 0)
          + (if m < l then A l m else 0)) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => h l m
    _ = A.trace + 2 * ∑ l, ∑ m, (if l < m then A l m else 0) := by
        simp only [Finset.sum_add_distrib, hsw, Finset.sum_ite_eq, mem_univ, if_true]
        rw [Matrix.trace]
        simp only [Matrix.diag_apply]
        ring

/-- Lemma 3.1. -/
theorem lem_3_1 {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (hsym : A.IsSymm) (hdiag : ∀ l, A l l % 2 = 1)
    (hoff : ∀ l m, l ≠ m → A l m % 2 = 0) :
    A.det ≡ (∏ l, A l l) - 2 * (∑ l, ∑ m, (if l < m then A l m else 0)) [ZMOD 8] ∧
      A.det ≡ (∏ l, A l l) + A.trace - (∑ l, ∑ m, A l m) [ZMOD 8] := by
  have h1 := lem_3_1_first A hsym hdiag hoff
  refine ⟨h1, ?_⟩
  rw [sum_sum_symm A hsym]
  convert h1 using 1
  ring

/-! ## The Cauchy–Binet formula -/

/-- `det (A B)` as a sum over all maps `p : Fin k → Fin n`. -/
lemma det_mul_eq_sum_fun {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin n) R)
    (B : Matrix (Fin n) (Fin k) R) :
    (A * B).det = ∑ p : Fin k → Fin n, (A.submatrix id p).det * ∏ i, B (p i) i := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum, Finset.sum_mul, Matrix.submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

/-- A square submatrix with two equal columns has determinant zero. -/
lemma det_submatrix_eq_zero_of_not_injective {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin k) (Fin n) R) {p : Fin k → Fin n} (hp : ¬ Function.Injective p) :
    (A.submatrix id p).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
    simp only [Function.Injective] at hp
    push_neg at hp
    exact hp
  exact Matrix.det_zero_of_column_eq hne fun r => by simp [hij]

/-- The maps with image `S` contribute `det A_{:,S} det B_{S,:}`. -/
lemma sum_fiber_image {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin n) R)
    (B : Matrix (Fin n) (Fin k) R) (S : Finset (Fin n)) :
    ∑ p ∈ univ.filter (fun p : Fin k → Fin n => univ.image p = S),
        (A.submatrix id p).det * ∏ i, B (p i) i
      = if h : S.card = k then (A.submatrix id (fun i => S.orderEmbOfFin h i)).det *
          (B.submatrix (fun i => S.orderEmbOfFin h i) id).det else 0 := by
  split_ifs with h
  · set e : Fin k → Fin n := fun i => S.orderEmbOfFin h i with he
    have he_inj : Function.Injective e := (S.orderEmbOfFin h).injective
    rw [Matrix.det_apply' (B.submatrix e id), Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun τ _ => fun i => e (τ i)) ?_ ?_ ?_ ?_
    · intro τ _
      simp only [mem_filter, mem_univ, true_and]
      ext y
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        exact S.orderEmbOfFin_mem h _
      · intro hy
        have : y ∈ Set.range (S.orderEmbOfFin h) := by
          rw [S.range_orderEmbOfFin h]
          exact hy
        obtain ⟨j, rfl⟩ := this
        exact ⟨τ⁻¹ j, by simp [he]⟩
    · intro τ₁ _ τ₂ _ hτ
      ext i
      have := congrFun hτ i
      exact congrArg Fin.val (he_inj this)
    · intro p hp
      have hp' : univ.image p = S := (mem_filter.mp hp).2
      have hpinj : Function.Injective p := by
        have hc : (univ.image p).card = (univ : Finset (Fin k)).card := by
          rw [hp', h, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_image_iff] at hc
        exact fun a b hab => hc (mem_univ a) (mem_univ b) hab
      have hmem : ∀ i, p i ∈ S := fun i => hp' ▸ mem_image_of_mem p (mem_univ i)
      let f : Fin k → Fin k := fun i => (S.orderIsoOfFin h).symm ⟨p i, hmem i⟩
      have hf : ∀ i, e (f i) = p i := by
        intro i
        simp only [he, f]
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      have hfinj : Function.Injective f := fun a b hab => hpinj (by rw [← hf a, ← hf b, hab])
      refine ⟨Equiv.ofBijective f hfinj.bijective_of_finite, mem_univ _, ?_⟩
      funext i
      exact hf i
    · intro τ _
      rw [show (A.submatrix id fun i => e (τ i)) = (A.submatrix id e).submatrix id τ from rfl,
        Matrix.det_permute']
      simp only [Matrix.submatrix_apply, id]
      ring
  · apply Finset.sum_eq_zero
    intro p hp
    have hp' : univ.image p = S := (mem_filter.mp hp).2
    have hpinj : ¬ Function.Injective p := by
      intro hinj
      apply h
      rw [← hp', Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [det_submatrix_eq_zero_of_not_injective A hpinj, zero_mul]

/-- The Cauchy–Binet formula: for a `k × n` matrix `A` and an `n × k` matrix `B`,
`det (A B) = ∑_{|S| = k} det A_{:,S} det B_{S,:}`, the columns of `S` taken in increasing order. -/
theorem cauchy_binet {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin n) R)
    (B : Matrix (Fin n) (Fin k) R) :
    (A * B).det = ∑ S : Finset (Fin n), if h : S.card = k then
      (A.submatrix id (fun i => S.orderEmbOfFin h i)).det *
        (B.submatrix (fun i => S.orderEmbOfFin h i) id).det else 0 := by
  rw [det_mul_eq_sum_fun, ← Finset.sum_fiberwise univ (fun p : Fin k → Fin n => univ.image p)]
  exact Finset.sum_congr rfl fun S _ => sum_fiber_image A B S

/-- The Cauchy–Binet formula for `det (G Gᵀ)`: a sum of squares of maximal minors. -/
theorem cauchy_binet_gram {R : Type*} [CommRing R] {k : ℕ} (G : Matrix (Fin k) (Fin n) R) :
    (G * G.transpose).det = ∑ S : Finset (Fin n), if h : S.card = k then
      (G.submatrix id (fun i => S.orderEmbOfFin h i)).det ^ 2 else 0 := by
  rw [cauchy_binet]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [sq, ← Matrix.det_transpose (G.submatrix id _)]
    rfl
  · rfl

/-! ## Information sets and odd minors -/

/-- The rows of an integer matrix read modulo `2`. -/
def rowsMod2 {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) : Fin k → Word n :=
  fun l j => ((G l j : ℤ) : ZMod 2)

lemma rowCode_eq_span {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) :
    rowCode G = Submodule.span (ZMod 2) (Set.range (rowsMod2 G)) := rfl

/-- If `dim (rowCode G) = k`, the rows of `G` are independent modulo `2`. -/
lemma linearIndependent_rows_of_dim {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ)
    (hind : dim (rowCode G) = k) : LinearIndependent (ZMod 2) (rowsMod2 G) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact hind.symm

/-- An integer is odd iff its image in `ZMod 2` is nonzero. -/
lemma emod_two_eq_one_iff_intCast_ne_zero (z : ℤ) : z % 2 = 1 ↔ (z : ZMod 2) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  omega

/-- For `G` with rows independent modulo `2`, a set `S` is an information set of the row code iff
`|S| = k` and the minor `det G_S` is odd. -/
theorem isInfoSet_iff_det_odd {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) (hind : dim (rowCode G) = k)
    (S : Finset (Fin n)) :
    IsInfoSet (rowCode G) S ↔
      ∃ h : S.card = k, (G.submatrix id (fun i => S.orderEmbOfFin h i)).det % 2 = 1 := by
  have hli := linearIndependent_rows_of_dim G hind
  have key : ∀ h : S.card = k, ((∀ c ∈ rowCode G, (∀ i ∈ S, c i = 0) → c = 0) ↔
      (G.submatrix id (fun i => S.orderEmbOfFin h i)).det % 2 = 1) := by
    intro h
    set e : Fin k → Fin n := fun i => S.orderEmbOfFin h i with he
    set M : Matrix (Fin k) (Fin k) (ZMod 2) := (G.submatrix id e).map (Int.cast : ℤ → ZMod 2)
      with hM
    have hdetM : M.det = (((G.submatrix id e).det : ℤ) : ZMod 2) :=
      ((RingHom.map_det (Int.castRingHom (ZMod 2)) _).trans rfl).symm
    have hSe : ∀ j ∈ S, ∃ i, e i = j := by
      intro j hj
      have : j ∈ Set.range (S.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]
        exact hj
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi⟩
    have hcoord : ∀ x : Fin k → ZMod 2, ∀ i,
        (∑ l, x l • rowsMod2 G l) (e i) = Matrix.vecMul x M i := by
      intro x i
      simp [Matrix.vecMul, dotProduct, rowsMod2, hM, Finset.sum_apply]
    rw [emod_two_eq_one_iff_intCast_ne_zero, ← hdetM, Ne, ← Matrix.exists_vecMul_eq_zero_iff]
    push_neg
    constructor
    · intro hc x hx0 hx
      have hmem : ∑ l, x l • rowsMod2 G l ∈ rowCode G :=
        Submodule.sum_mem _ fun l _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h0 := hc _ hmem (fun j hj => by
        obtain ⟨i, rfl⟩ := hSe j hj
        rw [hcoord, hx]
        rfl)
      exact hx0 (funext (Fintype.linearIndependent_iff.mp hli x h0))
    · intro hx c hc hcS
      obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hc
      have hx0 : x = 0 := by
        by_contra hne
        apply hx x hne
        funext i
        rw [← hcoord]
        exact hcS _ (S.orderEmbOfFin_mem h i)
      simp [hx0]
  constructor
  · rintro ⟨hc, hv⟩
    have h : S.card = k := hc.trans hind
    exact ⟨h, (key h).mp hv⟩
  · rintro ⟨h, hd⟩
    exact ⟨h.trans hind.symm, (key h).mpr hd⟩

/-! ## Remark 3.2(1) -/

/-- `d² ≡ [d odd] + 4 [d ≡ 2 (mod 4)] (mod 8)`. -/
lemma sq_modEq_eight (d : ℤ) :
    d ^ 2 ≡ (if d % 2 = 1 then 1 else 0) + 4 * (if d % 4 = 2 then 1 else 0) [ZMOD 8] := by
  have h8 : d ^ 2 ≡ (d % 8) ^ 2 [ZMOD 8] := (Int.mod_modEq d 8).symm.pow 2
  have h2 : d % 2 = d % 8 % 2 := by omega
  have h4 : d % 4 = d % 8 % 4 := by omega
  rw [h2, h4]
  refine h8.trans ?_
  have hr0 : 0 ≤ d % 8 := Int.emod_nonneg d (by norm_num)
  have hr1 : d % 8 < 8 := Int.emod_lt_of_pos d (by norm_num)
  generalize d % 8 = r at hr0 hr1 ⊢
  interval_cases r <;> decide

/-- Remark 3.2(1), equation (6), for a `0/1` generator matrix `G`. -/
theorem rem_3_2_1 {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) (h01 : ∀ l j, G l j = 0 ∨ G l j = 1)
    (hind : dim (rowCode G) = k) :
    (G * G.transpose).det ≡ N (rowCode G) + 4 * numDetTwo G [ZMOD 8] := by
  classical
  rw [cauchy_binet_gram]
  have hterm : ∀ S : Finset (Fin n),
      (if h : S.card = k then (G.submatrix id (fun i => S.orderEmbOfFin h i)).det ^ 2 else 0)
        ≡ (if IsInfoSet (rowCode G) S then 1 else 0)
          + 4 * (if ∃ h : S.card = k,
              (G.submatrix id (fun i => S.orderEmbOfFin h i)).det % 4 = 2 then 1 else 0) [ZMOD 8] := by
    intro S
    by_cases h : S.card = k
    · rw [dif_pos h]
      have hinfo : IsInfoSet (rowCode G) S ↔
          (G.submatrix id (fun i => S.orderEmbOfFin h i)).det % 2 = 1 := by
        rw [isInfoSet_iff_det_odd G hind]
        exact ⟨fun ⟨_, hh⟩ => hh, fun hh => ⟨h, hh⟩⟩
      have hfour : (∃ h' : S.card = k,
            (G.submatrix id (fun i => S.orderEmbOfFin h' i)).det % 4 = 2) ↔
          (G.submatrix id (fun i => S.orderEmbOfFin h i)).det % 4 = 2 :=
        ⟨fun ⟨_, hh⟩ => hh, fun hh => ⟨h, hh⟩⟩
      rw [if_congr hinfo rfl rfl, if_congr hfour rfl rfl]
      exact sq_modEq_eight _
    · rw [dif_neg h]
      have h1 : ¬ IsInfoSet (rowCode G) S := fun hI =>
        h ((isInfoSet_iff_det_odd G hind S).mp hI).1
      have h2 : ¬ ∃ h' : S.card = k,
          (G.submatrix id (fun i => S.orderEmbOfFin h' i)).det % 4 = 2 := fun ⟨h', _⟩ => h h'
      rw [if_neg h1, if_neg h2]
      rfl
  refine (Int.ModEq.sum fun S _ => hterm S).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole]
  unfold N numDetTwo
  rfl

/-! ## Orthonormal `0/1` matrices (used for Corollary 6.4) -/

/-- The orthonormality hypothesis read in `ZMod 2`. -/
lemma rows_orth_mod2 {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ)
    (horth : ∀ l m, (∑ j, G l j * G m j) % 2 = if l = m then 1 else 0) (l m : Fin k) :
    ∑ j, rowsMod2 G l j * rowsMod2 G m j = if l = m then 1 else 0 := by
  have hcast : ∑ j, rowsMod2 G l j * rowsMod2 G m j = (((∑ j, G l j * G m j : ℤ)) : ZMod 2) := by
    simp [rowsMod2]
  rw [hcast]
  have h := horth l m
  split_ifs with hlm
  · rw [if_pos hlm] at h
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _
      ((emod_two_eq_one_iff_intCast_ne_zero _).mp h)
  · rw [if_neg hlm] at h
    by_contra hne
    have := (emod_two_eq_one_iff_intCast_ne_zero _).mpr hne
    omega

/-- The rows of a `0/1` matrix that are orthonormal modulo `2` are independent: `dim (rowCode G) = k`. -/
theorem dim_rowCode_orthonormal {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) (_h01 : ∀ l j, G l j = 0 ∨ G l j = 1)
    (horth : ∀ l m, (∑ j, G l j * G m j) % 2 = if l = m then 1 else 0) :
    dim (rowCode G) = k := by
  have hli : LinearIndependent (ZMod 2) (rowsMod2 G) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg m
    have h1 : ∑ j, (∑ l, g l • rowsMod2 G l) j * rowsMod2 G m j = 0 := by
      rw [hg]
      simp
    have h2 : ∑ j, (∑ l, g l • rowsMod2 G l) j * rowsMod2 G m j = g m := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, rows_orth_mod2 G horth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', mem_univ, if_true]
    rw [← h2, h1]
  have := finrank_span_eq_card hli
  rw [Fintype.card_fin] at this
  exact this

/-- For odd `x_i ≡ y_i (mod 4)`: `∏ x_i - ∏ y_i + ∑ x_i - ∑ y_i ≡ 0 (mod 8)`. -/
lemma prod_add_sum_dvd {ι : Type*} [DecidableEq ι] (s : Finset ι) (x y : ι → ℤ)
    (hx : ∀ i ∈ s, Odd (x i)) (hy : ∀ i ∈ s, Odd (y i)) (hxy : ∀ i ∈ s, (4 : ℤ) ∣ x i - y i) :
    (8 : ℤ) ∣ (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (∑ i ∈ s, x i - ∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨u, hu⟩ := ih (fun i hi => hx i (mem_insert_of_mem hi))
      (fun i hi => hy i (mem_insert_of_mem hi)) (fun i hi => hxy i (mem_insert_of_mem hi))
    have hQ : Odd (∏ i ∈ s, y i) :=
      Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
        (fun i hi => hy i (mem_insert_of_mem hi))
    have hD : (4 : ℤ) ∣ ∑ i ∈ s, x i - ∑ i ∈ s, y i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i hi => hxy i (mem_insert_of_mem hi)
    obtain ⟨v, hv⟩ := hD
    obtain ⟨w, hw⟩ := hxy a (mem_insert_self a s)
    obtain ⟨r, hr⟩ := hQ
    obtain ⟨t, ht⟩ := hx a (mem_insert_self a s)
    exact ⟨u * x a - t * v + w * (r + 1), by
      linear_combination (x a) * hu + (∏ i ∈ s, y i + 1) * hw + (1 - x a) * hv + 4 * w * hr
        - 4 * v * ht⟩

/-- `∏ x_i + ∑ x_i ≡ 3^a + |s| + 2a (mod 8)` for odd `x_i`, where `a = #{i : x_i ≡ 3 (mod 4)}`. -/
lemma prod_add_sum_odd_modEq {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℤ)
    (hx : ∀ i ∈ s, x i % 2 = 1) :
    ∏ i ∈ s, x i + ∑ i ∈ s, x i ≡ 3 ^ (s.filter fun i => x i % 4 = 3).card + s.card
      + 2 * (s.filter fun i => x i % 4 = 3).card [ZMOD 8] := by
  set y : ι → ℤ := fun i => if x i % 4 = 3 then 3 else 1 with hy
  set a := (s.filter fun i => x i % 4 = 3).card with ha
  have hdvd := prod_add_sum_dvd s x y (fun i hi => Int.odd_iff.mpr (hx i hi))
    (fun i _ => by
      simp only [hy]
      split_ifs
      exacts [⟨1, by norm_num⟩, ⟨0, by norm_num⟩])
    (fun i hi => by
      have := hx i hi
      simp only [hy]
      split_ifs with h
      · exact Int.dvd_of_emod_eq_zero (by omega)
      · exact Int.dvd_of_emod_eq_zero (by omega))
  have hprod : ∏ i ∈ s, y i = 3 ^ a := by
    simp only [hy, ha]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hsum : ∑ i ∈ s, y i = s.card + 2 * a := by
    simp only [hy, ha]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have := Finset.card_filter_add_card_filter_not (s := s) (fun i => x i % 4 = 3)
    omega
  have e : (∏ i ∈ s, x i + ∑ i ∈ s, x i) - (3 ^ a + s.card + 2 * a)
      = (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (∑ i ∈ s, x i - ∑ i ∈ s, y i) := by
    rw [hprod, hsum]
    ring
  refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
  rw [e]
  exact hdvd

/-- `det (G Gᵀ) ≡ 3^a + k + 2a - wt(u) - 4 m₂ (mod 8)` for a `0/1` matrix `G` with `G Gᵀ ≡ I (mod 2)`,
where `a` is the number of rows of weight `≡ 3 (mod 4)`, `u` the sum of the rows modulo `2` and `m₂` the
number of columns of weight `≡ 2 (mod 4)` (proof of Corollary 6.4). -/
theorem det_gram_orthonormal {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) (h01 : ∀ l j, G l j = 0 ∨ G l j = 1)
    (horth : ∀ l m, (∑ j, G l j * G m j) % 2 = if l = m then 1 else 0) :
    (G * G.transpose).det ≡ 3 ^ (univ.filter fun l => (∑ j, G l j) % 4 = 3).card + k
        + 2 * (univ.filter fun l => (∑ j, G l j) % 4 = 3).card
        - wt (fun j => ((∑ l, G l j : ℤ) : ZMod 2))
        - 4 * (univ.filter fun j => (∑ l, G l j) % 4 = 2).card [ZMOD 8] := by
  set A := G * G.transpose with hA
  have hAapp : ∀ l m, A l m = ∑ j, G l j * G m j := fun l m => by
    simp [hA, Matrix.mul_apply]
  have hsym : A.IsSymm := Matrix.IsSymm.ext fun l m => by
    rw [hAapp, hAapp]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hdiag : ∀ l, A l l % 2 = 1 := fun l => by
    rw [hAapp]
    simpa using horth l l
  have hoff : ∀ l m, l ≠ m → A l m % 2 = 0 := fun l m h => by
    rw [hAapp]
    simpa [h] using horth l m
  have hdiagw : ∀ l, A l l = ∑ j, G l j := fun l => by
    rw [hAapp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases h01 l j with h | h <;> simp [h]
  have hprod : ∏ l, A l l + A.trace ≡ 3 ^ (univ.filter fun l => (∑ j, G l j) % 4 = 3).card + k
      + 2 * (univ.filter fun l => (∑ j, G l j) % 4 = 3).card [ZMOD 8] := by
    have := prod_add_sum_odd_modEq univ (fun l => ∑ j, G l j)
      (fun l _ => by
        show (∑ j, G l j) % 2 = 1
        rw [← hdiagw]
        exact hdiag l)
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, hdiagw]
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hss : ∑ l, ∑ m, A l m = ∑ j, (∑ l, G l j) ^ 2 := by
    simp only [hAapp]
    calc ∑ l, ∑ m, ∑ j, G l j * G m j = ∑ l, ∑ j, ∑ m, G l j * G m j :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ j, ∑ l, ∑ m, G l j * G m j := Finset.sum_comm
      _ = ∑ j, (∑ l, G l j) ^ 2 := Finset.sum_congr rfl fun j _ => by rw [sq, Finset.sum_mul_sum]
  have hsq : ∑ l, ∑ m, A l m ≡ wt (fun j => ((∑ l, G l j : ℤ) : ZMod 2))
      + 4 * (univ.filter fun j => (∑ l, G l j) % 4 = 2).card [ZMOD 8] := by
    rw [hss]
    refine (Int.ModEq.sum fun j _ => sq_modEq_eight (∑ l, G l j)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole]
    have hw : (univ.filter fun j => (∑ l, G l j) % 2 = 1)
        = supp (fun j => ((∑ l, G l j : ℤ) : ZMod 2)) := by
      unfold supp
      refine Finset.filter_congr fun j _ => ?_
      exact emod_two_eq_one_iff_intCast_ne_zero _
    rw [hw]
    rfl
  obtain ⟨-, h2⟩ := lem_3_1 A hsym hdiag hoff
  refine h2.trans ?_
  have := hprod.sub hsq
  convert this using 1
  ring

end InfoSetsMod8.Formal
