import CodingTheoryLib.research.InfoSetsMod8.Defs

/-!
# Remark 7.4: the Möbius formula for the number of information sets

For a binary code `C` of length `n` and dimension `k`,
`N(C) = ∑_{D ≤ C} (-1)^{dim D} 2^{C(dim D, 2)} C(n - |supp D|, k)`,
and its consequences modulo `8` and `16`.

Proof outline.
* `rem74_mobius_sum`: for a subspace `E`, `∑_{D ≤ E} (-1)^{dim D} 2^{C(dim D, 2)} = [E = 0]`. Fix `v ≠ 0` in `E`.
  The subspaces `D ∌ v` are grouped by `D' = D + ⟨v⟩ ∋ v`; for `D'` of dimension `m + 1` there are exactly
  `2^m` of them (`rem74_card_fiber`: they are the kernels of the functionals `φ` on `D'` with `φ(v) = 1`), each of
  dimension `m` (`rem74_dim_fiber`), and `μ(m + 1) + 2^m μ(m) = 0` (`rem74_mob_succ`).
* `rem74_exact`: a `k`-set `S` is an information set iff the subcode vanishing on `S` is zero; swap the sums and
  count the `k`-sets disjoint from `supp D` (`rem74_card_disj`).
* The congruences: `8 ∣ μ(d)` for `d ≥ 3` and `16 ∣ μ(d)` for `d ≥ 4`.
-/

namespace InfoSetsMod8.Formal

open Finset

open scoped Classical

variable {n : ℕ}

/-! ## The set of codes of length `n` is finite -/

theorem rem74_finite_code : Finite (Code n) :=
  Finite.of_injective (fun D : Code n => (D : Set (Word n))) SetLike.coe_injective

attribute [local instance] rem74_finite_code

/-- A `Fintype` structure on the codes of length `n` (local to this file). -/
@[reducible] noncomputable def rem74FintypeCode : Fintype (Code n) := Fintype.ofFinite _

attribute [local instance] rem74FintypeCode

/-! ## Elementary facts over `F_2` -/

lemma rem74_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- The Möbius function of the subspace lattice of `F_2^d` at `(0, F_2^d)`. -/
def mob (d : ℕ) : ℤ := (-1) ^ d * 2 ^ d.choose 2

lemma rem74_mob_succ (m : ℕ) : mob (m + 1) + 2 ^ m * mob m = 0 := by
  unfold mob
  have h : (m + 1).choose 2 = m + m.choose 2 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
  rw [h]
  ring

lemma rem74_mob_dvd8 {d : ℕ} (hd : 3 ≤ d) : (8 : ℤ) ∣ mob d := by
  unfold mob
  apply Dvd.dvd.mul_left
  have h : 3 ≤ d.choose 2 := by
    have := Nat.choose_le_choose 2 hd
    have h3 : Nat.choose 3 2 = 3 := by decide
    omega
  have : (8 : ℤ) = 2 ^ 3 := by norm_num
  rw [this]
  exact pow_dvd_pow 2 h

lemma rem74_mob_dvd16 {d : ℕ} (hd : 4 ≤ d) : (16 : ℤ) ∣ mob d := by
  unfold mob
  apply Dvd.dvd.mul_left
  have h : 4 ≤ d.choose 2 := by
    have := Nat.choose_le_choose 2 hd
    have h6 : Nat.choose 4 2 = 6 := by decide
    omega
  have : (16 : ℤ) = 2 ^ 4 := by norm_num
  rw [this]
  exact pow_dvd_pow 2 h

/-! ## Hyperplanes of `D'` not containing `v` -/

lemma rem74_add_mem_of_not_mem {D D' : Code n} {v : Word n}
    (h : D ⊔ Submodule.span (ZMod 2) {v} = D') {y : Word n} (hy : y ∈ D') (hyD : y ∉ D) :
    y + v ∈ D := by
  rw [← h, Submodule.mem_sup] at hy
  obtain ⟨d, hd, z, hz, rfl⟩ := hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases rem74_zmod2_cases a with rfl | rfl
  · exact (hyD (by simpa using hd)).elim
  · rw [one_smul, add_assoc, ZModModule.add_self, add_zero]
    exact hd

/-- The functional on `D'` with kernel `D`, for a hyperplane `D` of `D'` complementary to `⟨v⟩`. -/
noncomputable def rem74HypFun (D D' : Code n) (v : Word n)
    (h : D ⊔ Submodule.span (ZMod 2) {v} = D') : Module.Dual (ZMod 2) D' where
  toFun y := if (y : Word n) ∈ D then 0 else 1
  map_add' y z := by
    have key : ∀ y : D', (y : Word n) ∉ D → (y : Word n) + v ∈ D :=
      fun y hy => rem74_add_mem_of_not_mem h y.2 hy
    simp only [Submodule.coe_add]
    by_cases hy : (y : Word n) ∈ D <;> by_cases hz : (z : Word n) ∈ D
    · rw [if_pos (D.add_mem hy hz), if_pos hy, if_pos hz, add_zero]
    · have : (y : Word n) + z ∉ D := fun h' => hz ((D.add_mem_iff_right hy).1 h')
      rw [if_neg this, if_pos hy, if_neg hz, zero_add]
    · have : (y : Word n) + z ∉ D := fun h' => hy ((D.add_mem_iff_left hz).1 h')
      rw [if_neg this, if_neg hy, if_pos hz, add_zero]
    · have : (y : Word n) + z ∈ D := by
        have := D.add_mem (key y hy) (key z hz)
        rwa [add_add_add_comm, ZModModule.add_self, add_zero] at this
      rw [if_pos this, if_neg hy, if_neg hz]
      decide
  map_smul' a y := by
    rcases rem74_zmod2_cases a with rfl | rfl
    · simp
    · simp

lemma rem74_hypFun_apply (D D' : Code n) (v : Word n)
    (h : D ⊔ Submodule.span (ZMod 2) {v} = D') (y : D') :
    rem74HypFun D D' v h y = if (y : Word n) ∈ D then 0 else 1 := rfl

lemma rem74_not_mem_ker_map {D' : Code n} {v : Word n} (hv : v ∈ D')
    (φ : Module.Dual (ZMod 2) D') (hφ : φ ⟨v, hv⟩ = 1) :
    v ∉ (LinearMap.ker φ).map D'.subtype := by
  intro hmem
  obtain ⟨y, hy, hyv⟩ := Submodule.mem_map.1 hmem
  have : y = ⟨v, hv⟩ := Subtype.ext hyv
  rw [LinearMap.mem_ker, this, hφ] at hy
  exact one_ne_zero hy

lemma rem74_ker_map_sup {D' : Code n} {v : Word n} (hv : v ∈ D')
    (φ : Module.Dual (ZMod 2) D') (hφ : φ ⟨v, hv⟩ = 1) :
    (LinearMap.ker φ).map D'.subtype ⊔ Submodule.span (ZMod 2) {v} = D' := by
  apply le_antisymm
  · exact sup_le (Submodule.map_subtype_le _ _) ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
  · intro y hy
    rw [Submodule.mem_sup]
    refine ⟨y - φ ⟨y, hy⟩ • v, ?_, φ ⟨y, hy⟩ • v, Submodule.mem_span_singleton.2 ⟨_, rfl⟩,
      sub_add_cancel _ _⟩
    refine Submodule.mem_map.2 ⟨⟨y, hy⟩ - φ ⟨y, hy⟩ • ⟨v, hv⟩, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, map_smul, hφ, smul_eq_mul, mul_one, sub_self]
    · simp

lemma rem74_hypFun_ker {D' : Code n} {v : Word n} (φ : Module.Dual (ZMod 2) D')
    (h : (LinearMap.ker φ).map D'.subtype ⊔ Submodule.span (ZMod 2) {v} = D') :
    rem74HypFun ((LinearMap.ker φ).map D'.subtype) D' v h = φ := by
  ext y
  rw [rem74_hypFun_apply]
  have hiff : (y : Word n) ∈ (LinearMap.ker φ).map D'.subtype ↔ φ y = 0 := by
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, hzy⟩
      have : z = y := Subtype.ext hzy
      rw [← this]
      exact hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  by_cases hy : φ y = 0
  · rw [if_pos (hiff.2 hy), hy]
  · rw [if_neg (fun h' => hy (hiff.1 h'))]
    rcases rem74_zmod2_cases (φ y) with h' | h'
    · exact absurd h' hy
    · exact h'.symm

lemma rem74_ker_hypFun {D D' : Code n} {v : Word n}
    (h : D ⊔ Submodule.span (ZMod 2) {v} = D') :
    (LinearMap.ker (rem74HypFun D D' v h)).map D'.subtype = D := by
  have hDD' : D ≤ D' := by
    rw [← h]
    exact le_sup_left
  ext x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [LinearMap.mem_ker, rem74_hypFun_apply] at hy
    split_ifs at hy with hx
    · exact hx
    · exact absurd hy one_ne_zero
  · intro hx
    refine ⟨⟨x, hDD' hx⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker, rem74_hypFun_apply, if_pos hx]

/-- Over `F_2`, the functionals `φ` with `φ(v) = 1` are half of all functionals. -/
lemma rem74_card_dual_eq_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] {v : V} (hv : v ≠ 0) :
    2 * Nat.card {φ : Module.Dual (ZMod 2) V // φ v = 1} = 2 ^ Module.finrank (ZMod 2) V := by
  obtain ⟨φ₀, hφ₀⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hv
  have : Finite (Module.Dual (ZMod 2) V) := Module.finite_of_finite (ZMod 2)
  let e0 : {φ : Module.Dual (ZMod 2) V // φ v = 0} ≃ {φ : Module.Dual (ZMod 2) V // φ v = 1} :=
    { toFun := fun φ => ⟨φ.1 + φ₀, by rw [LinearMap.add_apply, φ.2, hφ₀, zero_add]⟩
      invFun := fun φ => ⟨φ.1 + φ₀, by rw [LinearMap.add_apply, φ.2, hφ₀]; decide⟩
      left_inv := fun φ => Subtype.ext (LinearMap.ext fun x => by
        simp only [add_assoc, ZModModule.add_self, add_zero])
      right_inv := fun φ => Subtype.ext (LinearMap.ext fun x => by
        simp only [add_assoc, ZModModule.add_self, add_zero]) }
  let e1 : {φ : Module.Dual (ZMod 2) V // ¬ φ v = 0} ≃ {φ : Module.Dual (ZMod 2) V // φ v = 1} :=
    Equiv.subtypeEquivRight (fun φ => by
      rcases rem74_zmod2_cases (φ v) with h | h <;> simp [h])
  have hsum := Nat.card_congr (Equiv.sumCompl (fun φ : Module.Dual (ZMod 2) V => φ v = 0))
  rw [Nat.card_sum, Nat.card_congr e0, Nat.card_congr e1] at hsum
  rw [two_mul, hsum, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    Subspace.dual_finrank_eq]

/-- For `v ≠ 0` in `D'` of dimension `m + 1`, exactly `2^m` subspaces `D ∌ v` satisfy `D + ⟨v⟩ = D'`. -/
lemma rem74_card_fiber (D' : Code n) {v : Word n} (hv : v ∈ D') (hv0 : v ≠ 0)
    (s : Finset (Code n))
    (hs : ∀ D, D ∈ s ↔ v ∉ D ∧ D ⊔ Submodule.span (ZMod 2) {v} = D') :
    2 * s.card = 2 ^ dim D' := by
  have hv'0 : (⟨v, hv⟩ : D') ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  let e : {φ : Module.Dual (ZMod 2) D' // φ ⟨v, hv⟩ = 1} ≃ s :=
    { toFun := fun φ => ⟨(LinearMap.ker φ.1).map D'.subtype,
        (hs _).2 ⟨rem74_not_mem_ker_map hv φ.1 φ.2, rem74_ker_map_sup hv φ.1 φ.2⟩⟩
      invFun := fun D => ⟨rem74HypFun D.1 D' v ((hs D.1).1 D.2).2, by
        rw [rem74_hypFun_apply]
        exact if_neg ((hs D.1).1 D.2).1⟩
      left_inv := fun φ => Subtype.ext (rem74_hypFun_ker φ.1 (rem74_ker_map_sup hv φ.1 φ.2))
      right_inv := fun D => Subtype.ext (rem74_ker_hypFun ((hs D.1).1 D.2).2) }
  rw [← Nat.card_eq_finsetCard, ← Nat.card_congr e]
  exact rem74_card_dual_eq_one hv'0

lemma rem74_dim_fiber {D D' : Code n} {v : Word n} (hv0 : v ≠ 0) (hvD : v ∉ D)
    (h : D ⊔ Submodule.span (ZMod 2) {v} = D') : dim D + 1 = dim D' := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span (ZMod 2) {v})
  have h2 : D ⊓ Submodule.span (ZMod 2) {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hx
    obtain ⟨hxD, a, rfl⟩ := hx
    rcases rem74_zmod2_cases a with rfl | rfl
    · simp
    · rw [one_smul] at hxD
      exact absurd hxD hvD
  rw [h, h2, finrank_bot, finrank_span_singleton hv0, add_zero] at h1
  unfold dim
  omega

/-! ## The Möbius identity for subspaces of `F_2^n` -/

lemma rem74_fiber_sum {E D' : Code n} {v : Word n} (hv0 : v ≠ 0) (hD'E : D' ≤ E) (hvD' : v ∈ D')
    (S : Finset (Code n))
    (hS : ∀ D, D ∈ S ↔ (D ≤ E ∧ ¬ v ∈ D) ∧ D ⊔ Submodule.span (ZMod 2) {v} = D') :
    mob (dim D') + ∑ D ∈ S, mob (dim D) = 0 := by
  have hD'0 : dim D' ≠ 0 := by
    intro h0
    have : D' = ⊥ := Submodule.finrank_eq_zero.1 h0
    rw [this, Submodule.mem_bot] at hvD'
    exact hv0 hvD'
  obtain ⟨m, hm⟩ : ∃ m, dim D' = m + 1 := ⟨dim D' - 1, by omega⟩
  have hS' : ∀ D, D ∈ S ↔ v ∉ D ∧ D ⊔ Submodule.span (ZMod 2) {v} = D' := by
    intro D
    rw [hS]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have : D ≤ D' := by
        rw [← h2]
        exact le_sup_left
      exact ⟨⟨this.trans hD'E, h1⟩, h2⟩
  have hcard := rem74_card_fiber D' hvD' hv0 S hS'
  rw [hm, pow_succ] at hcard
  have hc : S.card = 2 ^ m := by omega
  have hconst : ∀ D ∈ S, mob (dim D) = mob m := by
    intro D hD
    have := rem74_dim_fiber hv0 ((hS' D).1 hD).1 ((hS' D).1 hD).2
    congr 1
    omega
  rw [sum_congr rfl hconst, sum_const, hc, nsmul_eq_mul, hm]
  push_cast
  exact rem74_mob_succ m

/-- The Möbius identity: `∑_{D ≤ E} (-1)^{dim D} 2^{C(dim D, 2)} = [E = 0]`. -/
theorem rem74_mobius_sum (E : Code n) :
    ∑ D ∈ univ.filter (· ≤ E), mob (dim D) = if E = ⊥ then 1 else 0 := by
  split_ifs with hE
  · subst hE
    have : univ.filter (fun D : Code n => D ≤ ⊥) = {⊥} := by
      ext D
      simp
    rw [this, sum_singleton]
    simp [mob, dim]
  · obtain ⟨v, hvE, hv0⟩ := (Submodule.ne_bot_iff E).1 hE
    rw [← sum_filter_add_sum_filter_not _ (fun D => v ∈ D),
      ← sum_fiberwise_of_maps_to (s := (univ.filter (· ≤ E)).filter (fun D => ¬ v ∈ D))
        (t := (univ.filter (· ≤ E)).filter (fun D => v ∈ D))
        (g := fun D => D ⊔ Submodule.span (ZMod 2) {v}) ?_, ← sum_add_distrib]
    · apply sum_eq_zero
      intro D' hD'
      simp only [mem_filter, mem_univ, true_and] at hD'
      exact rem74_fiber_sum hv0 hD'.1 hD'.2 _ (fun D => by simp only [mem_filter, mem_univ, true_and])
    · intro D hD
      simp only [mem_filter, mem_univ, true_and] at hD ⊢
      exact ⟨sup_le hD.1 ((Submodule.span_singleton_le_iff_mem _ _).2 hvE),
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)⟩

/-! ## The exact formula -/

/-- The subcode of the words of `C` vanishing on `S`. -/
def rem74Van (C : Code n) (S : Finset (Fin n)) : Code n where
  carrier := {c | c ∈ C ∧ ∀ i ∈ S, c i = 0}
  add_mem' := fun ha hb => ⟨C.add_mem ha.1 hb.1, fun i hi => by
    simp [ha.2 i hi, hb.2 i hi]⟩
  zero_mem' := ⟨C.zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun a x hx => ⟨C.smul_mem a hx.1, fun i hi => by simp [hx.2 i hi]⟩

lemma rem74_mem_van {C : Code n} {S : Finset (Fin n)} {c : Word n} :
    c ∈ rem74Van C S ↔ c ∈ C ∧ ∀ i ∈ S, c i = 0 := Iff.rfl

lemma rem74_isInfoSet_iff (C : Code n) (S : Finset (Fin n)) :
    IsInfoSet C S ↔ S.card = dim C ∧ rem74Van C S = ⊥ := by
  unfold IsInfoSet
  rw [Submodule.eq_bot_iff]
  simp only [rem74_mem_van, and_imp]

lemma rem74_le_van_iff (C D : Code n) (S : Finset (Fin n)) :
    D ≤ rem74Van C S ↔ D ≤ C ∧ Disjoint S (codeSupp D) := by
  constructor
  · intro h
    refine ⟨fun x hx => (h hx).1, ?_⟩
    rw [Finset.disjoint_left]
    intro i hiS hiD
    simp only [codeSupp, mem_filter, mem_univ, true_and] at hiD
    obtain ⟨x, hxD, hxi⟩ := hiD
    exact hxi ((h hxD).2 i hiS)
  · rintro ⟨hDC, hdisj⟩ x hx
    refine ⟨hDC hx, fun i hiS => ?_⟩
    by_contra hxi
    have : i ∈ codeSupp D := by
      simp only [codeSupp, mem_filter, mem_univ, true_and]
      exact ⟨x, hx, hxi⟩
    exact Finset.disjoint_left.1 hdisj hiS this

lemma rem74_card_disj (T : Finset (Fin n)) (k : ℕ) :
    (univ.filter (fun S : Finset (Fin n) => S.card = k ∧ Disjoint S T)).card =
      (n - T.card).choose k := by
  have : univ.filter (fun S : Finset (Fin n) => S.card = k ∧ Disjoint S T) = powersetCard k Tᶜ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_compl_iff_disjoint_right]
    exact and_comm
  rw [this, card_powersetCard, card_compl, Fintype.card_fin]

/-- The exact Möbius formula for `N(C)`. -/
theorem rem74_exact (C : Code n) :
    (N C : ℤ) = ∑ D : Code n, if D ≤ C then
      mob (dim D) * ((n - (codeSupp D).card).choose (dim C) : ℤ) else 0 := by
  have h1 : (N C : ℤ) = ∑ S : Finset (Fin n), ∑ D : Code n,
      if S.card = dim C ∧ D ≤ rem74Van C S then mob (dim D) else 0 := by
    unfold N
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_filter]
    by_cases hS : S.card = dim C
    · have : univ.filter (fun D : Code n => S.card = dim C ∧ D ≤ rem74Van C S) =
          univ.filter (· ≤ rem74Van C S) := by
        ext D
        simp [hS]
      rw [this, rem74_mobius_sum]
      by_cases hv : rem74Van C S = ⊥
      · simp [rem74_isInfoSet_iff, hS, hv]
      · simp [rem74_isInfoSet_iff, hS, hv]
    · have : univ.filter (fun D : Code n => S.card = dim C ∧ D ≤ rem74Van C S) = ∅ := by
        ext D
        simp [hS]
      rw [this, sum_empty]
      simp [rem74_isInfoSet_iff, hS]
  rw [h1, sum_comm]
  refine sum_congr rfl fun D _ => ?_
  by_cases hD : D ≤ C
  · rw [if_pos hD]
    have : ∀ S : Finset (Fin n), (if S.card = dim C ∧ D ≤ rem74Van C S then mob (dim D) else 0) =
        if S.card = dim C ∧ Disjoint S (codeSupp D) then mob (dim D) else 0 := by
      intro S
      simp only [rem74_le_van_iff, hD, true_and]
    rw [sum_congr rfl (fun S _ => this S), ← sum_filter, sum_const, rem74_card_disj, nsmul_eq_mul,
      mul_comm]
  · rw [if_neg hD]
    apply sum_eq_zero
    intro S _
    rw [if_neg]
    rw [rem74_le_van_iff]
    tauto

/-! ## The congruences -/

lemma rem74_sum_modEq {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => Int.modEq_iff_dvd.1 (h i hi)

lemma rem74_codeSupp_bot : codeSupp (⊥ : Code n) = ∅ := by
  ext i
  simp [codeSupp]

lemma rem74_sum_dim0 (C : Code n) :
    ∑ D : Code n, (if D ≤ C ∧ dim D = 0 then ((n - (codeSupp D).card).choose (dim C) : ℤ) else 0) =
      (n.choose (dim C) : ℤ) := by
  rw [sum_eq_single (⊥ : Code n)]
  · simp [dim, rem74_codeSupp_bot]
  · intro D _ hD
    rw [if_neg]
    rintro ⟨_, h0⟩
    exact hD (Submodule.finrank_eq_zero.1 h0)
  · simp

lemma rem74_regroup (C : Code n) (d : ℕ) :
    ∑ D : Code n, (if D ≤ C ∧ dim D = d then ((n - (codeSupp D).card).choose (dim C) : ℤ) else 0) =
      ∑ w ∈ range (n + 1), (Nat.card {D : Code n // D ≤ C ∧ dim D = d ∧ (codeSupp D).card = w} : ℤ)
        * ((n - w).choose (dim C) : ℤ) := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := range (n + 1))
    (g := fun D => (codeSupp D).card) ?_]
  · refine sum_congr rfl fun w _ => ?_
    rw [sum_congr rfl (g := fun _ => ((n - w).choose (dim C) : ℤ)) ?_, sum_const, nsmul_eq_mul]
    · congr 2
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun D => by
        simp only [mem_filter, mem_univ, true_and, and_assoc])
    · intro D hD
      rw [mem_filter] at hD
      rw [hD.2]
  · intro D _
    rw [mem_range]
    exact Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))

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
  refine ⟨?_, ?_, ?_⟩
  · rw [finsum_eq_sum_of_fintype, rem74_exact C]
    rfl
  · have h2 : (N C : ℤ) ≡ ∑ D : Code n,
        ((if D ≤ C ∧ dim D = 0 then ((n - (codeSupp D).card).choose (dim C) : ℤ) else 0)
          - (if D ≤ C ∧ dim D = 1 then ((n - (codeSupp D).card).choose (dim C) : ℤ) else 0)
          + 2 * (if D ≤ C ∧ dim D = 2 then ((n - (codeSupp D).card).choose (dim C) : ℤ) else 0))
        [ZMOD 8] := by
      rw [rem74_exact C]
      apply rem74_sum_modEq
      intro D _
      by_cases hD : D ≤ C
      · obtain h | h | h | h : dim D = 0 ∨ dim D = 1 ∨ dim D = 2 ∨ 3 ≤ dim D := by omega
        · simp [hD, h, mob]
        · simp [hD, h, mob]
        · simp [hD, h, mob]
        · rw [if_pos hD, if_neg (fun h' => by have := h'.2; omega),
            if_neg (fun h' => by have := h'.2; omega), if_neg (fun h' => by have := h'.2; omega)]
          simp only [sub_zero, mul_zero, add_zero]
          exact Int.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right (rem74_mob_dvd8 h) _)
      · simp [hD]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, rem74_sum_dim0, rem74_regroup,
      rem74_regroup] at h2
    exact h2
  · rw [finsum_eq_sum_of_fintype, rem74_exact C]
    apply rem74_sum_modEq
    intro D _
    by_cases hD : D ≤ C
    · by_cases hd : dim D ≤ 3
      · rw [if_pos hD, if_pos ⟨hD, hd⟩]
        rfl
      · rw [if_pos hD, if_neg (fun h => hd h.2)]
        exact Int.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right (rem74_mob_dvd16 (by omega)) _)
    · rw [if_neg hD, if_neg (fun h => hD h.1)]

end InfoSetsMod8.Formal
