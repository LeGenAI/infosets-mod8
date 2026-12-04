import CodingTheoryLib.research.InfoSetsMod8.Basic

/-!
# LCD codes, complements of the hull, characteristic vectors (Lemma 2.2)
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## Duals of sums -/

theorem mem_dual_sup {A B : Code n} {x : Word n} : x ∈ dual (A ⊔ B) ↔ x ∈ dual A ∧ x ∈ dual B := by
  constructor
  · intro h
    exact ⟨dual_anti le_sup_left h, dual_anti le_sup_right h⟩
  · rintro ⟨hA, hB⟩ c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
    rw [dot_add_left, hA a ha, hB b hb, add_zero]

theorem dual_sup (A B : Code n) : dual (A ⊔ B) = dual A ⊓ dual B := by
  ext x; rw [mem_dual_sup]; rfl

theorem dual_inf (A B : Code n) : dual (A ⊓ B) = dual A ⊔ dual B := by
  rw [← dual_dual (dual A ⊔ dual B), dual_sup, dual_dual, dual_dual]

theorem dual_span_single (w : Word n) {x : Word n} :
    x ∈ dual (Submodule.span (ZMod 2) {w}) ↔ dot w x = 0 := by
  constructor
  · intro h; exact h w (Submodule.subset_span rfl)
  · intro h c hc
    rcases mem_span_single.1 hc with rfl | rfl
    · simp
    · exact h

/-! ## LCD codes -/

theorem isLCD_iff_disjoint {D : Code n} : IsLCD D ↔ Disjoint D (dotForm.orthogonal D) := by
  rw [IsLCD, hull, dual_eq_orthogonal, disjoint_iff]

theorem isCompl_dual_of_isLCD {D : Code n} (hD : IsLCD D) : IsCompl D (dual D) := by
  rw [dual_eq_orthogonal, LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint dotForm_isRefl]
  exact isLCD_iff_disjoint.1 hD

theorem restrict_nondegenerate_of_isLCD {D : Code n} (hD : IsLCD D) : (dotForm.restrict D).Nondegenerate := by
  rw [LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal dotForm_isRefl, ← dual_eq_orthogonal]
  exact isCompl_dual_of_isLCD hD

/-- Every linear form on an LCD code is represented by a codeword. -/
theorem lcd_represent {D : Code n} (hD : IsLCD D) (φ : D →ₗ[ZMod 2] ZMod 2) :
    ∃ r ∈ D, ∀ c (hc : c ∈ D), dot r c = φ ⟨c, hc⟩ := by
  set e := (dotForm.restrict D).toDual (restrict_nondegenerate_of_isLCD hD)
  refine ⟨(e.symm φ : D), (e.symm φ).2, fun c hc => ?_⟩
  have h := LinearMap.BilinForm.toDual_def (B := dotForm.restrict D) (b := restrict_nondegenerate_of_isLCD hD)
    (m := e.symm φ) (n := ⟨c, hc⟩)
  rw [show (dotForm.restrict D).toDual (restrict_nondegenerate_of_isLCD hD) (e.symm φ) = φ from
    e.apply_symm_apply φ] at h
  rw [h]
  rfl

theorem eq_of_isLCD {D : Code n} (hD : IsLCD D) {x : Word n} (hx : x ∈ D) (h : ∀ c ∈ D, dot x c = 0) :
    x = 0 := by
  have : x ∈ hull D := ⟨hx, fun c hc => by rw [dot_comm]; exact h c hc⟩
  rw [IsLCD] at hD
  rw [hD] at this
  exact (Submodule.mem_bot _).1 this

/-! ## The square form -/

theorem dot_self_add (x y : Word n) : dot (x + y) (x + y) = dot x x + dot y y := by
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm y x]
  have := zmod2_add_self (dot x y)
  linear_combination this

theorem dot_one_left (c : Word n) : dot 1 c = dot c c := by
  simp only [dot, Pi.one_apply, one_mul]
  refine sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (c i) with h | h <;> rw [h] <;> decide

theorem dot_self_smul (a : ZMod 2) (x : Word n) : dot (a • x) (a • x) = a * dot x x := by
  rw [dot_smul_left, dot_smul_right, ← mul_assoc]
  rcases zmod2_cases a with rfl | rfl <;> simp

/-- The linear form `c ↦ c · c` on a code. -/
def sqForm (D : Code n) : D →ₗ[ZMod 2] ZMod 2 where
  toFun c := dot (c : Word n) c
  map_add' x y := by simp only [Submodule.coe_add, dot_self_add]
  map_smul' a x := by simp only [Submodule.coe_smul, dot_self_smul, smul_eq_mul, RingHom.id_apply]

/-- The linear form `c ↦ c_j` on a code. -/
def coordForm (D : Code n) (j : Fin n) : D →ₗ[ZMod 2] ZMod 2 where
  toFun c := (c : Word n) j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ## Complements of the hull -/

theorem exists_compl_hull (C : Code n) : ∃ C' : Code n, C' ≤ C ∧ C' ⊓ hull C = ⊥ ∧ C' ⊔ hull C = C := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (hull C)
  refine ⟨C ⊓ K, inf_le_left, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    have : x ∈ hull C ⊓ K := ⟨hx.2, hx.1.2⟩
    rw [hK.inf_eq_bot] at this
    exact this
  · have h := sup_inf_assoc_of_le K (hull_le C)
    rw [hK.sup_eq_top, top_inf_eq] at h
    rw [sup_comm, inf_comm, ← h]

theorem compl_hull_isLCD {C C' : Code n} (hle : C' ≤ C) (hdis : C' ⊓ hull C = ⊥) (hsup : C' ⊔ hull C = C) :
    IsLCD C' := by
  rw [IsLCD, eq_bot_iff]
  intro x hx
  have hxC : x ∈ hull C := by
    refine ⟨hle hx.1, ?_⟩
    rw [← hsup]
    exact mem_dual_sup.2 ⟨hx.2, fun h hh => by rw [dot_comm]; exact hh.2 x (hle hx.1)⟩
  have : x ∈ C' ⊓ hull C := ⟨hx.1, hxC⟩
  rwa [hdis] at this

theorem dim_compl_hull {C C' : Code n} (hdis : C' ⊓ hull C = ⊥) (hsup : C' ⊔ hull C = C) :
    dim C' + dim (hull C) = dim C := by
  have := dim_sup_add_dim_inf C' (hull C)
  rw [hsup, hdis, dim_bot] at this
  omega

/-! ## Characteristic vectors (Lemma 2.2) -/

theorem isCharVec_of_compl {C C' : Code n} (hle : C' ≤ C) (hsup : C' ⊔ hull C = C) {r : Word n}
    (hr : IsCharVec C' r) : IsCharVec C r := by
  refine ⟨hle hr.1, fun c hc => ?_⟩
  rw [← hsup] at hc
  obtain ⟨a, ha, h, hh, rfl⟩ := Submodule.mem_sup.1 hc
  have hC : a ∈ C := hle ha
  rw [dot_add_right, hr.2 a ha, dot_hull_right hh (hle hr.1), dot_self_add, dot_hull_right hh hh.1, add_zero]

theorem exists_charVec_of_isLCD {D : Code n} (hD : IsLCD D) : ∃ r, IsCharVec D r := by
  obtain ⟨r, hr, h⟩ := lcd_represent hD (sqForm D)
  exact ⟨r, hr, fun c hc => h c hc⟩

theorem exists_charVec (C : Code n) : ∃ r, IsCharVec C r := by
  obtain ⟨C', hle, hdis, hsup⟩ := exists_compl_hull C
  obtain ⟨r, hr⟩ := exists_charVec_of_isLCD (compl_hull_isLCD hle hdis hsup)
  exact ⟨r, isCharVec_of_compl hle hsup hr⟩

theorem isCharVec_iff_sub {C : Code n} {r r' : Word n} (hr : IsCharVec C r) :
    IsCharVec C r' ↔ r' - r ∈ hull C := by
  constructor
  · intro hr'
    refine ⟨C.sub_mem hr'.1 hr.1, fun c hc => ?_⟩
    rw [dot_sub_right, dot_comm c r', dot_comm c r, hr'.2 c hc, hr.2 c hc, zmod2_add_self]
  · intro h
    have hr' : r' = r + (r' - r) := by abel
    refine ⟨by rw [hr']; exact C.add_mem hr.1 h.1, fun c hc => ?_⟩
    rw [hr', dot_add_left, hr.2 c hc, dot_hull_left h hc, add_zero]

theorem isCharVec_add_hull {C : Code n} {r x : Word n} (hr : IsCharVec C r) (hx : x ∈ hull C) :
    IsCharVec C (r + x) := by
  rw [isCharVec_iff_sub hr]; simpa using hx

/-- Lemma 2.2(a): `R(C)` is a coset of the hull in `C`. -/
theorem lem_2_2_a (C : Code n) :
    (∃ r, IsCharVec C r) ∧ (∀ r, IsCharVec C r → r ∈ C) ∧
      ∀ r r', IsCharVec C r → (IsCharVec C r' ↔ r' - r ∈ hull C) :=
  ⟨exists_charVec C, fun _ h => h.1, fun _ _ hr => isCharVec_iff_sub hr⟩

/-- Lemma 2.2(d). -/
theorem lem_2_2_d (C : Code n) (hC : IsLCD C) (j : Fin n) :
    (∃! z : Word n, z ∈ C ∧ ∀ c ∈ C, dot z c = c j) ∧
    ∀ z : Word n, z ∈ C → (∀ c ∈ C, dot z c = c j) → z j = dot z z := by
  refine ⟨?_, fun z hz h => (h z hz).symm⟩
  obtain ⟨z, hz, h⟩ := lcd_represent hC (coordForm C j)
  refine ⟨z, ⟨hz, fun c hc => h c hc⟩, fun z' ⟨hz', h'⟩ => ?_⟩
  have : z' - z = 0 := eq_of_isLCD hC (C.sub_mem hz' hz) fun c hc => by
    rw [dot_sub_left, h' c hc, h c hc]; exact zmod2_add_self _
  exact sub_eq_zero.1 this

theorem exists_z {C : Code n} (hC : IsLCD C) (j : Fin n) : ∃ z ∈ C, ∀ c ∈ C, dot z c = c j := by
  obtain ⟨z, ⟨hz, h⟩, -⟩ := (lem_2_2_d C hC j).1
  exact ⟨z, hz, h⟩

theorem charVec_unique_of_isLCD {C : Code n} (hC : IsLCD C) {u u' : Word n} (hu : IsCharVec C u)
    (hu' : IsCharVec C u') : u' = u := by
  have := (isCharVec_iff_sub hu).1 hu'
  rw [IsLCD] at hC
  rw [hC, Submodule.mem_bot, sub_eq_zero] at this
  exact this

theorem add_eq_one_iff_partition (x y : Word n) :
    (Disjoint (supp x) (supp y) ∧ supp x ∪ supp y = univ) ↔ x + y = 1 := by
  constructor
  · rintro ⟨hd, hu⟩
    ext i
    have hi : i ∈ supp x ∪ supp y := hu ▸ mem_univ i
    rcases mem_union.1 hi with h | h
    · have hy : i ∉ supp y := disjoint_left.1 hd h
      rw [mem_supp'] at h; rw [not_mem_supp] at hy
      simp [h, hy]
    · have hx : i ∉ supp x := disjoint_right.1 hd h
      rw [mem_supp'] at h; rw [not_mem_supp] at hx
      simp [h, hx]
  · intro h
    have hi : ∀ i, x i + y i = 1 := fun i => by
      have := congr_fun h i; simpa using this
    refine ⟨disjoint_left.2 fun i hx hy => ?_, ?_⟩
    · rw [mem_supp'] at hx hy
      have := hi i; rw [hx, hy] at this; exact absurd this (by decide)
    · ext i
      simp only [mem_union, mem_univ, iff_true, mem_supp']
      have := hi i
      rcases zmod2_cases (x i) with h1 | h1
      · right; rw [h1, zero_add] at this; exact this
      · left; exact h1

theorem isCharVec_iff_one_sub {C : Code n} {u : Word n} :
    IsCharVec C u ↔ (u ∈ C ∧ (1 : Word n) - u ∈ dual C) := by
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun c hc => ?_⟩
    rw [dot_sub_right, dot_comm c 1, dot_one_left, dot_comm c u, h c hc, zmod2_add_self]
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun c hc => ?_⟩
    have := h c hc
    rw [dot_sub_right, dot_comm c 1, dot_one_left, dot_comm c u] at this
    have h2 := congr_arg (· + dot u c) this
    simp only [zero_add] at h2
    rw [add_assoc, zmod2_add_self, add_zero] at h2
    exact h2.symm

/-- Lemma 2.2(c), with the sentence of Section 1 that an LCD code has a single characteristic vector `u_C`. -/
theorem lem_2_2_c (C : Code n) (hC : IsLCD C) :
    IsCompl C (dual C) ∧ (∃! u, IsCharVec C u) ∧
      (∀ u, IsCharVec C u ↔ (u ∈ C ∧ (1 : Word n) - u ∈ dual C)) ∧
      ∀ u, IsCharVec C u → ∀ x ∈ C, ∀ y ∈ dual C,
        ((Disjoint (supp x) (supp y) ∧ supp x ∪ supp y = univ) ↔ (x = u ∧ y = (1 : Word n) - u)) := by
  refine ⟨isCompl_dual_of_isLCD hC, ?_, fun u => isCharVec_iff_one_sub, ?_⟩
  · obtain ⟨u, hu⟩ := exists_charVec C
    exact ⟨u, hu, fun u' hu' => charVec_unique_of_isLCD hC hu hu'⟩
  · intro u hu x hx y hy
    rw [add_eq_one_iff_partition]
    constructor
    · intro h
      have hy' : y = 1 - x := by rw [← h, word_sub, add_comm x y, add_assoc, word_add_self, add_zero]
      have hxc : IsCharVec C x := isCharVec_iff_one_sub.2 ⟨hx, hy' ▸ hy⟩
      have := charVec_unique_of_isLCD hC hu hxc
      exact ⟨this, by rw [hy', this]⟩
    · rintro ⟨rfl, rfl⟩
      abel

/-! ## Sums over the characteristic vectors (Lemma 2.2(b)) -/

theorem mem_hullSupp {C : Code n} {i : Fin n} : i ∈ hullSupp C ↔ ∃ x ∈ hull C, x i ≠ 0 := by
  unfold hullSupp; simp

theorem hull_coord_zero {C : Code n} {i : Fin n} (hi : i ∉ hullSupp C) {x : Word n} (hx : x ∈ hull C) :
    x i = 0 := by
  by_contra h
  exact hi (mem_hullSupp.2 ⟨x, hx, h⟩)

theorem sum_charVec {β : Type*} [AddCommMonoid β] {C : Code n} {r0 : Word n} (hr0 : IsCharVec C r0)
    (f : Word n → β) :
    ∑ r ∈ univ.filter (IsCharVec C), f r = ∑ x ∈ univ.filter (· ∈ hull C), f (r0 + x) := by
  rw [← sum_image (f := f) (g := fun x => r0 + x) (fun x _ y _ h => add_left_cancel h)]
  congr 1
  ext r
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hr; exact ⟨r - r0, (isCharVec_iff_sub hr0).1 hr, by abel⟩
  · rintro ⟨x, hx, rfl⟩; exact isCharVec_add_hull hr0 hx

theorem card_charVec (C : Code n) : (univ.filter (IsCharVec C)).card = 2 ^ dim (hull C) := by
  obtain ⟨r0, hr0⟩ := exists_charVec C
  rw [card_eq_sum_ones, sum_charVec hr0, ← card_eq_sum_ones, card_code]

theorem zmod2_ne_iff_eq_add_one {a b : ZMod 2} : a ≠ b ↔ a = b + 1 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

/-- If some word of `H` has a `1` at `i`, then exactly half of the words `r0 + x` (`x ∈ H`) have a given
value at `i`. -/
theorem card_coord_half {H : Code n} {i : Fin n} {x0 : Word n} (hx0 : x0 ∈ H) (hi : x0 i = 1) (r0 : Word n)
    (a : ZMod 2) :
    (univ.filter (fun x => x ∈ H ∧ (r0 + x) i = a)).card = 2 ^ (dim H - 1) := by
  have hbij : ∀ b : ZMod 2, (univ.filter (fun x => x ∈ H ∧ (r0 + x) i = b)).card
      = (univ.filter (fun x => x ∈ H ∧ (r0 + x) i = b + 1)).card := by
    intro b
    refine card_nbij' (fun x => x + x0) (fun x => x + x0) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      refine ⟨H.add_mem hx.1 hx0, ?_⟩
      rw [← add_assoc, Pi.add_apply, hx.2, hi]
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      refine ⟨H.add_mem hx.1 hx0, ?_⟩
      rw [← add_assoc, Pi.add_apply, hx.2, hi, add_assoc, zmod2_add_self, add_zero]
    · intro x _; simp only; rw [add_assoc, word_add_self, add_zero]
    · intro x _; simp only; rw [add_assoc, word_add_self, add_zero]
  have hsplit : (univ.filter (fun x => x ∈ H ∧ (r0 + x) i = a)).card
      + (univ.filter (fun x => x ∈ H ∧ (r0 + x) i = a + 1)).card = 2 ^ dim H := by
    have h1 : univ.filter (fun x => x ∈ H ∧ (r0 + x) i = a)
        = (univ.filter (· ∈ H)).filter (fun x => (r0 + x) i = a) := by
      ext x; simp only [mem_filter, mem_univ, true_and]
    have h2 : univ.filter (fun x => x ∈ H ∧ (r0 + x) i = a + 1)
        = (univ.filter (· ∈ H)).filter (fun x => ¬ (r0 + x) i = a) := by
      ext x; simp only [mem_filter, mem_univ, true_and]; rw [← zmod2_ne_iff_eq_add_one]
    rw [h1, h2, card_filter_add_card_filter_not, card_code]
  rw [← hbij a] at hsplit
  have hdim : 1 ≤ dim H := by
    by_contra h
    have : H = ⊥ := dim_eq_zero.1 (by omega)
    rw [this, Submodule.mem_bot] at hx0
    rw [hx0] at hi; simp at hi
  have : 2 ^ dim H = 2 * 2 ^ (dim H - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem wt_eq_sum_ite (y : Word n) : wt y = ∑ i, if y i = 1 then 1 else 0 := by
  rw [wt, supp, card_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [zmod2_ne_zero]

theorem sum_wt_charVec {C : Code n} {r0 : Word n} (hr0 : IsCharVec C r0) (_hh : 1 ≤ dim (hull C)) :
    ∑ r ∈ univ.filter (IsCharVec C), wt r
      = 2 ^ (dim (hull C) - 1) * sInv C + 2 ^ dim (hull C) * tInv C r0 := by
  rw [sum_charVec hr0]
  simp_rw [wt_eq_sum_ite]
  rw [sum_comm]
  have hterm : ∀ i, (∑ x ∈ univ.filter (· ∈ hull C), if (r0 + x) i = 1 then 1 else 0)
      = if i ∈ hullSupp C then 2 ^ (dim (hull C) - 1) else if r0 i = 1 then 2 ^ dim (hull C) else 0 := by
    intro i
    rw [sum_boole, Nat.cast_id, filter_filter]
    split_ifs with hB hr
    · obtain ⟨x0, hx0, hx0i⟩ := mem_hullSupp.1 hB
      exact card_coord_half hx0 (zmod2_ne_zero.1 hx0i) r0 1
    · rw [← card_code]
      congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, Pi.add_apply, and_iff_left_iff_imp]
      intro hx; rw [hull_coord_zero hB hx, add_zero, hr]
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro x _ ⟨hx, h⟩
      rw [Pi.add_apply, hull_coord_zero hB hx, add_zero] at h
      exact hr h
  rw [sum_congr rfl fun i _ => hterm i, sum_ite, sum_const, smul_eq_mul, sum_ite, sum_const, sum_const_zero,
    smul_eq_mul, add_zero, filter_filter]
  have e1 : univ.filter (fun i => i ∈ hullSupp C) = hullSupp C := by ext i; simp
  have e2 : univ.filter (fun i => ¬ i ∈ hullSupp C ∧ r0 i = 1) = supp r0 \ hullSupp C := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_supp']; tauto
  rw [sInv, tInv, e1, e2]; ring

open scoped Classical in
/-- Lemma 2.2(b). -/
theorem lem_2_2_b (C : Code n) :
    (∀ r r', IsCharVec C r → IsCharVec C r' → supp r \ hullSupp C = supp r' \ hullSupp C) ∧
    ∀ r₀, IsCharVec C r₀ → 1 ≤ dim (hull C) →
      ∑ r ∈ univ.filter (IsCharVec C), wt r
        = 2 ^ (dim (hull C) - 1) * sInv C + 2 ^ dim (hull C) * tInv C r₀ := by
  refine ⟨fun r r' hr hr' => ?_, fun r₀ hr₀ hh => sum_wt_charVec hr₀ hh⟩
  have hx := (isCharVec_iff_sub hr).1 hr'
  ext i
  simp only [mem_sdiff, mem_supp]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := hull_coord_zero h2 hx
    rw [Pi.sub_apply, sub_eq_zero] at this
    rwa [this]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := hull_coord_zero h2 hx
    rw [Pi.sub_apply, sub_eq_zero] at this
    rwa [← this]

end InfoSetsMod8.Formal
