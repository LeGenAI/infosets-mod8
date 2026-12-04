import CodingTheoryLib.research.InfoSetsMod8.CharVec

/-!
# The MacWilliams identity at `(1, i)`, and the dimension of the cut space

* `macWilliams_I`: `W_{C^⊥}(1, i) · 2^k = (1 + i)^n · conj (W_C(1, i))` (used for Remark 7.3).
* `cutSpace_dim`: the cut space of a connected graph on `v ≥ 2` vertices has dimension `v - 1`
  (Section 6.4); `cutSpace_dim_of_pos` is the same for `v ≥ 1`.

The character sum `∑_{c ∈ C} (-1)^{c·y} = 2^k [y ∈ C^⊥]` is `mw_char_sum`.
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## The character `a ↦ (-1)^a` of `F_2` -/

theorem mw_val_zero : (0 : ZMod 2).val = 0 := rfl

theorem mw_val_one : (1 : ZMod 2).val = 1 := rfl

/-- `(-1)^{a + b} = (-1)^a (-1)^b` for `a, b ∈ F_2`. -/
theorem mw_chi_add (a b : ZMod 2) : (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rw [← pow_add, ← val_add_zmod2 a b, pow_add, pow_mul]
  simp

/-- `(-1)^{∑ f_i} = ∏ (-1)^{f_i}` for `f_i ∈ F_2`. -/
theorem mw_chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℂ) ^ (f i).val := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, prod_cons, mw_chi_add, ih]

/-- A sum over `F_2`. -/
theorem mw_sum_zmod2 {β : Type*} [AddCommMonoid β] (f : ZMod 2 → β) : ∑ a, f a = f 0 + f 1 := by
  have h : (univ : Finset (ZMod 2)) = {0, 1} := by
    ext a; rcases zmod2_cases a with rfl | rfl <;> simp
  rw [h, sum_pair (by decide)]

/-- The character sum: `∑_{c ∈ C} (-1)^{c·y}` is `2^{dim C}` if `y ∈ C^⊥` and `0` otherwise. -/
theorem mw_char_sum (C : Code n) (y : Word n) :
    ∑ c ∈ univ.filter (· ∈ C), (-1 : ℂ) ^ (dot c y).val
      = if y ∈ dual C then (2 : ℂ) ^ dim C else 0 := by
  split_ifs with hy
  · have h : ∀ c ∈ univ.filter (· ∈ C), (-1 : ℂ) ^ (dot c y).val = 1 := fun c hc => by
      rw [mem_dual.1 hy c (mem_filter_code.1 hc), mw_val_zero, pow_zero]
    rw [sum_congr rfl h, sum_const, card_code]
    simp
  · obtain ⟨c0, hc0, hd⟩ : ∃ c0 ∈ C, dot c0 y ≠ 0 := by
      by_contra h
      push_neg at h
      exact hy (mem_dual.2 h)
    have hd1 : dot c0 y = 1 := zmod2_ne_zero.1 hd
    have hshift : ∑ c ∈ univ.filter (· ∈ C), (-1 : ℂ) ^ (dot (c + c0) y).val
        = ∑ c ∈ univ.filter (· ∈ C), (-1 : ℂ) ^ (dot c y).val := by
      refine sum_equiv (Equiv.addRight c0) (fun c => ?_) (fun c _ => rfl)
      simp only [mem_filter_code, Equiv.coe_addRight]
      constructor
      · intro h; exact C.add_mem h hc0
      · intro h
        have h' := C.add_mem h hc0
        rwa [add_assoc, word_add_self, add_zero] at h'
    have hneg : ∑ c ∈ univ.filter (· ∈ C), (-1 : ℂ) ^ (dot (c + c0) y).val
        = -∑ c ∈ univ.filter (· ∈ C), (-1 : ℂ) ^ (dot c y).val := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [dot_add_left, hd1, mw_chi_add, mw_val_one]
      ring
    linear_combination (hneg - hshift) / 2

/-- The character sum for `y ∈ C^⊥`. -/
theorem mw_char_sum_of_mem {C : Code n} {y : Word n} (hy : y ∈ dual C) :
    ∑ c ∈ univ.filter (· ∈ C), (-1 : ℂ) ^ (dot c y).val = (2 : ℂ) ^ dim C := by
  rw [mw_char_sum, if_pos hy]

/-- The character sum for `y ∉ C^⊥`. -/
theorem mw_char_sum_of_not_mem {C : Code n} {y : Word n} (hy : y ∉ dual C) :
    ∑ c ∈ univ.filter (· ∈ C), (-1 : ℂ) ^ (dot c y).val = 0 := by
  rw [mw_char_sum, if_neg hy]

/-! ## The MacWilliams identity at `(1, i)` -/

/-- A sum over words of a product over coordinates is a product of sums over `F_2`. -/
theorem mw_sum_prod (g : Fin n → ZMod 2 → ℂ) :
    ∑ y : Word n, ∏ j, g j (y j) = ∏ j, ∑ a, g j a :=
  (Fintype.prod_sum g).symm

theorem mw_term (c y : Word n) :
    Complex.I ^ wt y * (-1 : ℂ) ^ (dot c y).val
      = ∏ j, (Complex.I ^ (y j).val * (-1 : ℂ) ^ (c j * y j).val) := by
  rw [wt_eq_sum y, ← prod_pow_eq_pow_sum, dot, mw_chi_sum, ← prod_mul_distrib]

theorem mw_coord (b : ZMod 2) :
    ∑ a : ZMod 2, Complex.I ^ a.val * (-1 : ℂ) ^ (b * a).val = (1 + Complex.I) * (-Complex.I) ^ b.val := by
  rw [mw_sum_zmod2]
  rcases zmod2_cases b with rfl | rfl
  · rw [mul_zero, mul_one, mw_val_zero, mw_val_one]; ring
  · rw [mul_zero, mul_one, mw_val_zero, mw_val_one]; linear_combination Complex.I_sq

/-- `∑_y i^{wt y} (-1)^{c·y} = (1 + i)^n (-i)^{wt c}`. -/
theorem mw_inner (c : Word n) :
    ∑ y : Word n, Complex.I ^ wt y * (-1 : ℂ) ^ (dot c y).val
      = (1 + Complex.I) ^ n * (-Complex.I) ^ wt c := by
  calc ∑ y : Word n, Complex.I ^ wt y * (-1 : ℂ) ^ (dot c y).val
      = ∑ y : Word n, ∏ j, (Complex.I ^ (y j).val * (-1 : ℂ) ^ (c j * y j).val) :=
        sum_congr rfl fun y _ => mw_term c y
    _ = ∏ j, ∑ a : ZMod 2, Complex.I ^ a.val * (-1 : ℂ) ^ (c j * a).val :=
        mw_sum_prod fun j a => Complex.I ^ a.val * (-1 : ℂ) ^ (c j * a).val
    _ = ∏ j, ((1 + Complex.I) * (-Complex.I) ^ (c j).val) := prod_congr rfl fun j _ => mw_coord (c j)
    _ = (1 + Complex.I) ^ n * (-Complex.I) ^ wt c := by
        rw [prod_mul_distrib, Fin.prod_const, prod_pow_eq_pow_sum, ← wt_eq_sum]

/-- The MacWilliams identity at `(1, i)`: `W_{C^⊥}(1, i) · 2^k = (1 + i)^n · conj (W_C(1, i))`. -/
theorem macWilliams_I (C : Code n) :
    W (dual C) * 2 ^ dim C = (1 + Complex.I) ^ n * (starRingEnd ℂ) (W C) := by
  have hL : W (dual C) * 2 ^ dim C
      = ∑ y : Word n, Complex.I ^ wt y * ∑ c ∈ univ.filter (· ∈ C), (-1 : ℂ) ^ (dot c y).val := by
    rw [W_eq, sum_filter, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mw_char_sum]
    split_ifs <;> simp
  rw [hL]
  simp_rw [mul_sum]
  rw [sum_comm, sum_congr rfl fun c _ => mw_inner c, ← mul_sum, W_eq, map_sum]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [map_pow, Complex.conj_I]

/-! ## The cut space of a connected graph -/

/-- The row of the vertex-edge incidence matrix for the vertex `a`. -/
def mw_cutRow {v m : ℕ} (ends : Fin m → Fin v × Fin v) (a : Fin v) : Word m := fun e =>
  (if (ends e).1 = a then 1 else 0) + (if (ends e).2 = a then 1 else 0)

/-- The map `λ ↦ ∑_a λ_a δ_a` from vertex labellings to edge words. -/
noncomputable def mw_cutMap {v m : ℕ} (ends : Fin m → Fin v × Fin v) :
    (Fin v → ZMod 2) →ₗ[ZMod 2] Word m :=
  Fintype.linearCombination (ZMod 2) (mw_cutRow ends)

theorem mw_cutMap_apply {v m : ℕ} (ends : Fin m → Fin v × Fin v) (l : Fin v → ZMod 2) (e : Fin m) :
    mw_cutMap ends l e = l (ends e).1 + l (ends e).2 := by
  simp [mw_cutMap, mw_cutRow, Fintype.linearCombination_apply, Finset.sum_apply, mul_add,
    Finset.sum_add_distrib]

theorem mw_cutSpace_eq_range {v m : ℕ} (ends : Fin m → Fin v × Fin v) :
    cutSpace ends = LinearMap.range (mw_cutMap ends) := by
  rw [mw_cutMap, Fintype.range_linearCombination]
  rfl

theorem mw_zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert h
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

/-- For a connected graph, the kernel of `λ ↦ ∑_a λ_a δ_a` is spanned by the all-one labelling. -/
theorem mw_ker_cutMap {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 0 < v) (hconn : Connects ends univ) :
    LinearMap.ker (mw_cutMap ends) = Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)} := by
  ext l
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hl
    have hedge : ∀ e, l (ends e).1 = l (ends e).2 := fun e => by
      have h := congr_fun hl e
      rw [mw_cutMap_apply, Pi.zero_apply] at h
      exact mw_zmod2_eq_of_add_eq_zero h
    have hadj : ∀ a b, adjIn ends univ a b → l a = l b := by
      rintro a b ⟨e, -, h | h⟩
      · have h' := hedge e
        rw [h] at h'
        exact h'
      · have h' := hedge e
        rw [h] at h'
        exact h'.symm
    have hconst : ∀ a b, l a = l b := by
      intro a b
      obtain h := hconn a b
      induction h with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hadj _ _ hbc)
    refine ⟨l ⟨0, hv⟩, ?_⟩
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact hconst _ _
  · rintro ⟨c, rfl⟩
    ext e
    rw [mw_cutMap_apply]
    simp [zmod2_add_self]

/-- The cut space of a connected graph on `v ≥ 1` vertices has dimension `|V| - 1`. -/
theorem cutSpace_dim_of_pos {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 0 < v)
    (hconn : Connects ends univ) : dim (cutSpace ends) + 1 = v := by
  have hne : (fun _ => (1 : ZMod 2) : Fin v → ZMod 2) ≠ 0 := by
    intro h
    have h1 := congr_fun h ⟨0, hv⟩
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    exact h10 h1
  have hk : Module.finrank (ZMod 2) (LinearMap.ker (mw_cutMap ends)) = 1 := by
    rw [mw_ker_cutMap ends hv hconn]
    exact finrank_span_singleton hne
  have h := LinearMap.finrank_range_add_finrank_ker (mw_cutMap ends)
  rw [hk, Module.finrank_fin_fun] at h
  rw [dim, mw_cutSpace_eq_range]
  exact h

/-- Section 6.4: the cut space of a connected graph has dimension `|V| - 1`. -/
theorem cutSpace_dim {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 2 ≤ v) (hconn : Connects ends univ) :
    dim (cutSpace ends) + 1 = v :=
  cutSpace_dim_of_pos ends (by omega) hconn

end InfoSetsMod8.Formal
