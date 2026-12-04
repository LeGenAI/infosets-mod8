import CodingTheoryLib.research.InfoSetsMod8.Defs

/-!
# Basic facts: the dot product, duals, hulls, weights, `W_C(1,i)`

Infrastructure for the proofs of `papers/infosets_mod8/paper.tex`; see `Defs.lean` for the definitions.
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## Words over `F_2` -/

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2_ne_zero {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

theorem word_neg (x : Word n) : -x = x := by
  ext i; exact ZMod.neg_eq_self_mod_two _

theorem word_sub (x y : Word n) : x - y = x + y := by
  rw [sub_eq_add_neg, word_neg]

theorem word_add_self (x : Word n) : x + x = 0 := by
  rw [← word_sub, sub_self]

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

/-! ## The dot product -/

theorem dot_comm (x y : Word n) : dot x y = dot y x := by
  simp [dot, mul_comm]

theorem dot_add_left (x y z : Word n) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_add_right (x y z : Word n) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_smul_left (a : ZMod 2) (x y : Word n) : dot (a • x) y = a * dot x y := by
  simp [dot, mul_sum, mul_assoc]

theorem dot_smul_right (a : ZMod 2) (x y : Word n) : dot x (a • y) = a * dot x y := by
  simp [dot, mul_sum, mul_left_comm]

@[simp] theorem dot_zero_left (x : Word n) : dot 0 x = 0 := by simp [dot]

@[simp] theorem dot_zero_right (x : Word n) : dot x 0 = 0 := by simp [dot]

theorem dot_single_left (j : Fin n) (x : Word n) : dot (Pi.single j 1) x = x j := by
  simp [dot, Pi.single_apply]

theorem dot_single_right (j : Fin n) (x : Word n) : dot x (Pi.single j 1) = x j := by
  rw [dot_comm, dot_single_left]

theorem dot_sub_left (x y z : Word n) : dot (x - y) z = dot x z + dot y z := by
  rw [word_sub, dot_add_left]

theorem dot_sub_right (x y z : Word n) : dot x (y - z) = dot x y + dot x z := by
  rw [word_sub, dot_add_right]

/-- The dot product as a bilinear form. -/
def dotForm : LinearMap.BilinForm (ZMod 2) (Word n) :=
  LinearMap.mk₂ (ZMod 2) dot dot_add_left dot_smul_left dot_add_right dot_smul_right

@[simp] theorem dotForm_apply (x y : Word n) : dotForm x y = dot x y := rfl

theorem dotForm_isRefl : (dotForm : LinearMap.BilinForm (ZMod 2) (Word n)).IsRefl := by
  intro x y h
  simpa [dot_comm] using h

theorem dotForm_nondegenerate : (dotForm : LinearMap.BilinForm (ZMod 2) (Word n)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · ext j; simpa [dot_single_right] using hx (Pi.single j 1)
  · ext j; simpa [dot_single_left] using hy (Pi.single j 1)

theorem mem_dual {C : Code n} {y : Word n} : y ∈ dual C ↔ ∀ x ∈ C, dot x y = 0 := Iff.rfl

theorem dual_eq_orthogonal (C : Code n) : dual C = dotForm.orthogonal C := by
  ext y
  simp only [mem_dual, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.IsOrtho, dotForm_apply]

theorem finrank_word : finrank (ZMod 2) (Word n) = n := by
  simp

theorem dim_add_dim_dual (C : Code n) : dim C + dim (dual C) = n := by
  have h := LinearMap.BilinForm.finrank_orthogonal dotForm_nondegenerate C
  have hle : finrank (ZMod 2) C ≤ finrank (ZMod 2) (Word n) := Submodule.finrank_le C
  rw [finrank_word] at h hle
  unfold dim; rw [dual_eq_orthogonal, h]
  omega

theorem dual_dual (C : Code n) : dual (dual C) = C := by
  rw [dual_eq_orthogonal, dual_eq_orthogonal]
  exact LinearMap.BilinForm.orthogonal_orthogonal dotForm_nondegenerate dotForm_isRefl C

theorem dual_anti {C D : Code n} (h : C ≤ D) : dual D ≤ dual C :=
  fun _ hy x hx => hy x (h hx)

theorem mem_dual_comm {C : Code n} {x y : Word n} (hx : x ∈ C) (hy : y ∈ dual C) : dot y x = 0 := by
  rw [dot_comm]; exact hy x hx

theorem dual_bot : dual (⊥ : Code n) = ⊤ := by
  ext y; simp [mem_dual]

theorem dual_top : dual (⊤ : Code n) = ⊥ := by
  rw [← dual_bot, dual_dual]

/-! ## Hulls -/

theorem mem_hull {C : Code n} {x : Word n} : x ∈ hull C ↔ x ∈ C ∧ ∀ c ∈ C, dot c x = 0 := Iff.rfl

theorem hull_le (C : Code n) : hull C ≤ C := inf_le_left

theorem hull_le_dual (C : Code n) : hull C ≤ dual C := inf_le_right

theorem hull_dual (C : Code n) : hull (dual C) = hull C := by
  simp only [hull, dual_dual, inf_comm]

theorem dot_hull_left {C : Code n} {x c : Word n} (hx : x ∈ hull C) (hc : c ∈ C) : dot x c = 0 := by
  rw [dot_comm]; exact hx.2 c hc

theorem dot_hull_right {C : Code n} {x c : Word n} (hx : x ∈ hull C) (hc : c ∈ C) : dot c x = 0 :=
  hx.2 c hc

/-! ## Weights -/

theorem zmod2_val_le_one (a : ZMod 2) : a.val ≤ 1 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem mem_supp {x : Word n} {i : Fin n} : i ∈ supp x ↔ x i ≠ 0 := by
  simp [supp]

theorem mem_supp' {x : Word n} {i : Fin n} : i ∈ supp x ↔ x i = 1 := by
  rw [mem_supp, zmod2_ne_zero]

theorem not_mem_supp {x : Word n} {i : Fin n} : i ∉ supp x ↔ x i = 0 := by
  rw [mem_supp, not_not]

theorem val_eq_ite (a : ZMod 2) : a.val = if a ≠ 0 then 1 else 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem wt_eq_sum (x : Word n) : wt x = ∑ i, (x i).val := by
  simp only [wt, supp, card_filter, val_eq_ite]

theorem card_inter_eq_sum (x y : Word n) : (supp x ∩ supp y).card = ∑ i, (x i).val * (y i).val := by
  have : supp x ∩ supp y = univ.filter (fun i => x i ≠ 0 ∧ y i ≠ 0) := by
    ext i; simp [supp]
  rw [this, card_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (x i) with h | h <;> rcases zmod2_cases (y i) with h' | h' <;> rw [h, h'] <;> decide

theorem val_add_zmod2 (a b : ZMod 2) : (a + b).val + 2 * (a.val * b.val) = a.val + b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

/-- `wt(x + y) = wt(x) + wt(y) - 2|x ∩ y|`, equation (2). -/
theorem wt_add (x y : Word n) : wt (x + y) + 2 * (supp x ∩ supp y).card = wt x + wt y := by
  rw [wt_eq_sum, wt_eq_sum, wt_eq_sum, card_inter_eq_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => val_add_zmod2 (x i) (y i)

theorem cast_card_inter (x y : Word n) : ((supp x ∩ supp y).card : ZMod 2) = dot x y := by
  rw [card_inter_eq_sum, dot]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  simp [ZMod.natCast_val, ZMod.cast_id]

theorem cast_wt (x : Word n) : (wt x : ZMod 2) = dot x x := by
  have := cast_card_inter x x
  rwa [inter_self] at this

theorem wt_add_mod_two (x y : Word n) : wt (x + y) % 2 = (wt x + wt y) % 2 := by
  have := wt_add x y
  omega

theorem neg_one_pow_card_inter (x y : Word n) :
    ((-1 : ℂ) ^ (supp x ∩ supp y).card) = if dot x y = 0 then 1 else -1 := by
  rw [← cast_card_inter]
  rcases Nat.even_or_odd (supp x ∩ supp y).card with h | h
  · rw [h.neg_one_pow, if_pos]
    exact (ZMod.natCast_eq_zero_iff_even).2 h
  · rw [h.neg_one_pow, if_neg]
    rw [ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]; exact h

theorem I_pow_add_two_mul (a m : ℕ) : Complex.I ^ (a + 2 * m) = Complex.I ^ a * (-1) ^ m := by
  rw [pow_add, pow_mul, Complex.I_sq]

/-- `i^{wt(x+y)} = i^{wt x} i^{wt y} (-1)^{x·y}`. -/
theorem I_pow_wt_add (x y : Word n) :
    Complex.I ^ wt (x + y) = Complex.I ^ wt x * Complex.I ^ wt y * (if dot x y = 0 then 1 else -1) := by
  have h := wt_add x y
  have h2 : Complex.I ^ (wt (x + y) + 2 * (supp x ∩ supp y).card) = Complex.I ^ (wt x + wt y) := by rw [h]
  rw [I_pow_add_two_mul, pow_add, neg_one_pow_card_inter] at h2
  split_ifs at h2 ⊢ with hd
  · simpa using h2
  · have : Complex.I ^ wt (x + y) = -(Complex.I ^ wt x * Complex.I ^ wt y) := by
      rw [← h2]; ring
    rw [this]; ring

theorem I_pow_wt_add_of_dot (x y : Word n) (h : dot x y = 0) :
    Complex.I ^ wt (x + y) = Complex.I ^ wt x * Complex.I ^ wt y := by
  rw [I_pow_wt_add, if_pos h, mul_one]

/-! ## Sums over a code -/

theorem W_eq (C : Code n) : W C = ∑ c ∈ univ.filter (· ∈ C), Complex.I ^ wt c := by
  unfold W; rfl

theorem mem_filter_code {C : Code n} {c : Word n} : c ∈ univ.filter (· ∈ C) ↔ c ∈ C := by
  simp

/-- A sum over `C = A ⊕ B` is a double sum. -/
theorem sum_code_of_sup {β : Type*} [AddCommMonoid β] (A B C : Code n) (hinf : A ⊓ B = ⊥)
    (hsup : A ⊔ B = C) (f : Word n → β) :
    ∑ c ∈ univ.filter (· ∈ C), f c
      = ∑ a ∈ univ.filter (· ∈ A), ∑ b ∈ univ.filter (· ∈ B), f (a + b) := by
  rw [← sum_product' (f := fun a b => f (a + b))]
  have hinj : Set.InjOn (fun p : Word n × Word n => p.1 + p.2)
      ((univ.filter (· ∈ A)) ×ˢ (univ.filter (· ∈ B)) : Finset _) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq] at hab hab'
    simp only at h
    have hmem : a - a' ∈ A ⊓ B := by
      refine ⟨A.sub_mem hab.1 hab'.1, ?_⟩
      have : a - a' = b' - b := by rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
      rw [this]; exact B.sub_mem hab'.2 hab.2
    rw [hinf, Submodule.mem_bot, sub_eq_zero] at hmem
    subst hmem
    simp only [Prod.mk.injEq, true_and]
    exact add_left_cancel h
  rw [← sum_image hinj]
  congr 1
  ext c
  simp only [mem_image, mem_product, mem_filter, mem_univ, true_and, Prod.exists]
  rw [← hsup, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

/-- `W` is multiplicative on orthogonal direct sums. -/
theorem W_of_orth_sup (A B C : Code n) (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = C)
    (horth : ∀ a ∈ A, ∀ b ∈ B, dot a b = 0) : W C = W A * W B := by
  rw [W_eq, W_eq, W_eq, sum_code_of_sup A B C hinf hsup, sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [I_pow_wt_add_of_dot _ _ (horth a (mem_filter_code.1 ha) b (mem_filter_code.1 hb))]

theorem card_code (C : Code n) : (univ.filter (· ∈ C)).card = 2 ^ dim C := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := C)
  rw [ZMod.card] at h
  rw [dim, ← h, Fintype.card_subtype]

theorem W_bot : W (⊥ : Code n) = 1 := by
  rw [W_eq]
  have : univ.filter (· ∈ (⊥ : Code n)) = {0} := by
    ext c; simp
  rw [this, sum_singleton]
  have : wt (0 : Word n) = 0 := by simp [wt, supp]
  rw [this, pow_zero]

theorem mem_span_single {w x : Word n} : x ∈ Submodule.span (ZMod 2) {w} ↔ x = 0 ∨ x = w := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases zmod2_cases a with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

theorem wt_zero : wt (0 : Word n) = 0 := by simp [wt, supp]

theorem wt_eq_zero {x : Word n} : wt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    by_contra hi
    have : i ∈ supp x := mem_supp.2 hi
    rw [wt, card_eq_zero] at h
    rw [h] at this; simp at this
  · rintro rfl; exact wt_zero

theorem W_span_single {w : Word n} (hw : w ≠ 0) :
    W (Submodule.span (ZMod 2) {w}) = 1 + Complex.I ^ wt w := by
  rw [W_eq]
  have : univ.filter (· ∈ Submodule.span (ZMod 2) {w}) = {0, w} := by
    ext c; simp [mem_span_single]
  rw [this, sum_pair (Ne.symm hw), wt_zero, pow_zero]

theorem dim_span_single {w : Word n} (hw : w ≠ 0) : dim (Submodule.span (ZMod 2) {w}) = 1 :=
  finrank_span_singleton hw

theorem dim_sup_add_dim_inf (A B : Code n) : dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B :=
  Submodule.finrank_sup_add_finrank_inf_eq A B

theorem dim_le_of_le {A B : Code n} (h : A ≤ B) : dim A ≤ dim B :=
  Submodule.finrank_mono h

theorem dim_le_n (A : Code n) : dim A ≤ n := by
  have := Submodule.finrank_le A
  rwa [finrank_word] at this

theorem eq_of_le_of_dim_le {A B : Code n} (h : A ≤ B) (h' : dim B ≤ dim A) : A = B :=
  Submodule.eq_of_le_of_finrank_le h h'

theorem dim_eq_zero {A : Code n} : dim A = 0 ↔ A = ⊥ :=
  Submodule.finrank_eq_zero

theorem dim_bot : dim (⊥ : Code n) = 0 := finrank_bot _ _

end InfoSetsMod8.Formal
