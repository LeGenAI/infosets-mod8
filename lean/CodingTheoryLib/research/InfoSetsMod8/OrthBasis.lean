import CodingTheoryLib.research.InfoSetsMod8.CharVec

/-!
# Orthonormal bases of LCD codes with an odd-weight word (Lemma 2.3(a))

An LCD code containing a word of odd weight has a basis `g_1, …, g_k` with `g_l · g_m = δ_{lm}`. For every such
basis, `∑ g_l` is the characteristic vector, `W_C(1,i) = ∏ (1 + i^{wt g_l}) = 2^{k/2} e^{πi(k-2a)/4}`, and
`wt (∑ g_l) ≡ k + 2a (mod 4)`, where `a` is the number of `g_l` of weight `≡ 3 (mod 4)`.
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## Splitting off a nondegenerate subcode -/

/-- If `X ≤ C` is LCD, then `C = X ⊕ (C ∩ X^⊥)`. -/
theorem ob_split {C X : Code n} (hXC : X ≤ C) (hX : IsLCD X) :
    X ⊓ (C ⊓ dual X) = ⊥ ∧ X ⊔ (C ⊓ dual X) = C := by
  have hc := isCompl_dual_of_isLCD hX
  constructor
  · rw [eq_bot_iff]
    intro x hx
    have : x ∈ X ⊓ dual X := ⟨hx.1, hx.2.2⟩
    rwa [hc.inf_eq_bot] at this
  · have h := sup_inf_assoc_of_le (dual X) hXC
    rw [hc.sup_eq_top, top_inf_eq] at h
    rw [inf_comm, ← h]

/-- If `C` and `X ≤ C` are LCD, then so is `C ∩ X^⊥`. -/
theorem ob_compl_isLCD {C X : Code n} (hC : IsLCD C) (hXC : X ≤ C) (hX : IsLCD X) :
    IsLCD (C ⊓ dual X) := by
  obtain ⟨-, hsup⟩ := ob_split hXC hX
  rw [IsLCD, eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  refine eq_of_isLCD hC hy.1.1 fun c hc => ?_
  rw [← hsup] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
  rw [dot_add_right, dot_comm y a, dot_comm y b, hy.1.2 a ha, hy.2 b hb, add_zero]

/-- If `C` and `X ≤ C` are LCD, then `dim X + dim (C ∩ X^⊥) = dim C`. -/
theorem ob_dim_split {C X : Code n} (hXC : X ≤ C) (hX : IsLCD X) :
    dim X + dim (C ⊓ dual X) = dim C := by
  obtain ⟨hinf, hsup⟩ := ob_split hXC hX
  have := dim_sup_add_dim_inf X (C ⊓ dual X)
  rw [hsup, hinf, dim_bot] at this
  omega

theorem ob_dim_lt {D X : Code n} {x : Word n} (hxX : x ∈ X) (hxD : x ∈ D) (hx : dot x x = 1) :
    dim (D ⊓ dual X) < dim D := by
  unfold dim
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_left fun h => ?_
  have h' : x ∈ D ⊓ dual X := by rw [h]; exact hxD
  have h'' := h'.2 x hxX
  rw [hx] at h''
  exact one_ne_zero h''

theorem ob_mem_dual_span {S : Set (Word n)} {z : Word n} :
    z ∈ dual (Submodule.span (ZMod 2) S) ↔ ∀ s ∈ S, dot s z = 0 := by
  constructor
  · intro h s hs; exact h s (Submodule.subset_span hs)
  · intro h c hc
    induction hc using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact dot_zero_left z
    | add x y _ _ hx hy => rw [dot_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [dot_smul_left, hx, mul_zero]

/-! ## Dot products with linear combinations -/

theorem ob_dot_sum_left {ι : Type*} (s : Finset ι) (c : ι → ZMod 2) (g : ι → Word n) (y : Word n) :
    dot (∑ l ∈ s, c l • g l) y = ∑ l ∈ s, c l * dot (g l) y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, dot_add_left, dot_smul_left, ih]

theorem ob_dot_sum_right {ι : Type*} (s : Finset ι) (c : ι → ZMod 2) (g : ι → Word n) (x : Word n) :
    dot x (∑ l ∈ s, c l • g l) = ∑ l ∈ s, c l * dot x (g l) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, dot_add_right, dot_smul_right, ih]

theorem ob_dot_sum_left' {ι : Type*} (s : Finset ι) (g : ι → Word n) (y : Word n) :
    dot (∑ l ∈ s, g l) y = ∑ l ∈ s, dot (g l) y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, dot_add_left, ih]

theorem ob_dot_sum_right' {ι : Type*} (s : Finset ι) (g : ι → Word n) (x : Word n) :
    dot x (∑ l ∈ s, g l) = ∑ l ∈ s, dot x (g l) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, dot_add_right, ih]

/-! ## Orthonormal families -/

section Family

variable {ι : Type*} [Fintype ι]

/-- For an orthonormal family, `g_m · ∑ c_l g_l = c_m`. -/
theorem ob_dot_coeff (g : ι → Word n) (h1 : ∀ l, dot (g l) (g l) = 1)
    (h0 : ∀ l m, l ≠ m → dot (g l) (g m) = 0) (c : ι → ZMod 2) (m : ι) :
    dot (g m) (∑ l, c l • g l) = c m := by
  rw [ob_dot_sum_right, sum_eq_single m]
  · rw [h1, mul_one]
  · intro b _ hb; rw [h0 m b (Ne.symm hb), mul_zero]
  · intro h; exact absurd (mem_univ m) h

theorem ob_inj (g : ι → Word n) (h1 : ∀ l, dot (g l) (g l) = 1)
    (h0 : ∀ l m, l ≠ m → dot (g l) (g m) = 0) :
    Function.Injective (fun c : ι → ZMod 2 => ∑ l, c l • g l) := by
  intro a b h
  funext m
  have h' : dot (g m) (∑ l, a l • g l) = dot (g m) (∑ l, b l • g l) := congrArg (dot (g m)) h
  rwa [ob_dot_coeff g h1 h0, ob_dot_coeff g h1 h0] at h'

theorem ob_filter_eq_image [DecidableEq ι] {C : Code n} (g : ι → Word n)
    (hspan : Submodule.span (ZMod 2) (Set.range g) = C) :
    univ.filter (· ∈ C) = univ.image (fun c : ι → ZMod 2 => ∑ l, c l • g l) := by
  ext x
  rw [mem_filter, mem_image, ← hspan, Submodule.mem_span_range_iff_exists_fun]
  simp

/-- An orthonormal family spanning `C` has `dim C` elements. -/
theorem ob_card_eq [DecidableEq ι] {C : Code n} (g : ι → Word n) (h1 : ∀ l, dot (g l) (g l) = 1)
    (h0 : ∀ l m, l ≠ m → dot (g l) (g m) = 0) (hspan : Submodule.span (ZMod 2) (Set.range g) = C) :
    Fintype.card ι = dim C := by
  have h := card_code C
  rw [ob_filter_eq_image g hspan, card_image_of_injective _ (ob_inj g h1 h0), card_univ,
    Fintype.card_fun, ZMod.card] at h
  exact Nat.pow_right_injective le_rfl h

/-- The span of an orthonormal family is LCD. -/
theorem ob_isLCD_span (g : ι → Word n) (h1 : ∀ l, dot (g l) (g l) = 1)
    (h0 : ∀ l m, l ≠ m → dot (g l) (g m) = 0) :
    IsLCD (Submodule.span (ZMod 2) (Set.range g)) := by
  rw [IsLCD, eq_bot_iff]
  intro y hy
  have hyC : y ∈ Submodule.span (ZMod 2) (Set.range g) := hy.1
  have hyD : y ∈ dual (Submodule.span (ZMod 2) (Set.range g)) := hy.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hyC
  obtain ⟨c, rfl⟩ := hyC
  have hc : c = 0 := by
    funext m
    have := hyD (g m) (Submodule.subset_span ⟨m, rfl⟩)
    rwa [ob_dot_coeff g h1 h0] at this
  subst hc
  simp

/-- For an orthonormal family spanning `C`, `∑ g_l` is a characteristic vector of `C`. -/
theorem ob_charVec {C : Code n} (g : ι → Word n) (h1 : ∀ l, dot (g l) (g l) = 1)
    (h0 : ∀ l m, l ≠ m → dot (g l) (g m) = 0) (hspan : Submodule.span (ZMod 2) (Set.range g) = C) :
    IsCharVec C (∑ l, g l) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [← hspan]; exact Submodule.sum_mem _ fun l _ => Submodule.subset_span ⟨l, rfl⟩
  · rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hc
    obtain ⟨a, rfl⟩ := hc
    rw [ob_dot_sum_left univ a g, ob_dot_sum_left' univ g]
    simp only [ob_dot_coeff g h1 h0]
    refine sum_congr rfl fun l _ => ?_
    rcases zmod2_cases (a l) with h | h <;> simp [h]

/-- `i^{wt(∑ f_l)} = ∏ i^{wt f_l}` for pairwise orthogonal words. -/
theorem ob_I_pow_wt_sum {κ : Type*} (f : κ → Word n) (horth : ∀ a b, a ≠ b → dot (f a) (f b) = 0)
    (s : Finset κ) : Complex.I ^ wt (∑ l ∈ s, f l) = ∏ l ∈ s, Complex.I ^ wt (f l) := by
  induction s using Finset.induction_on with
  | empty => simp [wt_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, I_pow_wt_add_of_dot, ih]
    rw [ob_dot_sum_right']
    exact sum_eq_zero fun l hl => horth a l (fun h => ha (by rw [h]; exact hl))

/-- `wt(∑ f_l) ≡ ∑ wt f_l (mod 4)` for pairwise orthogonal words. -/
theorem ob_wt_sum_congr {κ : Type*} (f : κ → Word n) (horth : ∀ a b, a ≠ b → dot (f a) (f b) = 0)
    (s : Finset κ) : (wt (∑ l ∈ s, f l) : ℤ) ≡ ∑ l ∈ s, (wt (f l) : ℤ) [ZMOD 4] := by
  induction s using Finset.induction_on with
  | empty => simp [wt_zero, Int.ModEq]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hd : dot (f a) (∑ l ∈ s, f l) = 0 := by
      rw [ob_dot_sum_right']
      exact sum_eq_zero fun l hl => horth a l (fun h => ha (by rw [h]; exact hl))
    have h2 := wt_add (f a) (∑ l ∈ s, f l)
    have h3 := cast_card_inter (f a) (∑ l ∈ s, f l)
    rw [hd, ZMod.natCast_eq_zero_iff_even] at h3
    obtain ⟨j, hj⟩ := h3
    unfold Int.ModEq at ih ⊢
    omega

theorem ob_sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ t, f t = f 0 + f 1 := by
  have : (univ : Finset (ZMod 2)) = {0, 1} := by
    ext a; rcases zmod2_cases a with rfl | rfl <;> simp
  rw [this, sum_pair (show (0 : ZMod 2) ≠ 1 by decide)]

/-- `W_C(1,i) = ∏ (1 + i^{wt g_l})` for an orthonormal family spanning `C`. -/
theorem ob_W_prod [DecidableEq ι] {C : Code n} (g : ι → Word n) (h1 : ∀ l, dot (g l) (g l) = 1)
    (h0 : ∀ l m, l ≠ m → dot (g l) (g m) = 0) (hspan : Submodule.span (ZMod 2) (Set.range g) = C) :
    W C = ∏ l, (1 + Complex.I ^ wt (g l)) := by
  rw [W_eq, ob_filter_eq_image g hspan, sum_image fun a _ b _ h => ob_inj g h1 h0 h]
  have hfac : ∀ l, (1 + Complex.I ^ wt (g l)) = ∑ t : ZMod 2, Complex.I ^ wt (t • g l) := by
    intro l
    rw [ob_sum_zmod2]
    simp [wt_zero]
  rw [prod_congr rfl fun l _ => hfac l, Fintype.prod_sum]
  refine sum_congr rfl fun c _ => ?_
  refine ob_I_pow_wt_sum (fun l => c l • g l) (fun a b hab => ?_) univ
  show dot (c a • g a) (c b • g b) = 0
  rw [dot_smul_left, dot_smul_right, h0 a b hab, mul_zero, mul_zero]

end Family

/-! ## Orthonormal finite sets -/

/-- `B` is an orthonormal set of words. -/
def ob_ON (B : Finset (Word n)) : Prop :=
  (∀ b ∈ B, dot b b = 1) ∧ ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → dot b b' = 0

theorem ob_range_val (B : Finset (Word n)) : Set.range (fun b : B => (b : Word n)) = (B : Set (Word n)) := by
  ext x; simp

theorem ob_ON_val {B : Finset (Word n)} (hB : ob_ON B) :
    (∀ l : B, dot (l : Word n) l = 1) ∧ ∀ l m : B, l ≠ m → dot (l : Word n) m = 0 :=
  ⟨fun l => hB.1 l l.2, fun l m h => hB.2 l l.2 m m.2 (Subtype.coe_injective.ne h)⟩

theorem ob_isLCD_span_finset {B : Finset (Word n)} (hB : ob_ON B) :
    IsLCD (Submodule.span (ZMod 2) (B : Set (Word n))) := by
  have := ob_isLCD_span (fun l : B => (l : Word n)) (ob_ON_val hB).1 (ob_ON_val hB).2
  rwa [ob_range_val] at this

/-- Gluing an orthonormal basis of `X` and one of `D ∩ X^⊥`. -/
theorem ob_union {D : Code n} {A B : Finset (Word n)} (hA : ob_ON A)
    (hAD : Submodule.span (ZMod 2) (A : Set (Word n)) ≤ D) (hB : ob_ON B)
    (hBD : Submodule.span (ZMod 2) (B : Set (Word n)) = D ⊓ dual (Submodule.span (ZMod 2) (A : Set (Word n)))) :
    ob_ON (A ∪ B) ∧ Submodule.span (ZMod 2) ((A ∪ B : Finset (Word n)) : Set (Word n)) = D := by
  obtain ⟨-, hsup⟩ := ob_split hAD (ob_isLCD_span_finset hA)
  have hcross : ∀ a ∈ A, ∀ b ∈ B, dot a b = 0 := by
    intro a ha b hb
    have hb' : b ∈ D ⊓ dual (Submodule.span (ZMod 2) (A : Set (Word n))) := by
      rw [← hBD]; exact Submodule.subset_span (Finset.mem_coe.2 hb)
    exact hb'.2 a (Submodule.subset_span (Finset.mem_coe.2 ha))
  refine ⟨⟨fun b hb => ?_, fun b hb b' hb' hne => ?_⟩, ?_⟩
  · rcases mem_union.1 hb with h | h
    · exact hA.1 b h
    · exact hB.1 b h
  · rcases mem_union.1 hb with h | h <;> rcases mem_union.1 hb' with h' | h'
    · exact hA.2 b h b' h' hne
    · exact hcross b h b' h'
    · rw [dot_comm]; exact hcross b' h' b h
    · exact hB.2 b h b' h' hne
  · rw [coe_union, Submodule.span_union, hBD, hsup]

/-- An LCD code with a word `x` with `x · x = 1` has an orthonormal spanning set. -/
theorem ob_exists_ON (k : ℕ) : ∀ D : Code n, dim D ≤ k → IsLCD D → (∃ x ∈ D, dot x x = 1) →
    ∃ B : Finset (Word n), ob_ON B ∧ Submodule.span (ZMod 2) (B : Set (Word n)) = D := by
  induction k with
  | zero =>
    rintro D hk - ⟨x, hxD, hxx⟩
    exfalso
    have hD0 : D = ⊥ := dim_eq_zero.1 (by omega)
    rw [hD0, Submodule.mem_bot] at hxD
    rw [hxD, dot_zero_left] at hxx
    exact zero_ne_one hxx
  | succ k ih =>
    rintro D hk hD ⟨x, hxD, hxx⟩
    have hA : ob_ON ({x} : Finset (Word n)) := by
      refine ⟨fun b hb => ?_, fun b hb b' hb' hne => ?_⟩
      · rw [mem_singleton] at hb; rw [hb]; exact hxx
      · rw [mem_singleton] at hb hb'; exact absurd (hb.trans hb'.symm) hne
    have hAD : Submodule.span (ZMod 2) (({x} : Finset (Word n)) : Set (Word n)) ≤ D := by
      rw [coe_singleton, Submodule.span_le, Set.singleton_subset_iff]; exact hxD
    have hxA : x ∈ Submodule.span (ZMod 2) (({x} : Finset (Word n)) : Set (Word n)) :=
      Submodule.subset_span (by simp)
    have hD' : IsLCD (D ⊓ dual (Submodule.span (ZMod 2) (({x} : Finset (Word n)) : Set (Word n)))) :=
      ob_compl_isLCD hD hAD (ob_isLCD_span_finset hA)
    have hlt : dim (D ⊓ dual (Submodule.span (ZMod 2) (({x} : Finset (Word n)) : Set (Word n)))) ≤ k := by
      have := ob_dim_lt hxA hxD hxx; omega
    by_cases hodd : ∃ y ∈ D ⊓ dual (Submodule.span (ZMod 2) (({x} : Finset (Word n)) : Set (Word n))),
        dot y y = 1
    · obtain ⟨B, hB, hBspan⟩ := ih _ hlt hD' hodd
      exact ⟨_, ob_union hA hAD hB hBspan⟩
    · push_neg at hodd
      have heven : ∀ y ∈ D ⊓ dual (Submodule.span (ZMod 2) (({x} : Finset (Word n)) : Set (Word n))),
          dot y y = 0 := fun y hy => (zmod2_cases _).resolve_right (hodd y hy)
      by_cases hbot : D ⊓ dual (Submodule.span (ZMod 2) (({x} : Finset (Word n)) : Set (Word n))) = ⊥
      · refine ⟨_, ob_union (B := ∅) hA hAD ⟨by simp, by simp⟩ ?_⟩
        rw [coe_empty, Submodule.span_empty, hbot]
      · obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨f, hf, hef⟩ : ∃ f ∈ D ⊓ dual (Submodule.span (ZMod 2) (({x} : Finset (Word n)) : Set (Word n))),
            dot e f = 1 := by
          by_contra hcon
          push_neg at hcon
          exact he0 (eq_of_isLCD hD' he fun c hc => (zmod2_cases _).resolve_right (hcon c hc))
        have hxe : dot x e = 0 := he.2 x hxA
        have hxf : dot x f = 0 := hf.2 x hxA
        have hex : dot e x = 0 := by rw [dot_comm]; exact hxe
        have hfx : dot f x = 0 := by rw [dot_comm]; exact hxf
        have hee : dot e e = 0 := heven e he
        have hff : dot f f = 0 := heven f hf
        have hfe : dot f e = 1 := by rw [dot_comm]; exact hef
        have heD : e ∈ D := he.1
        have hfD : f ∈ D := hf.1
        have h11 : dot (x + e) (x + e) = 1 := by rw [dot_self_add, hxx, hee, add_zero]
        have h22 : dot (x + f) (x + f) = 1 := by rw [dot_self_add, hxx, hff, add_zero]
        have h12 : dot (x + e) (x + f) = 0 := by
          rw [dot_add_left, dot_add_right, dot_add_right, hxx, hxf, hex, hef]
          all_goals decide
        have h21 : dot (x + f) (x + e) = 0 := by rw [dot_comm]; exact h12
        have hzz : dot (x + e + f) (x + e + f) = 1 := by
          rw [dot_self_add, dot_self_add, hxx, hee, hff]
          all_goals decide
        have hz1 : dot (x + e) (x + e + f) = 0 := by
          rw [dot_add_right, h11, dot_add_left, hxf, hef]
          all_goals decide
        have hz2 : dot (x + f) (x + e + f) = 0 := by
          rw [dot_add_right, dot_add_right, dot_add_left, dot_add_left, dot_add_left, hxx, hxe, hxf, hfx,
            hfe, hff]
          all_goals decide
        have hA2 : ob_ON ({x + e, x + f} : Finset (Word n)) := by
          refine ⟨fun b hb => ?_, fun b hb b' hb' hbb => ?_⟩
          · rw [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl
            · exact h11
            · exact h22
          · rw [mem_insert, mem_singleton] at hb hb'
            rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl
            · exact absurd rfl hbb
            · exact h12
            · exact h21
            · exact absurd rfl hbb
        have hA2D : Submodule.span (ZMod 2) (({x + e, x + f} : Finset (Word n)) : Set (Word n)) ≤ D := by
          rw [Submodule.span_le]
          intro y hy
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · exact D.add_mem hxD heD
          · exact D.add_mem hxD hfD
        have hy1 : x + e ∈ Submodule.span (ZMod 2) (({x + e, x + f} : Finset (Word n)) : Set (Word n)) :=
          Submodule.subset_span (by simp)
        have hD'' : IsLCD (D ⊓ dual (Submodule.span (ZMod 2)
            (({x + e, x + f} : Finset (Word n)) : Set (Word n)))) :=
          ob_compl_isLCD hD hA2D (ob_isLCD_span_finset hA2)
        have hlt2 : dim (D ⊓ dual (Submodule.span (ZMod 2)
            (({x + e, x + f} : Finset (Word n)) : Set (Word n)))) ≤ k := by
          have := ob_dim_lt hy1 (D.add_mem hxD heD) h11; omega
        have hz : x + e + f ∈ D ⊓ dual (Submodule.span (ZMod 2)
            (({x + e, x + f} : Finset (Word n)) : Set (Word n))) := by
          refine Submodule.mem_inf.2 ⟨D.add_mem (D.add_mem hxD heD) hfD, ?_⟩
          rw [ob_mem_dual_span]
          intro s hs
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with rfl | rfl
          · exact hz1
          · exact hz2
        obtain ⟨B, hB, hBspan⟩ := ih _ hlt2 hD'' ⟨_, hz, hzz⟩
        exact ⟨_, ob_union hA2 hA2D hB hBspan⟩

/-! ## The Brown invariant of an orthonormal basis -/

theorem ob_wt_odd {x : Word n} (hx : dot x x = 1) : wt x % 2 = 1 := by
  have h := cast_wt x
  rw [hx, ← ZMod.natCast_mod] at h
  rcases Nat.mod_two_eq_zero_or_one (wt x) with h0 | h0
  · rw [h0, Nat.cast_zero] at h; exact absurd h (by decide)
  · exact h0

theorem ob_sqrt_two_mul_self : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  exact_mod_cast h

/-- `e^{πi/4} = (√2/2)(1 + i)`. -/
theorem ob_exp_quarter : Complex.exp ((Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / 4)
    = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  have : (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

/-- `e^{-πi/4} = (√2/2)(1 - i)`. -/
theorem ob_exp_neg_quarter : Complex.exp ((Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) / 4)
    = ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  have : (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

/-- `1 + i = √2 e^{πi/4}`. -/
theorem ob_one_add_I :
    1 + Complex.I = (Real.sqrt 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / 4) := by
  rw [ob_exp_quarter]
  push_cast
  linear_combination (-(1 + Complex.I) / 2) * ob_sqrt_two_mul_self

/-- `1 - i = √2 e^{-πi/4}`. -/
theorem ob_one_sub_I :
    1 - Complex.I = (Real.sqrt 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) / 4) := by
  rw [ob_exp_neg_quarter]
  push_cast
  linear_combination (-(1 - Complex.I) / 2) * ob_sqrt_two_mul_self

theorem ob_I_pow_mod_four (w : ℕ) : Complex.I ^ w = Complex.I ^ (w % 4) := by
  conv_lhs => rw [← Nat.div_add_mod w 4, pow_add, pow_mul]
  rw [Complex.I_pow_four, one_pow, one_mul]

/-- For odd `w`, `1 + i^w = √2 e^{±πi/4}`, with sign `-` iff `w ≡ 3 (mod 4)`. -/
theorem ob_factor (w : ℕ) (hw : w % 2 = 1) :
    1 + Complex.I ^ w = (Real.sqrt 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I *
      (((if w % 4 = 3 then -1 else 1 : ℤ)) : ℂ) / 4) := by
  rw [ob_I_pow_mod_four]
  have h : w % 4 = 1 ∨ w % 4 = 3 := by omega
  rcases h with h | h
  · rw [h, if_neg (show ¬ (1 : ℕ) = 3 by norm_num), pow_one]
    exact ob_one_add_I
  · rw [h, if_pos (rfl : (3 : ℕ) = 3),
      show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul], ← sub_eq_add_neg]
    exact ob_one_sub_I

theorem ob_sum_sign {k : ℕ} (p : Fin k → Prop) [DecidablePred p] :
    ∑ l, (if p l then (-1 : ℤ) else 1) = (k : ℤ) - 2 * ((univ.filter p).card : ℤ) := by
  have h : ∀ l, (if p l then (-1 : ℤ) else 1) = 1 - 2 * (if p l then 1 else 0) := by
    intro l; split_ifs <;> norm_num
  rw [sum_congr rfl fun l _ => h l, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

/-- `∏ (1 + i^{w_l}) = 2^{k/2} e^{πi(k-2a)/4}` for odd `w_l`, `a = #{l : w_l ≡ 3 (mod 4)}`. -/
theorem ob_prod_factor (k : ℕ) (w : Fin k → ℕ) (hw : ∀ l, w l % 2 = 1) :
    ∏ l, (1 + Complex.I ^ w l) = (Real.sqrt 2 : ℂ) ^ k * Complex.exp ((Real.pi : ℂ) * Complex.I
        * (((k : ℤ) - 2 * ((univ.filter fun l => w l % 4 = 3).card : ℤ) : ℤ) : ℂ) / 4) := by
  rw [prod_congr rfl fun l _ => ob_factor (w l) (hw l), prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, ← Complex.exp_sum, ← ob_sum_sign, Int.cast_sum, mul_sum, Finset.sum_div]

/-- `∑ w_l ≡ k + 2a (mod 4)` for odd `w_l`, `a = #{l : w_l ≡ 3 (mod 4)}`. -/
theorem ob_wt_sum_mod4 (k : ℕ) (w : Fin k → ℕ) (hw : ∀ l, w l % 2 = 1) :
    (∑ l, (w l : ℤ)) ≡ k + 2 * ((univ.filter fun l => w l % 4 = 3).card : ℤ) [ZMOD 4] := by
  have h : ∀ l, (w l : ℤ) = 4 * ((w l : ℤ) / 4) + (1 + 2 * (if w l % 4 = 3 then 1 else 0)) := by
    intro l
    have := hw l
    split_ifs with h3 <;> omega
  rw [sum_congr rfl fun l _ => h l]
  simp only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  unfold Int.ModEq
  omega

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
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxC, hx⟩ := hodd
    have hxx : dot x x = 1 := by
      rw [← cast_wt, ← ZMod.natCast_mod, hx, Nat.cast_one]
    obtain ⟨B, hB, hspan⟩ := ob_exists_ON (dim C) C le_rfl hC ⟨x, hxC, hxx⟩
    obtain ⟨h1, h0⟩ := ob_ON_val hB
    have hspan' : Submodule.span (ZMod 2) (Set.range (fun l : B => (l : Word n))) = C := by
      rw [ob_range_val, hspan]
    have hmem : ∀ b : B, (b : Word n) ∈ C := fun b => by
      rw [← hspan]; exact Submodule.subset_span (Finset.mem_coe.2 b.2)
    have hcard : Fintype.card B = dim C := ob_card_eq _ h1 h0 hspan'
    let e := Fintype.equivFinOfCardEq hcard
    have hr : Set.range (fun i => ((e.symm i : B) : Word n)) = (B : Set (Word n)) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩; exact Finset.mem_coe.2 (e.symm i).2
      · intro hy; exact ⟨e ⟨y, Finset.mem_coe.1 hy⟩, by simp⟩
    refine ⟨fun i => (e.symm i : Word n), fun i => hmem (e.symm i), ?_, fun i j => ?_⟩
    · rw [hr, hspan]
    · split_ifs with hij
      · subst hij; exact h1 (e.symm i)
      · exact h0 (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))
  · intro g _ hspan horth
    have h1 : ∀ l, dot (g l) (g l) = 1 := fun l => by simpa using horth l l
    have h0 : ∀ l m, l ≠ m → dot (g l) (g m) = 0 := fun l m h => by simpa [h] using horth l m
    have hW := ob_W_prod g h1 h0 hspan
    refine ⟨ob_charVec g h1 h0 hspan, hW, ?_, ?_⟩
    · rw [hW]
      exact ob_prod_factor (dim C) (fun l => wt (g l)) (fun l => ob_wt_odd (h1 l))
    · exact (ob_wt_sum_congr g h0 univ).trans
        (ob_wt_sum_mod4 (dim C) (fun l => wt (g l)) (fun l => ob_wt_odd (h1 l)))

end InfoSetsMod8.Formal
