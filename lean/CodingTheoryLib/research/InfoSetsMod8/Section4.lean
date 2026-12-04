import CodingTheoryLib.research.InfoSetsMod8.Brown

/-!
# Puncturing and shortening (Section 4 of the paper): general facts and Lemma 4.1

Deleting a coordinate `j` (`del j`), its effect on inner products and weights (equation (5) of the paper), the
transport of hulls, characteristic vectors, `W` and the right-hand side of (2) along `del j` for codes vanishing at
`j`, and Lemma 4.1 (a coordinate in the support of the hull).
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## Deleting a coordinate -/

theorem mem_zeroAt {j : Fin n} {x : Word n} : x ∈ zeroAt j ↔ x j = 0 := by
  rw [zeroAt, LinearMap.mem_ker]; rfl

theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_cases a with rfl | rfl <;> rfl

theorem val_one_zmod2 : (1 : ZMod 2).val = 1 := rfl

theorem dot_del (j : Fin (n + 1)) (x y : Word (n + 1)) :
    dot x y = x j * y j + dot (del j x) (del j y) := by
  unfold dot del; rw [Fin.sum_univ_succAbove _ j]

theorem dot_del' (j : Fin (n + 1)) (x y : Word (n + 1)) :
    dot (del j x) (del j y) = dot x y + x j * y j := by
  rw [dot_del j x y, add_comm (x j * y j), add_assoc, zmod2_add_self, add_zero]

theorem dot_del_of_zero {j : Fin (n + 1)} {x : Word (n + 1)} (hx : x j = 0) (y : Word (n + 1)) :
    dot (del j x) (del j y) = dot x y := by
  rw [dot_del', hx, zero_mul, add_zero]

theorem dot_del_of_zero' {j : Fin (n + 1)} (x : Word (n + 1)) {y : Word (n + 1)} (hy : y j = 0) :
    dot (del j x) (del j y) = dot x y := by
  rw [dot_del', hy, mul_zero, add_zero]

theorem wt_del (j : Fin (n + 1)) (x : Word (n + 1)) : wt x = (x j).val + wt (del j x) := by
  rw [wt_eq_sum, wt_eq_sum, Fin.sum_univ_succAbove _ j]; rfl

theorem wt_del_of_zero {j : Fin (n + 1)} {x : Word (n + 1)} (h : x j = 0) : wt (del j x) = wt x := by
  rw [wt_del j x, h, ZMod.val_zero, zero_add]

theorem wt_del_of_one {j : Fin (n + 1)} {x : Word (n + 1)} (h : x j = 1) : wt (del j x) + 1 = wt x := by
  rw [wt_del j x, h, val_one_zmod2, add_comm]

theorem del_add (j : Fin (n + 1)) (x y : Word (n + 1)) : del j (x + y) = del j x + del j y := rfl

theorem del_zero (j : Fin (n + 1)) : del j (0 : Word (n + 1)) = 0 := rfl

theorem del_sub (j : Fin (n + 1)) (x y : Word (n + 1)) : del j (x - y) = del j x - del j y := rfl

theorem eq_of_del_eq_zero {j : Fin (n + 1)} {x : Word (n + 1)} (h : del j x = 0) :
    x = 0 ∨ x = Pi.single j 1 := by
  rcases zmod2_cases (x j) with h0 | h1
  · left
    ext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · exact h0
    · exact congrFun h k
  · right
    ext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · rw [h1, Pi.single_eq_same]
    · rw [Pi.single_apply, if_neg (Fin.succAbove_ne j k)]; exact congrFun h k

theorem wt_single (j : Fin n) : wt (Pi.single j 1 : Word n) = 1 := by
  rw [wt, supp]
  have : univ.filter (fun i => (Pi.single j 1 : Word n) i ≠ 0) = {j} := by
    ext i; simp [Pi.single_apply]
  rw [this, card_singleton]

theorem del_injOn {D : Code (n + 1)} {j : Fin (n + 1)} (h : ∀ x ∈ D, del j x = 0 → x = 0) :
    ∀ x, x ∈ D → ∀ x', x' ∈ D → del j x = del j x' → x = x' := by
  intro x hx x' hx' hxx
  have : x - x' = 0 := h _ (D.sub_mem hx hx') (by rw [del_sub, hxx, sub_self])
  exact sub_eq_zero.1 this

theorem del_inj_of_zeroAt {D : Code (n + 1)} {j : Fin (n + 1)} (hD : D ≤ zeroAt j) :
    ∀ x ∈ D, del j x = 0 → x = 0 := fun x hx h => by
  rcases eq_of_del_eq_zero h with h' | h'
  · exact h'
  · have := mem_zeroAt.1 (hD hx)
    rw [h', Pi.single_eq_same] at this
    exact absurd this one_ne_zero

theorem del_inj_of_not_mem {D : Code (n + 1)} {j : Fin (n + 1)}
    (hj : (Pi.single j 1 : Word (n + 1)) ∉ D) : ∀ x ∈ D, del j x = 0 → x = 0 := fun x hx h => by
  rcases eq_of_del_eq_zero h with h' | h'
  · exact h'
  · rw [h'] at hx; exact absurd hx hj

theorem mem_map_del {D : Code (n + 1)} {j : Fin (n + 1)} {y : Word n} :
    y ∈ D.map (delLin j) ↔ ∃ x ∈ D, del j x = y := by
  rw [Submodule.mem_map]; rfl

theorem dim_map_del {D : Code (n + 1)} {j : Fin (n + 1)} (h : ∀ x ∈ D, del j x = 0 → x = 0) :
    dim (D.map (delLin j)) = dim D := by
  unfold dim
  have e : D.map (delLin j) = LinearMap.range ((delLin j).comp D.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [e, LinearMap.finrank_range_of_inj]
  intro a b hab
  exact Subtype.ext (del_injOn h a.1 a.2 b.1 b.2 hab)

theorem sum_filter_del {β : Type*} [AddCommMonoid β] {j : Fin (n + 1)} {P : Word n → Prop}
    {Q : Word (n + 1) → Prop} [DecidablePred P] [DecidablePred Q] (hPQ : ∀ y, P y ↔ ∃ x, Q x ∧ del j x = y)
    (hinj : ∀ x, Q x → ∀ x', Q x' → del j x = del j x' → x = x') (g : Word n → β) :
    ∑ y ∈ univ.filter P, g y = ∑ x ∈ univ.filter Q, g (del j x) := by
  rw [← sum_image (f := g) (g := del j)
    (fun x hx x' hx' h => hinj x (mem_filter.1 hx).2 x' (mem_filter.1 hx').2 h)]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_image, hPQ]

/-! ## Transport along `del j` for codes vanishing at `j` -/

section Transport

variable {D : Code (n + 1)} {j : Fin (n + 1)}

theorem hull_map_del (hD : D ≤ zeroAt j) : hull (D.map (delLin j)) = (hull D).map (delLin j) := by
  ext y
  rw [mem_map_del]
  constructor
  · rintro ⟨hy, hy2⟩
    obtain ⟨x, hx, rfl⟩ := mem_map_del.1 hy
    refine ⟨x, ⟨hx, fun c hc => ?_⟩, rfl⟩
    rw [← dot_del_of_zero (mem_zeroAt.1 (hD hc))]
    exact hy2 _ (mem_map_del.2 ⟨c, hc, rfl⟩)
  · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
    refine ⟨mem_map_del.2 ⟨x, hx, rfl⟩, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_map_del.1 hc'
    rw [dot_del_of_zero (mem_zeroAt.1 (hD hc))]
    exact hx2 c hc

theorem isCharVec_map_del_iff (hD : D ≤ zeroAt j) (r' : Word n) :
    IsCharVec (D.map (delLin j)) r' ↔ ∃ r, IsCharVec D r ∧ del j r = r' := by
  constructor
  · rintro ⟨hr', h⟩
    obtain ⟨r, hr, rfl⟩ := mem_map_del.1 hr'
    refine ⟨r, ⟨hr, fun c hc => ?_⟩, rfl⟩
    have := h _ (mem_map_del.2 ⟨c, hc, rfl⟩)
    rwa [dot_del_of_zero (mem_zeroAt.1 (hD hr)), dot_del_of_zero (mem_zeroAt.1 (hD hc))] at this
  · rintro ⟨r, ⟨hr, h⟩, rfl⟩
    refine ⟨mem_map_del.2 ⟨r, hr, rfl⟩, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_map_del.1 hc'
    rw [dot_del_of_zero (mem_zeroAt.1 (hD hr)), dot_del_of_zero (mem_zeroAt.1 (hD hc))]
    exact h c hc

theorem W_map_del (hD : D ≤ zeroAt j) : W (D.map (delLin j)) = W D := by
  rw [W_eq, W_eq, sum_filter_del (Q := (· ∈ D)) (fun y => mem_map_del)
    (del_injOn (del_inj_of_zeroAt hD))]
  refine sum_congr rfl fun x hx => ?_
  rw [wt_del_of_zero (mem_zeroAt.1 (hD (mem_filter_code.1 hx)))]

theorem sum_wt_charVec_map_del (hD : D ≤ zeroAt j) :
    ∑ r ∈ univ.filter (IsCharVec (D.map (delLin j))), (wt r : ℤ)
      = ∑ r ∈ univ.filter (IsCharVec D), (wt r : ℤ) := by
  rw [sum_filter_del (Q := IsCharVec D) (isCharVec_map_del_iff hD)
    (fun x hx x' hx' => del_injOn (del_inj_of_zeroAt hD) x hx.1 x' hx'.1)]
  refine sum_congr rfl fun r hr => ?_
  rw [wt_del_of_zero (mem_zeroAt.1 (hD (mem_filter.1 hr).2.1))]

theorem doublyEven_map_del_iff (hD : D ≤ zeroAt j) : DoublyEven (D.map (delLin j)) ↔ DoublyEven D := by
  constructor
  · intro h x hx
    rw [← wt_del_of_zero (mem_zeroAt.1 (hD hx))]
    exact h _ (mem_map_del.2 ⟨x, hx, rfl⟩)
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := mem_map_del.1 hy
    rw [wt_del_of_zero (mem_zeroAt.1 (hD hx))]
    exact h x hx

theorem dim_hull_map_del (hD : D ≤ zeroAt j) : dim (hull (D.map (delLin j))) = dim (hull D) := by
  rw [hull_map_del hD, dim_map_del (del_inj_of_zeroAt ((hull_le D).trans hD))]

theorem de_hull_map_del_iff (hD : D ≤ zeroAt j) :
    DoublyEven (hull (D.map (delLin j))) ↔ DoublyEven (hull D) := by
  rw [hull_map_del hD]; exact doublyEven_map_del_iff ((hull_le D).trans hD)

end Transport

theorem eps_of_de {C : Code n} (h : DoublyEven (hull C)) : eps C = 1 := by
  unfold eps; rw [if_pos h]

theorem eps_of_not_de {C : Code n} (h : ¬ DoublyEven (hull C)) : eps C = 0 := by
  unfold eps; rw [if_neg h]

/-- The right-hand side of equation (2) of the paper. -/
noncomputable def Fsum (C : Code n) (β : ℤ) : ℤ :=
  2 ^ dim (hull C) * (1 + (dim C : ℤ)) - (∑ r ∈ univ.filter (IsCharVec C), (wt r : ℤ))
    + 4 * eps C * binom (gammaOf C β + 1) (2 - (dim (hull C) : ℤ))

section Transport2

variable {D : Code (n + 1)} {j : Fin (n + 1)}

theorem eps_map_del (hD : D ≤ zeroAt j) : eps (D.map (delLin j)) = eps D := by
  by_cases h : DoublyEven (hull D)
  · rw [eps_of_de h, eps_of_de ((de_hull_map_del_iff hD).2 h)]
  · rw [eps_of_not_de h, eps_of_not_de (fun h' => h ((de_hull_map_del_iff hD).1 h'))]

theorem gammaOf_map_del (hD : D ≤ zeroAt j) (β : ℤ) : gammaOf (D.map (delLin j)) β = gammaOf D β := by
  unfold gammaOf; rw [dim_map_del (del_inj_of_zeroAt hD), dim_hull_map_del hD]

theorem isBrown_map_del_iff (hD : D ≤ zeroAt j) (β : ℤ) : IsBrown (D.map (delLin j)) β ↔ IsBrown D β := by
  rw [IsBrown, IsBrown, W_map_del hD, dim_map_del (del_inj_of_zeroAt hD), dim_hull_map_del hD]

theorem Fsum_map_del (hD : D ≤ zeroAt j) (β : ℤ) : Fsum (D.map (delLin j)) β = Fsum D β := by
  unfold Fsum
  rw [gammaOf_map_del hD, eps_map_del hD, sum_wt_charVec_map_del hD, dim_map_del (del_inj_of_zeroAt hD),
    dim_hull_map_del hD]

end Transport2

/-! ## Lemma 4.1 -/

/-- Splitting `D` at a coordinate `j` where some `w ∈ D` has `w_j = 1`. -/
theorem split_at {D : Code n} {j : Fin n} {w : Word n} (hw : w ∈ D) (hwj : w j = 1) :
    (D ⊓ zeroAt j) ⊔ Submodule.span (ZMod 2) {w} = D ∧
      (D ⊓ zeroAt j) ⊓ Submodule.span (ZMod 2) {w} = ⊥ ∧ dim (D ⊓ zeroAt j) + 1 = dim D := by
  have hw0 : w ≠ 0 := by rintro rfl; exact zero_ne_one hwj
  have hsup : (D ⊓ zeroAt j) ⊔ Submodule.span (ZMod 2) {w} = D := by
    apply le_antisymm
    · exact sup_le inf_le_left ((Submodule.span_le).2 (Set.singleton_subset_iff.2 hw))
    · intro x hx
      rcases zmod2_cases (x j) with h | h
      · exact Submodule.mem_sup_left ⟨hx, mem_zeroAt.2 h⟩
      · have : x = (x + w) + w := by rw [add_assoc, word_add_self, add_zero]
        rw [this]
        refine Submodule.add_mem_sup ⟨D.add_mem hx hw, mem_zeroAt.2 ?_⟩ (Submodule.mem_span_singleton_self w)
        rw [Pi.add_apply, h, hwj, zmod2_add_self]
  have hinf : (D ⊓ zeroAt j) ⊓ Submodule.span (ZMod 2) {w} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨⟨_, hx0⟩, hxw⟩
    rcases mem_span_single.1 hxw with h | h
    · rw [h]; exact Submodule.zero_mem _
    · have h0 : x j = 0 := mem_zeroAt.1 hx0
      rw [h, hwj] at h0; exact absurd h0 one_ne_zero
  refine ⟨hsup, hinf, ?_⟩
  have := dim_sup_add_dim_inf (D ⊓ zeroAt j) (Submodule.span (ZMod 2) {w})
  rw [hsup, hinf, dim_bot, dim_span_single hw0] at this
  omega

/-- Lemma 4.1, first part. -/
theorem lem_4_1_pre (C : Code (n + 1)) (j : Fin (n + 1)) (w : Word (n + 1)) (hw : w ∈ hull C)
    (hwj : w j = 1) :
    (Pi.single j 1 : Word (n + 1)) ∉ C ∧ (∃ c ∈ C, c j ≠ 0) ∧
      (C ⊓ zeroAt j) ⊔ Submodule.span (ZMod 2) {w} = C ∧
      (C ⊓ zeroAt j) ⊓ Submodule.span (ZMod 2) {w} = ⊥ ∧
      dim (hull C ⊓ zeroAt j) + 1 = dim (hull C) := by
  obtain ⟨h1, h2, _⟩ := split_at hw.1 hwj
  refine ⟨fun he => ?_, ⟨w, hw.1, by rw [hwj]; exact one_ne_zero⟩, h1, h2, (split_at hw hwj).2.2⟩
  have := hw.2 _ he
  rw [dot_single_left, hwj] at this
  exact one_ne_zero this

theorem card_charVec_coord {C : Code n} {r0 : Word n} (hr0 : IsCharVec C r0) (j : Fin n) (a : ZMod 2) :
    (univ.filter fun r => IsCharVec C r ∧ r j = a).card
      = (univ.filter fun x => x ∈ hull C ∧ (r0 + x) j = a).card := by
  have h := sum_charVec hr0 (fun r => if r j = a then (1 : ℕ) else 0)
  simp only [sum_boole, Nat.cast_id, filter_filter] at h
  exact h

open scoped Classical in
/-- Lemma 4.1, first part: `|R^0| = |R^1| = 2^{h-1}`. -/
theorem lem_4_1_count (C : Code (n + 1)) (j : Fin (n + 1)) (w : Word (n + 1)) (hw : w ∈ hull C)
    (hwj : w j = 1) :
    (univ.filter fun r => IsCharVec C r ∧ r j = 0).card = 2 ^ (dim (hull C) - 1) ∧
      (univ.filter fun r => IsCharVec C r ∧ r j = 1).card = 2 ^ (dim (hull C) - 1) := by
  obtain ⟨r0, hr0⟩ := exists_charVec C
  rw [card_charVec_coord hr0, card_charVec_coord hr0]
  exact ⟨card_coord_half hw hwj r0 0, card_coord_half hw hwj r0 1⟩

theorem hull_C0 {C : Code n} {j : Fin n} {w : Word n} (hw : w ∈ hull C) (hwj : w j = 1) :
    hull (C ⊓ zeroAt j) = hull C ⊓ zeroAt j := by
  have hsplit := (split_at hw.1 hwj).1
  ext x
  constructor
  · rintro ⟨⟨hxC, hxj⟩, hx2⟩
    refine ⟨⟨hxC, fun c hc => ?_⟩, hxj⟩
    rw [← hsplit] at hc
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
    have hbx : dot b x = 0 := by
      rcases mem_span_single.1 hb with rfl | rfl
      · exact dot_zero_left x
      · rw [dot_comm]; exact hw.2 x hxC
    rw [dot_add_left, hx2 a ha, hbx, add_zero]
  · rintro ⟨⟨hxC, hx2⟩, hxj⟩
    exact ⟨⟨hxC, hxj⟩, fun c hc => hx2 c hc.1⟩

theorem isCharVec_C0 {C : Code n} {j : Fin n} {w : Word n} (hw : w ∈ hull C) (hwj : w j = 1) (r : Word n) :
    IsCharVec (C ⊓ zeroAt j) r ↔ IsCharVec C r ∧ r j = 0 := by
  have hsplit := (split_at hw.1 hwj).1
  constructor
  · rintro ⟨⟨hrC, hrj⟩, h⟩
    refine ⟨⟨hrC, fun c hc => ?_⟩, mem_zeroAt.1 hrj⟩
    rw [← hsplit] at hc
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
    have hrb : dot r b = 0 := by
      rcases mem_span_single.1 hb with rfl | rfl
      · exact dot_zero_right r
      · exact hw.2 r hrC
    have hbb : dot b b = 0 := by
      rcases mem_span_single.1 hb with rfl | rfl
      · exact dot_zero_left _
      · exact hw.2 _ hw.1
    rw [dot_add_right r a b, h a ha, hrb, dot_self_add a b, hbb]
  · rintro ⟨⟨hrC, h⟩, hrj⟩
    exact ⟨⟨hrC, mem_zeroAt.2 hrj⟩, fun c hc => h c hc.1⟩

/-- Lemma 4.1(a). -/
theorem lem_4_1_a (C : Code (n + 1)) (j : Fin (n + 1)) (w : Word (n + 1)) (hw : w ∈ hull C)
    (hwj : w j = 1) :
    dim (shorten C j) + 1 = dim C ∧ hull (shorten C j) = (hull C ⊓ zeroAt j).map (delLin j) ∧
      ∀ r', IsCharVec (shorten C j) r' ↔ ∃ r, IsCharVec C r ∧ r j = 0 ∧ del j r = r' := by
  have hD : C ⊓ zeroAt j ≤ zeroAt j := inf_le_right
  refine ⟨?_, ?_, fun r' => ?_⟩
  · rw [shorten, dim_map_del (del_inj_of_zeroAt hD)]; exact (split_at hw.1 hwj).2.2
  · rw [shorten, hull_map_del hD, hull_C0 hw hwj]
  · rw [shorten, isCharVec_map_del_iff hD]
    simp only [isCharVec_C0 hw hwj, and_assoc]

/-- Lemma 4.1(b). -/
theorem lem_4_1_b (C : Code (n + 1)) (j : Fin (n + 1)) (w : Word (n + 1)) (hw : w ∈ hull C)
    (hwj : w j = 1) :
    dim (puncture C j) = dim C ∧ hull (puncture C j) = (hull C ⊓ zeroAt j).map (delLin j) ∧
      ∀ r', IsCharVec (puncture C j) r' ↔ ∃ r, IsCharVec C r ∧ r j = 1 ∧ del j r = r' := by
  obtain ⟨hej, -⟩ := lem_4_1_pre C j w hw hwj
  have hinj := del_inj_of_not_mem hej
  refine ⟨by rw [puncture, dim_map_del hinj], ?_, fun r' => ?_⟩
  · ext y
    rw [puncture, mem_map_del]
    constructor
    · rintro ⟨hy, hy2⟩
      obtain ⟨x, hx, rfl⟩ := mem_map_del.1 hy
      have h : ∀ c ∈ C, dot c x = c j * x j := fun c hc => by
        have := hy2 _ (mem_map_del.2 ⟨c, hc, rfl⟩)
        rw [dot_del'] at this
        calc dot c x = dot c x + c j * x j + c j * x j := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = c j * x j := by rw [this, zero_add]
      have hxj : x j = 0 := by
        have := h w hw.1
        rw [dot_comm, hw.2 x hx, hwj, one_mul] at this
        exact this.symm
      refine ⟨x, ⟨⟨hx, fun c hc => ?_⟩, mem_zeroAt.2 hxj⟩, rfl⟩
      rw [h c hc, hxj, mul_zero]
    · rintro ⟨x, ⟨⟨hx, hx2⟩, hxj⟩, rfl⟩
      refine ⟨mem_map_del.2 ⟨x, hx, rfl⟩, fun c' hc' => ?_⟩
      obtain ⟨c, hc, rfl⟩ := mem_map_del.1 hc'
      rw [dot_del', hx2 c hc, mem_zeroAt.1 hxj, mul_zero, add_zero]
  · rw [puncture]
    constructor
    · rintro ⟨hr', h⟩
      obtain ⟨x, hx, rfl⟩ := mem_map_del.1 hr'
      have h' : ∀ c ∈ C, dot x c + x j * c j = dot c c + c j := fun c hc => by
        have := h _ (mem_map_del.2 ⟨c, hc, rfl⟩)
        rwa [dot_del', dot_del', zmod2_mul_self] at this
      have hxj : x j = 1 := by
        have := h' w hw.1
        rw [hw.2 x hx, hw.2 w hw.1, hwj, mul_one, zero_add, zero_add] at this
        exact this
      refine ⟨x, ⟨hx, fun c hc => ?_⟩, hxj, rfl⟩
      have := h' c hc
      rw [hxj, one_mul] at this
      exact add_right_cancel this
    · rintro ⟨r, ⟨hr, h⟩, hrj, rfl⟩
      refine ⟨mem_map_del.2 ⟨r, hr, rfl⟩, fun c' hc' => ?_⟩
      obtain ⟨c, hc, rfl⟩ := mem_map_del.1 hc'
      rw [dot_del' j r c, dot_del' j c c, h c hc, hrj, one_mul, zmod2_mul_self]

/-- `W` of a punctured code `C \ j` when `C = C₀ ⊕ ⟨v⟩` with `C₀` vanishing at `j`, `v_j = 1` and `C₀ ⊥ v`. -/
theorem W_puncture_split {C C0 : Code (n + 1)} {j : Fin (n + 1)} {v : Word (n + 1)}
    (hC0 : C0 ≤ zeroAt j) (hvj : v j = 1) (hinf : C0 ⊓ Submodule.span (ZMod 2) {v} = ⊥)
    (hsup : C0 ⊔ Submodule.span (ZMod 2) {v} = C) (horth : ∀ a ∈ C0, dot a v = 0)
    (hej : (Pi.single j 1 : Word (n + 1)) ∉ C) :
    W (C.map (delLin j)) = (1 + Complex.I ^ (wt v - 1)) * W C0 := by
  have hv0 : v ≠ 0 := by rintro rfl; exact zero_ne_one hvj
  rw [W_eq, sum_filter_del (Q := (· ∈ C)) (fun y => mem_map_del) (del_injOn (del_inj_of_not_mem hej)),
    sum_code_of_sup C0 _ C hinf hsup, W_eq, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have haC0 := mem_filter_code.1 ha
  have haj := mem_zeroAt.1 (hC0 haC0)
  rw [sum_span_single hv0, add_zero, wt_del_of_zero haj]
  have h1 : (a + v) j = 1 := by rw [Pi.add_apply, haj, hvj, zero_add]
  have h2 := wt_del_of_one h1
  have h3 := wt_add a v
  have h4 := card_inter_even_of_dot (horth a haC0)
  have hv1 : 1 ≤ wt v := by have := wt_del_of_one hvj; omega
  have h5 : Complex.I ^ wt (del j (a + v)) = Complex.I ^ wt a * Complex.I ^ (wt v - 1) := by
    rw [← pow_add, I_pow_mod_four, I_pow_mod_four (wt a + (wt v - 1))]
    congr 1
    omega
  rw [h5]; ring

/-- Lemma 4.1(c). -/
theorem lem_4_1_c (C : Code (n + 1)) (j : Fin (n + 1)) (w : Word (n + 1)) (hw : w ∈ hull C)
    (hwj : w j = 1) :
    W (shorten C j) = W (C ⊓ zeroAt j) ∧ W C = (1 + Complex.I ^ wt w) * W (C ⊓ zeroAt j) ∧
      W (puncture C j) = (1 + Complex.I ^ (wt w - 1)) * W (C ⊓ zeroAt j) := by
  obtain ⟨hej, -, hsup, hinf, -⟩ := lem_4_1_pre C j w hw hwj
  have hw0 : w ≠ 0 := by rintro rfl; exact zero_ne_one hwj
  have horth : ∀ a ∈ C ⊓ zeroAt j, dot a w = 0 := fun a ha => hw.2 a ha.1
  have horth' : ∀ a ∈ C ⊓ zeroAt j, ∀ b ∈ Submodule.span (ZMod 2) {w}, dot a b = 0 := by
    intro a ha b hb
    rcases mem_span_single.1 hb with rfl | rfl
    · exact dot_zero_right a
    · exact horth a ha
  refine ⟨W_map_del inf_le_right, ?_, W_puncture_split inf_le_right hwj hinf hsup horth hej⟩
  rw [W_of_orth_sup (C ⊓ zeroAt j) _ C hinf hsup horth', W_span_single hw0, mul_comm]

end InfoSetsMod8.Formal
