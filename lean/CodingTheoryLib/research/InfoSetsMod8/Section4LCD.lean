import CodingTheoryLib.research.InfoSetsMod8.Section4

/-!
# Puncturing and shortening an LCD code (Lemmas 4.2 and 4.3 of the paper)
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-- If `z ∈ C` represents coordinate `j` on an LCD code `C` and `x \ j` is orthogonal to the punctured code,
then `x = (z · x) z`. -/
theorem lcd_z_hull {C : Code (n + 1)} (hC : IsLCD C) {j : Fin (n + 1)} {z : Word (n + 1)} (hzC : z ∈ C)
    (hz : ∀ c ∈ C, dot z c = c j) {x : Word (n + 1)} (hx : x ∈ C)
    (h : ∀ y ∈ C, dot (del j x) (del j y) = 0) : x = dot z x • z := by
  have h0 : x + dot z x • z = 0 := by
    apply eq_of_isLCD hC (C.add_mem hx (C.smul_mem _ hzC))
    intro y hy
    rw [dot_add_left, dot_smul_left, hz x hx, hz y hy]
    have := h y hy
    rwa [dot_del'] at this
  rw [add_eq_zero_iff_eq_neg, word_neg] at h0
  exact h0

theorem del_smul (j : Fin (n + 1)) (a : ZMod 2) (x : Word (n + 1)) : del j (a • x) = a • del j x := rfl

theorem brown_cancel {W0 : ℂ} {d : ℕ} {β s : ℤ}
    (h : (Real.sqrt 2 : ℂ) ^ (d + 1) * omega ^ β = (Real.sqrt 2 : ℂ) * omega ^ s * W0) :
    W0 = (Real.sqrt 2 : ℂ) ^ d * omega ^ (β - s) := by
  have h1 : (Real.sqrt 2 : ℂ) * omega ^ s ≠ 0 := mul_ne_zero sqrt2_ne_zero (zpow_ne_zero _ omega_ne_zero)
  apply mul_left_cancel₀ h1
  have e : omega ^ β = omega ^ (β - s) * omega ^ s := by
    rw [← zpow_add₀ omega_ne_zero]; congr 1; ring
  rw [← h, e, pow_succ]; ring

theorem mem_inf_zeroAt_iff_dual {C : Code (n + 1)} {j : Fin (n + 1)} {z : Word (n + 1)}
    (hz : ∀ c ∈ C, dot z c = c j) : C ⊓ zeroAt j = C ⊓ dual (Submodule.span (ZMod 2) {z}) := by
  ext x
  simp only [Submodule.mem_inf, mem_zeroAt, dual_span_single]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, by rw [hz x hx, h]⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, by rw [← hz x hx, h]⟩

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
  have hzu : dot z u = 1 := by rw [hz u hu.1, huj]
  have hzz : dot z z = 1 := by rw [← hu.2 z hzC, dot_comm, hzu]
  have hzj : z j = 1 := (hz z hzC).symm.trans hzz
  have hz0 : z ≠ 0 := ne_zero_of_dot_one hzz
  have hwz : wt z % 2 = 1 := wt_odd_of_dot hzz
  set Z := Submodule.span (ZMod 2) {z} with hZdef
  have hZ : IsLCD Z := isLCD_span_single hzz
  have hZC : Z ≤ C := (Submodule.span_le).2 (Set.singleton_subset_iff.2 hzC)
  have hC0eq := mem_inf_zeroAt_iff_dual hz
  have hC0L : IsLCD (C ⊓ zeroAt j) := by rw [hC0eq]; exact isLCD_inf_dual hC hZC hZ
  have hdimZ := dim_inf_dual hZC hZ
  rw [← hC0eq, dim_span_single hz0] at hdimZ
  have hD : C ⊓ zeroAt j ≤ zeroAt j := inf_le_right
  have hdimS : dim (shorten C j) = dim (C ⊓ zeroAt j) := by
    rw [shorten, dim_map_del (del_inj_of_zeroAt hD)]
  have hSL : IsLCD (shorten C j) := by
    rw [IsLCD, shorten, hull_map_del hD, show hull (C ⊓ zeroAt j) = ⊥ from hC0L, Submodule.map_bot]
  -- the characteristic vector of `C₀ = C ∩ z^⊥`
  have hu0 : IsCharVec (C ⊓ zeroAt j) (u + z) := by
    refine ⟨⟨C.add_mem hu.1 hzC, mem_zeroAt.2 ?_⟩, fun c hc => ?_⟩
    · rw [Pi.add_apply, huj, hzj, zmod2_add_self]
    · rw [dot_add_left, hu.2 c hc.1, hz c hc.1, mem_zeroAt.1 hc.2, add_zero]
  -- `W(C₀)`
  have hWC : W C = (Real.sqrt 2 : ℂ) * omega ^ (if wt z % 4 = 1 then (1 : ℤ) else -1) * W (C ⊓ zeroAt j) := by
    rw [W_inf_dual hZC hZ, ← hC0eq, W_span_single hz0, one_add_I_pow_odd hwz]
  have hW0 : ∀ β : ℤ, IsBrown C β → W (C ⊓ zeroAt j)
      = (Real.sqrt 2 : ℂ) ^ dim (C ⊓ zeroAt j) * omega ^ (β - if wt z % 4 = 1 then (1 : ℤ) else -1) := by
    intro β hβ
    apply brown_cancel
    rw [← hWC, add_comm, hdimZ]
    exact ((isBrown_lcd_iff hC).1 hβ).symm
  refine ⟨hwz, hzj, card_inter_odd_of_dot (by rw [dot_comm]; exact hzu), ⟨hSL, ?_, fun r' => ?_, ?_, ?_⟩,
    ⟨?_, ?_, wt_del_of_one hzj, fun r' => ?_, ?_⟩⟩
  · rw [hdimS]; omega
  · rw [shorten, isCharVec_map_del_iff hD]
    constructor
    · rintro ⟨r, hr, rfl⟩; rw [charVec_unique_of_isLCD hC0L hu0 hr]
    · rintro rfl; exact ⟨u + z, hu0, rfl⟩
  · exact wt_del_of_zero (mem_zeroAt.1 hu0.1.2)
  · intro β hβ
    rw [isBrown_lcd_iff hSL, shorten, W_map_del hD, ← shorten, hdimS, hW0 β hβ]
    congr 1
    split_ifs with h
    · congr 1; rw [h]; push_cast; ring
    · congr 1; rw [show wt z % 4 = 3 by omega]; push_cast; ring
  · rw [puncture, dim_map_del (del_inj_of_not_mem hej)]
  · ext y
    rw [mem_span_single]
    constructor
    · rintro ⟨hy, hy2⟩
      obtain ⟨x, hx, rfl⟩ := mem_map_del.1 hy
      have hx2 := lcd_z_hull hC hzC hz hx fun y' hy' => by
        rw [dot_comm]; exact hy2 _ (mem_map_del.2 ⟨y', hy', rfl⟩)
      rw [hx2, del_smul]
      rcases zmod2_cases (dot z x) with h | h
      · left; rw [h, zero_smul]
      · right; rw [h, one_smul]
    · rintro (rfl | rfl)
      · exact Submodule.zero_mem _
      · refine ⟨mem_map_del.2 ⟨z, hzC, rfl⟩, fun c' hc' => ?_⟩
        obtain ⟨c, hc, rfl⟩ := mem_map_del.1 hc'
        rw [dot_del', dot_comm, hz c hc, hzj, mul_one, zmod2_add_self]
  · -- characteristic vectors of the punctured code
    have hcu : IsCharVec (puncture C j) (del j u) := by
      refine ⟨mem_map_del.2 ⟨u, hu.1, rfl⟩, fun c' hc' => ?_⟩
      obtain ⟨c, hc, rfl⟩ := mem_map_del.1 hc'
      rw [dot_del', dot_del', hu.2 c hc, huj, one_mul, zmod2_mul_self]
    have hhull : hull (puncture C j) = Submodule.span (ZMod 2) {del j z} := by
      ext y
      rw [mem_span_single]
      constructor
      · rintro ⟨hy, hy2⟩
        obtain ⟨x, hx, rfl⟩ := mem_map_del.1 hy
        have hx2 := lcd_z_hull hC hzC hz hx fun y' hy' => by
          rw [dot_comm]; exact hy2 _ (mem_map_del.2 ⟨y', hy', rfl⟩)
        rw [hx2, del_smul]
        rcases zmod2_cases (dot z x) with h | h
        · left; rw [h, zero_smul]
        · right; rw [h, one_smul]
      · rintro (rfl | rfl)
        · exact Submodule.zero_mem _
        · refine ⟨mem_map_del.2 ⟨z, hzC, rfl⟩, fun c' hc' => ?_⟩
          obtain ⟨c, hc, rfl⟩ := mem_map_del.1 hc'
          rw [dot_del', dot_comm, hz c hc, hzj, mul_one, zmod2_add_self]
    rw [isCharVec_iff_sub hcu, hhull, mem_span_single, sub_eq_zero, sub_eq_iff_eq_add, del_add, add_comm]
  · intro h1 β hβ
    obtain ⟨hsup, hinf, -⟩ := split_at hzC hzj
    rw [puncture, W_puncture_split hD hzj hinf hsup (fun a ha => by rw [dot_comm, hz a ha.1, mem_zeroAt.1 ha.2]) hej,
      hW0 β hβ, if_pos h1, exp_brown, I_pow_mod_four, show (wt z - 1) % 4 = 0 by omega, pow_zero]
    have hk : dim C = dim (C ⊓ zeroAt j) + 1 := by omega
    rw [hk, show dim (C ⊓ zeroAt j) + 1 + 1 = dim (C ⊓ zeroAt j) + 2 by ring, pow_add, sqrt2_sq]
    ring

/-- The sums `S₀` (words with `x_j = 0`) and `S₁` (words with `x_j = 1`) for an even LCD code. -/
theorem even_lcd_sums {C : Code (n + 1)} {j : Fin (n + 1)} {z y : Word (n + 1)} (hzC : z ∈ C)
    (hz : ∀ c ∈ C, dot z c = c j) (hzj : z j = 0) (hyC : y ∈ C) (hyj : y j = 1)
    (hej : (Pi.single j 1 : Word (n + 1)) ∉ C) :
    ∃ S1 : ℂ, W C = W (C ⊓ zeroAt j) + S1 ∧ W (puncture C j) = W (C ⊓ zeroAt j) - Complex.I * S1 ∧
      W (C ⊓ zeroAt j) = Complex.I ^ wt z * W (C ⊓ zeroAt j) ∧ S1 = - Complex.I ^ wt z * S1 := by
  obtain ⟨hsup, hinf, -⟩ := split_at hyC hyj
  have hy0 : y ≠ 0 := by rintro rfl; exact zero_ne_one hyj
  have hz0 : z ∈ C ⊓ zeroAt j := ⟨hzC, mem_zeroAt.2 hzj⟩
  set S1 : ℂ := ∑ a ∈ univ.filter (· ∈ C ⊓ zeroAt j), Complex.I ^ wt (a + y) with hS1
  refine ⟨S1, ?_, ?_, ?_, ?_⟩
  · rw [W_eq, sum_code_of_sup _ _ C hinf hsup, W_eq, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_span_single hy0, add_zero]
  · rw [puncture, W_eq, sum_filter_del (Q := (· ∈ C)) (fun y => mem_map_del)
      (del_injOn (del_inj_of_not_mem hej)), sum_code_of_sup _ _ C hinf hsup, W_eq, mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun a ha => ?_
    have haj := mem_zeroAt.1 (mem_filter_code.1 ha).2
    rw [sum_span_single hy0, add_zero, wt_del_of_zero haj]
    have h1 : (a + y) j = 1 := by rw [Pi.add_apply, haj, hyj, zero_add]
    have h2 := wt_del_of_one h1
    have h3 : Complex.I ^ wt (a + y) = Complex.I ^ wt (del j (a + y)) * Complex.I := by rw [← h2, pow_succ]
    rw [h3]
    linear_combination (Complex.I ^ wt (del j (a + y))) * Complex.I_sq
  · conv_lhs => rw [W_eq, ← sum_code_add hz0]
    rw [W_eq, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have hza : dot a z = 0 := by rw [dot_comm, hz a (mem_filter_code.1 ha).1, mem_zeroAt.1 (mem_filter_code.1 ha).2]
    rw [I_pow_wt_add_of_dot _ _ hza]; ring
  · conv_lhs => rw [hS1, ← sum_code_add hz0]
    rw [hS1, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have haC := (mem_filter_code.1 ha).1
    have haj := mem_zeroAt.1 (mem_filter_code.1 ha).2
    have hd : dot (a + y) z = 1 := by
      rw [dot_comm, hz _ (C.add_mem haC hyC), Pi.add_apply, haj, hyj, zero_add]
    rw [show a + z + y = (a + y) + z by abel, I_pow_wt_add, if_neg (by rw [hd]; exact one_ne_zero)]; ring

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
  have hdot0 : ∀ c ∈ C, dot c c = 0 := fun c hc => by
    have h := heven c hc
    rw [wt_mod_two] at h
    exact (ZMod.val_eq_zero _).1 h
  have hzj : z j = 0 := (hz z hzC).symm.trans (hdot0 z hzC)
  have hej : (Pi.single j 1 : Word (n + 1)) ∉ C := fun he => by
    have := heven _ he
    rw [wt_single] at this
    exact absurd this (by decide)
  obtain ⟨y, hyC, hyj⟩ := hj
  rw [zmod2_ne_zero] at hyj
  have hz0 : z ≠ 0 := by
    rintro rfl
    have := hz y hyC
    rw [dot_zero_left, hyj] at this
    exact zero_ne_one this
  have hwz : wt z % 2 = 0 := heven z hzC
  have hD : C ⊓ zeroAt j ≤ zeroAt j := inf_le_right
  obtain ⟨S1, hWC, hWP, hS0, hS1⟩ := even_lcd_sums hzC hz hzj hyC hyj hej
  have hIz : (wt z / 2 % 2 = 0 ∧ Complex.I ^ wt z = 1) ∨ (wt z / 2 % 2 = 1 ∧ Complex.I ^ wt z = -1) := by
    rcases I_pow_even hwz with ⟨h, h'⟩ | ⟨h, h'⟩
    · left; exact ⟨by omega, h'⟩
    · right; exact ⟨by omega, h'⟩
  -- `W` of the punctured code and of `C₀`
  have hcase : (wt z / 2 % 2 = 0 ∧ W (puncture C j) = W C ∧ W (C ⊓ zeroAt j) = W C) ∨
      (wt z / 2 % 2 = 1 ∧ W (puncture C j) = - Complex.I * W C) := by
    rcases hIz with ⟨h, h'⟩ | ⟨h, h'⟩
    · left
      rw [h'] at hS1
      have : S1 = 0 := by linear_combination hS1 / 2
      refine ⟨h, ?_, ?_⟩
      · rw [hWP, hWC, this]; ring
      · rw [hWC, this, add_zero]
    · right
      rw [h'] at hS0
      have : W (C ⊓ zeroAt j) = 0 := by linear_combination hS0 / 2
      refine ⟨h, ?_⟩
      rw [hWP, hWC, this]; ring
  -- the punctured code is LCD
  have hPL : IsLCD (puncture C j) := by
    rw [IsLCD, eq_bot_iff]
    rintro y' ⟨hy', hy2⟩
    obtain ⟨x, hx, rfl⟩ := mem_map_del.1 hy'
    have hx2 := lcd_z_hull hC hzC hz hx fun y'' hy'' => by
      rw [dot_comm]; exact hy2 _ (mem_map_del.2 ⟨y'', hy'', rfl⟩)
    rcases zmod2_cases (dot z x) with h | h
    · rw [hx2, h, zero_smul]; exact Submodule.zero_mem _
    · exfalso
      rw [h, one_smul] at hx2
      have := hz x hx
      rw [h, hx2, hzj] at this
      exact one_ne_zero this
  have hdimP : dim (puncture C j) = dim C := by rw [puncture, dim_map_del (del_inj_of_not_mem hej)]
  have hcz : IsCharVec (puncture C j) (del j z) := by
    refine ⟨mem_map_del.2 ⟨z, hzC, rfl⟩, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_map_del.1 hc'
    rw [dot_del', dot_del', hz c hc, hzj, zero_mul, add_zero, hdot0 c hc, zero_add, zmod2_mul_self]
  -- the hull of `C₀`
  have hH0 : hull (C ⊓ zeroAt j) = Submodule.span (ZMod 2) {z} := by
    obtain ⟨hsup, -, -⟩ := split_at hyC hyj
    ext x
    rw [mem_span_single]
    constructor
    · rintro ⟨hx, hx2⟩
      have h0 : x + dot x y • z = 0 := by
        apply eq_of_isLCD hC (C.add_mem hx.1 (C.smul_mem _ hzC))
        intro c hc
        rw [← hsup] at hc
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
        have hxa : dot x a = 0 := by rw [dot_comm]; exact hx2 a ha
        have hza : dot z a = 0 := by rw [hz a ha.1, mem_zeroAt.1 ha.2]
        rcases mem_span_single.1 hb with hb' | hb'
        · rw [hb', add_zero, dot_add_left, dot_smul_left, hxa, hza, mul_zero]; exact add_zero 0
        · rw [hb']
          simp only [dot_add_left, dot_add_right, dot_smul_left]
          rw [hxa, hza, hz y hyC, hyj]
          generalize dot x y = s
          rcases zmod2_cases s with rfl | rfl <;> decide
      rw [add_eq_zero_iff_eq_neg, word_neg] at h0
      rcases zmod2_cases (dot x y) with h | h
      · left; rw [h0, h, zero_smul]
      · right; rw [h0, h, one_smul]
    · rintro (rfl | rfl)
      · exact Submodule.zero_mem _
      · exact ⟨⟨hzC, mem_zeroAt.2 hzj⟩, fun c hc => by rw [dot_comm, hz c hc.1, mem_zeroAt.1 hc.2]⟩
  have hHS : hull (shorten C j) = Submodule.span (ZMod 2) {del j z} := by
    rw [shorten, hull_map_del hD, hH0, Submodule.map_span, Set.image_singleton]; rfl
  have hc0 : IsCharVec (shorten C j) 0 := by
    refine ⟨Submodule.zero_mem _, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_map_del.1 hc'
    rw [dot_zero_left, dot_del_of_zero (mem_zeroAt.1 hc.2), hdot0 c hc.1]
  refine ⟨hzj, ⟨hPL, hdimP, fun r' => ⟨fun h => charVec_unique_of_isLCD hPL hcz h, fun h => h ▸ hcz⟩,
    wt_del_of_zero hzj, fun β hβ => ?_⟩, ⟨?_, hHS, wt_del_of_zero hzj, fun r' => ?_, fun hk β hβ => ?_⟩⟩
  · rw [isBrown_lcd_iff hPL, hdimP]
    have hβ' := (isBrown_lcd_iff hC).1 hβ
    rcases hcase with ⟨h, hP, -⟩ | ⟨h, hP⟩
    · rw [hP, hβ', h]; simp
    · rw [hP, hβ', h]
      have : omega ^ (β - 2 * ((1 : ℕ) : ℤ)) = omega ^ β * (-Complex.I) := by
        rw [show β - 2 * ((1 : ℕ) : ℤ) = β + (-2) by push_cast; ring, zpow_add₀ omega_ne_zero,
          zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, omega_sq, Complex.inv_I]
      rw [this]; ring
  · rw [shorten, dim_map_del (del_inj_of_zeroAt hD)]; exact (split_at hyC hyj).2.2
  · rw [isCharVec_iff_sub hc0, hHS, mem_span_single, sub_zero]
  · rcases hcase with ⟨-, -, h0⟩ | ⟨h, -⟩
    · rw [shorten, W_map_del hD, h0, (isBrown_lcd_iff hC).1 hβ, exp_brown]
    · omega

/-- The shortened half of Lemma 4.2, which does not need `e_j ∉ C`. -/
theorem lem_4_2_short {C : Code (n + 1)} (hC : IsLCD C) {u : Word (n + 1)} (hu : IsCharVec C u)
    {j : Fin (n + 1)} (huj : u j = 1) {z : Word (n + 1)} (hzC : z ∈ C) (hz : ∀ c ∈ C, dot z c = c j) :
    IsLCD (shorten C j) ∧ dim (shorten C j) + 1 = dim C ∧
      (∀ r', IsCharVec (shorten C j) r' ↔ r' = del j (u + z)) ∧ wt (del j (u + z)) = wt (u + z) ∧
      ∀ β : ℤ, IsBrown C β → IsBrown (shorten C j) (β + ((wt z % 4 : ℕ) : ℤ) - 2) := by
  have hzu : dot z u = 1 := by rw [hz u hu.1, huj]
  have hzz : dot z z = 1 := by rw [← hu.2 z hzC, dot_comm, hzu]
  have hzj : z j = 1 := (hz z hzC).symm.trans hzz
  have hz0 : z ≠ 0 := ne_zero_of_dot_one hzz
  have hwz : wt z % 2 = 1 := wt_odd_of_dot hzz
  have hZ : IsLCD (Submodule.span (ZMod 2) {z}) := isLCD_span_single hzz
  have hZC : Submodule.span (ZMod 2) {z} ≤ C := (Submodule.span_le).2 (Set.singleton_subset_iff.2 hzC)
  have hC0eq := mem_inf_zeroAt_iff_dual hz
  have hC0L : IsLCD (C ⊓ zeroAt j) := by rw [hC0eq]; exact isLCD_inf_dual hC hZC hZ
  have hdimZ := dim_inf_dual hZC hZ
  rw [← hC0eq, dim_span_single hz0] at hdimZ
  have hD : C ⊓ zeroAt j ≤ zeroAt j := inf_le_right
  have hdimS : dim (shorten C j) = dim (C ⊓ zeroAt j) := by
    rw [shorten, dim_map_del (del_inj_of_zeroAt hD)]
  have hSL : IsLCD (shorten C j) := by
    rw [IsLCD, shorten, hull_map_del hD, show hull (C ⊓ zeroAt j) = ⊥ from hC0L, Submodule.map_bot]
  have hu0 : IsCharVec (C ⊓ zeroAt j) (u + z) := by
    refine ⟨⟨C.add_mem hu.1 hzC, mem_zeroAt.2 ?_⟩, fun c hc => ?_⟩
    · rw [Pi.add_apply, huj, hzj, zmod2_add_self]
    · rw [dot_add_left, hu.2 c hc.1, hz c hc.1, mem_zeroAt.1 hc.2, add_zero]
  have hWC : W C = (Real.sqrt 2 : ℂ) * omega ^ (if wt z % 4 = 1 then (1 : ℤ) else -1) * W (C ⊓ zeroAt j) := by
    rw [W_inf_dual hZC hZ, ← hC0eq, W_span_single hz0, one_add_I_pow_odd hwz]
  refine ⟨hSL, by rw [hdimS]; omega, fun r' => ?_, wt_del_of_zero (mem_zeroAt.1 hu0.1.2), fun β hβ => ?_⟩
  · rw [shorten, isCharVec_map_del_iff hD]
    constructor
    · rintro ⟨r, hr, rfl⟩; rw [charVec_unique_of_isLCD hC0L hu0 hr]
    · rintro rfl; exact ⟨u + z, hu0, rfl⟩
  · have hW0 : W (C ⊓ zeroAt j)
        = (Real.sqrt 2 : ℂ) ^ dim (C ⊓ zeroAt j) * omega ^ (β - if wt z % 4 = 1 then (1 : ℤ) else -1) := by
      apply brown_cancel
      rw [← hWC, add_comm, hdimZ]
      exact ((isBrown_lcd_iff hC).1 hβ).symm
    rw [isBrown_lcd_iff hSL, shorten, W_map_del hD, ← shorten, hdimS, hW0]
    congr 1
    split_ifs with h
    · congr 1; rw [h]; push_cast; ring
    · congr 1; rw [show wt z % 4 = 3 by omega]; push_cast; ring

end InfoSetsMod8.Formal
