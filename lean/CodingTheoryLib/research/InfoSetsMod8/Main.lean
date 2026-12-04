import CodingTheoryLib.research.InfoSetsMod8.Section4LCD
import CodingTheoryLib.research.InfoSetsMod8.Minors

/-!
# Proof of Theorem 1.1 (Section 5 of the paper)

`N(C) ≡ F(C) (mod 8)` by induction on the length, where `F(C) = Fsum C β` is the right-hand side of (2).
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## Binomial coefficients -/

theorem binom_neg {x m : ℤ} (h : m < 0) : binom x m = 0 := by
  unfold binom; rw [if_pos h]

theorem binom_zero (x : ℤ) : binom x 0 = 1 := by
  unfold binom; simp [descPochhammer_zero]

theorem binom_one (x : ℤ) : binom x 1 = x := by
  unfold binom; simp [descPochhammer_one]

theorem four_binom_two (x : ℤ) : 4 * binom x 2 = 2 * (x * (x - 1)) := by
  have e : binom x 2 = x * (x - 1) / 2 := by
    unfold binom
    rw [if_neg (by norm_num), show (2 : ℤ).toNat = 1 + 1 from rfl, descPochhammer_succ_eval, descPochhammer_one,
      Polynomial.eval_X]
    norm_num [Nat.factorial]
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self x
  rw [e, ht]; omega

theorem pascal_four_int (x m : ℤ) (hm : m ≤ 2) :
    4 * binom x m + 4 * binom (x + 1) m ≡ 4 * binom x (m - 1) [ZMOD 8] := by
  rcases lt_or_ge m 0 with h | h
  · rw [binom_neg h, binom_neg h, binom_neg (by omega)]; unfold Int.ModEq; omega
  · interval_cases m
    · rw [binom_zero, binom_zero, binom_neg (by norm_num)]; unfold Int.ModEq; omega
    · rw [binom_one, binom_one, show (1 : ℤ) - 1 = 0 by norm_num, binom_zero]; unfold Int.ModEq; omega
    · rw [four_binom_two, four_binom_two, show (2 : ℤ) - 1 = 1 by norm_num, binom_one]
      obtain ⟨t, ht⟩ := Int.even_mul_pred_self x
      have e : 2 * ((x + 1) * (x + 1 - 1)) = 2 * (x * (x - 1)) + 4 * x := by ring
      unfold Int.ModEq; omega

theorem pascal_four (x : ℤ) (d : ℕ) :
    4 * binom x (2 - (d : ℤ)) + 4 * binom (x + 1) (2 - (d : ℤ))
      ≡ 4 * binom x (2 - ((d + 1 : ℕ) : ℤ)) [ZMOD 8] := by
  have h := pascal_four_int x (2 - d) (by omega)
  rwa [show (2 : ℤ) - d - 1 = 2 - ((d + 1 : ℕ) : ℤ) by push_cast; ring] at h

/-- The sentences after Theorem 1.1: for `m ≤ 2` the residue of `4 C(x, m)` modulo `8` depends only on `x` modulo
`4`, and the last term of (1) vanishes when `h ≥ 3`. -/
theorem thm_1_1_welldef :
    (∀ x y m : ℤ, m ≤ 2 → x ≡ y [ZMOD 4] → 4 * binom x m ≡ 4 * binom y m [ZMOD 8]) ∧
      ∀ x m : ℤ, m < 0 → binom x m = 0 := by
  refine ⟨fun x y m hm hxy => ?_, fun x m hm => binom_neg hm⟩
  rcases lt_or_ge m 0 with h | h
  · rw [binom_neg h, binom_neg h]
  · obtain ⟨t, rfl⟩ : ∃ t, y = x + 4 * t := ⟨(y - x) / 4, by unfold Int.ModEq at hxy; omega⟩
    interval_cases m
    · rw [binom_zero, binom_zero]
    · rw [binom_one, binom_one]; unfold Int.ModEq; omega
    · rw [four_binom_two, four_binom_two]
      have e : 2 * ((x + 4 * t) * (x + 4 * t - 1)) = 2 * (x * (x - 1)) + 8 * (2 * t * x + 4 * t * t - t) := by
        ring
      unfold Int.ModEq; omega

/-! ## The right-hand side for small hulls -/

theorem de_of_isLCD {D : Code n} (hD : IsLCD D) : DoublyEven (hull D) := by
  intro x hx
  rw [show hull D = ⊥ from hD, Submodule.mem_bot] at hx
  rw [hx, wt_zero]; exact dvd_zero 4

theorem Fsum_lcd {D : Code n} (hD : IsLCD D) {u : Word n} (hu : IsCharVec D u) (β : ℤ) :
    Fsum D β = 1 + (dim D : ℤ) - wt u + 2 * ((gammaOf D β + 1) * gammaOf D β) := by
  have hf : univ.filter (IsCharVec D) = {u} := by
    ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => charVec_unique_of_isLCD hD hu h, fun h => h ▸ hu⟩
  unfold Fsum
  rw [hf, sum_singleton, eps_of_de (de_of_isLCD hD), dim_hull_of_isLCD hD, Nat.cast_zero, sub_zero, mul_one,
    four_binom_two]
  ring

theorem eps_span_single {D : Code n} {x : Word n} (hH : hull D = Submodule.span (ZMod 2) {x}) :
    eps D = if 4 ∣ wt x then 1 else 0 := by
  by_cases h4 : 4 ∣ wt x
  · rw [if_pos h4]
    apply eps_of_de
    rw [hH]
    intro y hy
    rcases mem_span_single.1 hy with rfl | rfl
    · rw [wt_zero]; exact dvd_zero 4
    · exact h4
  · rw [if_neg h4]
    apply eps_of_not_de
    intro hde
    exact h4 (hde x (by rw [hH]; exact Submodule.mem_span_singleton_self x))

theorem Fsum_two {D : Code n} {a b x : Word n} (hx : x ≠ 0) (hH : hull D = Submodule.span (ZMod 2) {x})
    (hR : ∀ r, IsCharVec D r ↔ r = a ∨ r = b) (hab : a ≠ b) (β : ℤ) :
    Fsum D β = 2 * (1 + (dim D : ℤ)) - ((wt a : ℤ) + wt b) + 4 * eps D * (gammaOf D β + 1) := by
  have hf : univ.filter (IsCharVec D) = {a, b} := by
    ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; exact hR r
  unfold Fsum
  rw [hf, sum_pair hab, hH, dim_span_single hx, Nat.cast_one, show (2 : ℤ) - 1 = 1 by norm_num, binom_one]
  push_cast; ring

theorem Fsum_eq_mainRHS {C : Code n} {r : Word n} (hr : IsCharVec C r) (β : ℤ) : Fsum C β = mainRHS C r β := by
  unfold Fsum mainRHS
  by_cases hh : dim (hull C) = 0
  · have hL : IsLCD C := dim_eq_zero.1 hh
    have hf : univ.filter (IsCharVec C) = {r} := by
      ext r'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => charVec_unique_of_isLCD hL hr h, fun h => h ▸ hr⟩
    have ht : tInv C r = wt r := by
      have hB : hullSupp C = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨x, hx, hxi⟩ := mem_hullSupp.1 hi
        rw [show hull C = ⊥ from hL, Submodule.mem_bot] at hx
        exact hxi (by rw [hx]; rfl)
      rw [tInv, hB, sdiff_empty]; rfl
    rw [if_pos hh, hf, sum_singleton, ht, hh]
    ring
  · rw [if_neg hh]
    have h := sum_wt_charVec hr (Nat.one_le_iff_ne_zero.2 hh)
    have h' : (∑ r ∈ univ.filter (IsCharVec C), (wt r : ℤ))
        = 2 ^ (dim (hull C) - 1) * (sInv C : ℤ) + 2 ^ dim (hull C) * (tInv C r : ℤ) := by
      rw [← Nat.cast_sum, h]; push_cast; ring
    rw [h']
    ring

/-! ## Codes with nonzero hull (Section 5.1) -/

theorem sum_wt_split {m : ℕ} (C : Code m) (j : Fin m) :
    ∑ r ∈ univ.filter (IsCharVec C), (wt r : ℤ)
      = ∑ r ∈ univ.filter (fun r => IsCharVec C r ∧ r j = 0), (wt r : ℤ)
        + ∑ r ∈ univ.filter (fun r => IsCharVec C r ∧ r j = 1), (wt r : ℤ) := by
  rw [← sum_filter_add_sum_filter_not (univ.filter (IsCharVec C)) (fun r => r j = 0), filter_filter,
    filter_filter]
  congr 2
  ext r; simp only [mem_filter, mem_univ, true_and, zmod2_ne_zero]

theorem step_hull {C : Code (n + 1)}
    (ih : ∀ (D : Code n) (β : ℤ), (DoublyEven (hull D) → IsBrown D β) → (N D : ℤ) ≡ Fsum D β [ZMOD 8])
    {j : Fin (n + 1)} {w : Word (n + 1)} (hw : w ∈ hull C) (hwj : w j = 1) (β : ℤ)
    (hβ : DoublyEven (hull C) → IsBrown C β) : (N C : ℤ) ≡ Fsum C β [ZMOD 8] := by
  obtain ⟨hej, hc0, -, -, hdH⟩ := lem_4_1_pre C j w hw hwj
  have hN := (lem_2_1_iii C j hc0 hej).2.2
  have hN' : (N C : ℤ) = N (puncture C j) + N (shorten C j) := by exact_mod_cast hN
  obtain ⟨hdS, hHS, hRS⟩ := lem_4_1_a C j w hw hwj
  obtain ⟨hdP, hHP, hRP⟩ := lem_4_1_b C j w hw hwj
  obtain ⟨hWS, hWC, hWP⟩ := lem_4_1_c C j w hw hwj
  have hH0 : hull C ⊓ zeroAt j ≤ zeroAt j := inf_le_right
  have hdH0 : dim ((hull C ⊓ zeroAt j).map (delLin j)) = dim (hull C ⊓ zeroAt j) :=
    dim_map_del (del_inj_of_zeroAt hH0)
  have hdHS : dim (hull (shorten C j)) = dim (hull C ⊓ zeroAt j) := by rw [hHS, hdH0]
  have hdHP : dim (hull (puncture C j)) = dim (hull C ⊓ zeroAt j) := by rw [hHP, hdH0]
  have hdeS : DoublyEven (hull (shorten C j)) ↔ DoublyEven (hull C ⊓ zeroAt j) := by
    rw [hHS]; exact doublyEven_map_del_iff hH0
  have hdeP : DoublyEven (hull (puncture C j)) ↔ DoublyEven (hull C ⊓ zeroAt j) := by
    rw [hHP]; exact doublyEven_map_del_iff hH0
  -- the main terms
  have hSumS : ∑ r ∈ univ.filter (IsCharVec (shorten C j)), (wt r : ℤ)
      = ∑ r ∈ univ.filter (fun r => IsCharVec C r ∧ r j = 0), (wt r : ℤ) := by
    rw [sum_filter_del (P := IsCharVec (shorten C j)) (Q := fun r => IsCharVec C r ∧ r j = 0)
      (fun r' => by rw [hRS r']; simp only [and_assoc])
      (fun x hx x' hx' => del_injOn (del_inj_of_zeroAt (le_refl (zeroAt j))) x (mem_zeroAt.2 hx.2) x'
        (mem_zeroAt.2 hx'.2))]
    refine sum_congr rfl fun r hr => ?_
    rw [wt_del_of_zero (mem_filter.1 hr).2.2]
  have hSumP : ∑ r ∈ univ.filter (IsCharVec (puncture C j)), (wt r : ℤ)
      = ∑ r ∈ univ.filter (fun r => IsCharVec C r ∧ r j = 1), (wt r : ℤ) - 2 ^ dim (hull C ⊓ zeroAt j) := by
    rw [sum_filter_del (P := IsCharVec (puncture C j)) (Q := fun r => IsCharVec C r ∧ r j = 1)
      (fun r' => by rw [hRP r']; simp only [and_assoc])
      (fun x hx x' hx' => del_injOn (del_inj_of_not_mem hej) x hx.1.1 x' hx'.1.1)]
    have hcard := (lem_4_1_count C j w hw hwj).2
    rw [show dim (hull C) - 1 = dim (hull C ⊓ zeroAt j) by omega] at hcard
    have e : ∀ r ∈ univ.filter (fun r => IsCharVec C r ∧ r j = 1), (wt (del j r) : ℤ) = (wt r : ℤ) - 1 := by
      intro r hr; have := wt_del_of_one (mem_filter.1 hr).2.2; omega
    rw [sum_congr rfl e, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, mul_one]; push_cast; ring
  have hmain : (2 : ℤ) ^ dim (hull C) * (1 + (dim C : ℤ)) - ∑ r ∈ univ.filter (IsCharVec C), (wt r : ℤ)
      = ((2 : ℤ) ^ dim (hull (shorten C j)) * (1 + (dim (shorten C j) : ℤ))
          - ∑ r ∈ univ.filter (IsCharVec (shorten C j)), (wt r : ℤ))
        + ((2 : ℤ) ^ dim (hull (puncture C j)) * (1 + (dim (puncture C j) : ℤ))
          - ∑ r ∈ univ.filter (IsCharVec (puncture C j)), (wt r : ℤ)) := by
    rw [hSumS, hSumP, sum_wt_split C j, hdHS, hdHP, hdP, ← hdH, ← hdS]
    push_cast; ring
  rw [hdHS, hdHP] at hmain
  have hwev : wt w % 2 = 0 := wt_even_of_dot (dot_hull_left hw hw.1)
  have hw1 : 1 ≤ wt w := by have := wt_del_of_one hwj; omega
  have hγS : ∀ β' : ℤ, gammaOf (shorten C j) β' = gammaOf C β' := by
    intro β'; unfold gammaOf; rw [hdHS, ← hdS, ← hdH]; push_cast; omega
  unfold Fsum at ih ⊢
  by_cases he : DoublyEven (hull C)
  · -- `ε(C) = 1`
    have he0 : DoublyEven (hull C ⊓ zeroAt j) := fun x hx => he x hx.1
    have hw4 : wt w % 4 = 0 := by have := he w hw; omega
    have hβC := isBrown_iff.1 (hβ he)
    have hI0 : Complex.I ^ wt w = 1 := by rw [I_pow_mod_four, hw4, pow_zero]
    have hI1 : Complex.I ^ (wt w - 1) = -Complex.I := by
      rw [I_pow_mod_four, show (wt w - 1) % 4 = 2 + 1 by omega, pow_succ, Complex.I_sq]; ring
    have hW0 : W (C ⊓ zeroAt j)
        = (Real.sqrt 2 : ℂ) ^ (dim (shorten C j) + dim (hull C ⊓ zeroAt j)) * omega ^ β := by
      apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
      rw [show (2 : ℂ) * W (C ⊓ zeroAt j) = W C by rw [hWC, hI0]; ring, hβC, ← hdS, ← hdH,
        show dim (shorten C j) + 1 + (dim (hull C ⊓ zeroAt j) + 1)
          = (dim (shorten C j) + dim (hull C ⊓ zeroAt j)) + 2 by ring, pow_add, sqrt2_sq]
      ring
    have hβS : IsBrown (shorten C j) β := by rw [isBrown_iff, hWS, hdHS, hW0]
    have hβP : IsBrown (puncture C j) (β - 1) := by
      rw [isBrown_iff, hWP, hI1, hdP, hdHP, hW0, ← hdS, zpow_sub_one₀ omega_ne_zero,
        show (1 : ℂ) + -Complex.I = 1 - Complex.I by ring, ← sqrt2_mul_omega_inv]
      ring
    have hNS := ih (shorten C j) β (fun _ => hβS)
    have hNP := ih (puncture C j) (β - 1) (fun _ => hβP)
    have hγP : gammaOf (puncture C j) (β - 1) = gammaOf C β + 1 := by
      unfold gammaOf; rw [hdHP, hdP, ← hdH]; push_cast; omega
    rw [eps_of_de (hdeS.2 he0), hγS, hdHS] at hNS
    rw [eps_of_de (hdeP.2 he0), hγP, hdHP] at hNP
    have hp := pascal_four (gammaOf C β + 1) (dim (hull C ⊓ zeroAt j))
    rw [eps_of_de he]
    rw [← hdH]
    rw [← hdH] at hmain
    unfold Int.ModEq at *
    omega
  · by_cases he0 : DoublyEven (hull C ⊓ zeroAt j)
    · -- `ε(C) = 0`, `ε(H₀) = 1`
      have hw2 : wt w % 4 = 2 := by
        by_contra h
        apply he
        have hw4 : wt w % 4 = 0 := by omega
        intro x hx
        obtain ⟨hsupH, -, -⟩ := split_at hw hwj
        rw [← hsupH] at hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        rcases mem_span_single.1 hb with hb' | hb'
        · rw [hb', add_zero]; exact he0 a ha
        · rw [hb']
          have h1 := wt_add_modEq_four (hull_selfOrth C a ha.1 w hw)
          have h2 := he0 a ha
          unfold Int.ModEq at h1; omega
      have hI1 : Complex.I ^ (wt w - 1) = Complex.I := by
        rw [I_pow_mod_four, show (wt w - 1) % 4 = 1 by omega, pow_one]
      obtain ⟨βS, hβS⟩ := (lem_2_4_beta (shorten C j)).2.1 (hdeS.2 he0)
      have hW0 : W (C ⊓ zeroAt j)
          = (Real.sqrt 2 : ℂ) ^ (dim (shorten C j) + dim (hull C ⊓ zeroAt j)) * omega ^ βS := by
        rw [← hWS, ← hdHS]; exact isBrown_iff.1 hβS
      have hβP : IsBrown (puncture C j) (βS + 1) := by
        rw [isBrown_iff, hWP, hI1, hdP, hdHP, hW0, ← hdS, zpow_add_one₀ omega_ne_zero, ← sqrt2_mul_omega]
        ring
      have hNS := ih (shorten C j) βS (fun _ => hβS)
      have hNP := ih (puncture C j) (βS + 1) (fun _ => hβP)
      have hγP : gammaOf (puncture C j) (βS + 1) = gammaOf C βS := by
        unfold gammaOf; rw [hdHP, hdP, ← hdH]; push_cast; omega
      rw [eps_of_de (hdeS.2 he0), hγS, hdHS] at hNS
      rw [eps_of_de (hdeP.2 he0), hγP, hdHP] at hNP
      rw [eps_of_not_de he]
      unfold Int.ModEq at *
      omega
    · -- all three `ε` vanish
      have hNS := ih (shorten C j) 0 (fun h => absurd (hdeS.1 h) he0)
      have hNP := ih (puncture C j) 0 (fun h => absurd (hdeP.1 h) he0)
      rw [eps_of_not_de (fun h => he0 (hdeS.1 h)), hdHS] at hNS
      rw [eps_of_not_de (fun h => he0 (hdeP.1 h)), hdHP] at hNP
      rw [eps_of_not_de he]
      unfold Int.ModEq at *
      omega

/-! ## LCD codes (Section 5.2) -/

theorem step_lcd {C : Code (n + 1)}
    (ih : ∀ (D : Code n) (β : ℤ), (DoublyEven (hull D) → IsBrown D β) → (N D : ℤ) ≡ Fsum D β [ZMOD 8])
    (hC : IsLCD C) (hA : ∀ j, ∃ c ∈ C, c j ≠ 0) (β : ℤ) (hβ : DoublyEven (hull C) → IsBrown C β) :
    (N C : ℤ) ≡ Fsum C β [ZMOD 8] := by
  have hβC : IsBrown C β := hβ (de_of_isLCD hC)
  obtain ⟨u, hu⟩ := exists_charVec_of_isLCD hC
  obtain ⟨hβk, -, huβ⟩ := lem_2_3_c C hC u hu β hβC
  rw [Fsum_lcd hC hu]
  have hγ : 2 * gammaOf C β = (dim C : ℤ) - β := by
    unfold gammaOf; rw [dim_hull_of_isLCD hC]; unfold Int.ModEq at hβk; push_cast; omega
  by_cases heven : ∀ c ∈ C, wt c % 2 = 0
  · -- all weights even
    have hu0 : u = 0 := charVec_unique_of_isLCD hC (lem_2_3_b C hC heven).1 hu
    obtain ⟨z, hzC, hz⟩ := exists_z hC 0
    obtain ⟨hzj, ⟨hPL, hdP, hRP, hwP, hβP⟩, ⟨hdS, hHS, hwS, hRS, hWS⟩⟩ :=
      lem_4_3 C hC heven 0 (hA 0) z hzC hz
    have hej : (Pi.single (0 : Fin (n + 1)) 1 : Word (n + 1)) ∉ C := fun he => by
      have := heven _ he; rw [wt_single] at this; exact absurd this (by decide)
    have hN : (N C : ℤ) = N (puncture C 0) + N (shorten C 0) := by
      exact_mod_cast (lem_2_1_iii C 0 (hA 0) hej).2.2
    have hz0 : z ≠ 0 := by
      rintro rfl
      obtain ⟨c, hc, hc0⟩ := hA 0
      exact hc0 (by rw [← hz c hc, dot_zero_left])
    have hdz0 : del 0 z ≠ 0 := fun h => hz0 (del_inj_of_zeroAt (le_refl _) z (mem_zeroAt.2 hzj) h)
    have hwz : wt z % 2 = 0 := heven z hzC
    have hNP := ih (puncture C 0) (β - 2 * ((wt z / 2 % 2 : ℕ) : ℤ)) (fun _ => hβP β hβC)
    have hγP : gammaOf (puncture C 0) (β - 2 * ((wt z / 2 % 2 : ℕ) : ℤ))
        = gammaOf C β + ((wt z / 2 % 2 : ℕ) : ℤ) := by
      unfold gammaOf; rw [dim_hull_of_isLCD hPL, dim_hull_of_isLCD hC, hdP]; push_cast; omega
    rw [Fsum_lcd hPL ((hRP _).2 rfl), hwP, hγP] at hNP
    have hγS : gammaOf (shorten C 0) β + 1 = gammaOf C β := by
      unfold gammaOf; rw [hHS, dim_span_single hdz0, dim_hull_of_isLCD hC, ← hdS]; push_cast; omega
    have hFS := Fsum_two hdz0 hHS hRS hdz0.symm
    rw [hu0, wt_zero]
    rw [hu0, wt_zero] at huβ
    rcases (by omega : wt z / 2 % 2 = 0 ∨ wt z / 2 % 2 = 1) with hκ | hκ
    · have hβS : IsBrown (shorten C 0) β := by
        rw [IsBrown, hWS hκ β hβC, hHS, dim_span_single hdz0, hdS]
      have hNS := ih (shorten C 0) β (fun _ => hβS)
      rw [hFS, eps_span_single hHS, hwS, if_pos (by omega), hγS, wt_zero] at hNS
      rw [hκ, Nat.cast_zero, add_zero] at hNP
      unfold Int.ModEq at *
      omega
    · have hnde : ¬ DoublyEven (hull (shorten C 0)) := fun h => by
        have := h _ (by rw [hHS]; exact Submodule.mem_span_singleton_self _)
        rw [hwS] at this; omega
      have hNS := ih (shorten C 0) 0 (fun h => absurd h hnde)
      rw [hFS, eps_of_not_de hnde, wt_zero, hwS] at hNS
      rw [hκ, Nat.cast_one] at hNP
      have e : (gammaOf C β + 1 + 1) * (gammaOf C β + 1)
          = (gammaOf C β + 1) * gammaOf C β + 2 * gammaOf C β + 2 := by ring
      unfold Int.ModEq at *
      omega
  · -- a word of odd weight
    push_neg at heven
    obtain ⟨c, hc, hco⟩ := heven
    have hu0 : u ≠ 0 := by
      rintro rfl
      have h1 := hu.2 c hc
      rw [dot_zero_left] at h1
      have h2 := wt_mod_two c
      rw [← h1, ZMod.val_zero] at h2
      exact hco h2
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra h; push_neg at h; exact hu0 (funext h)
    rw [zmod2_ne_zero] at hj
    by_cases hej : (Pi.single j 1 : Word (n + 1)) ∈ C
    · -- `e_j ∈ C`
      have hN : (N C : ℤ) = N (shorten C j) := by exact_mod_cast lem_2_1_ii C j hej
      obtain ⟨hSL, hdS, hRS, hwS, hβS⟩ :=
        lem_4_2_short hC hu hj hej (fun c _ => dot_single_left j c)
      rw [wt_single] at hβS
      have hNS := ih (shorten C j) _ (fun _ => hβS β hβC)
      rw [Fsum_lcd hSL ((hRS _).2 rfl), hwS] at hNS
      have hγS : gammaOf (shorten C j) (β + ((1 % 4 : ℕ) : ℤ) - 2) = gammaOf C β := by
        unfold gammaOf; rw [dim_hull_of_isLCD hSL, dim_hull_of_isLCD hC, ← hdS]; push_cast; omega
      rw [hγS] at hNS
      have hw := wt_add u (Pi.single j 1)
      have hI := card_inter_odd_of_dot (show dot u (Pi.single j 1) = 1 by rw [dot_single_right, hj])
      have hI1 : (supp u ∩ supp (Pi.single j 1 : Word (n + 1))).card ≤ 1 := by
        have h := card_le_card (inter_subset_right : supp u ∩ supp (Pi.single j 1 : Word (n + 1)) ⊆ _)
        rwa [show (supp (Pi.single j 1 : Word (n + 1))).card = 1 from wt_single j] at h
      rw [wt_single] at hw
      unfold Int.ModEq at *
      omega
    · -- `e_j ∉ C`
      obtain ⟨z, hzC, hz⟩ := exists_z hC j
      obtain ⟨hwz, hzj, hcard, ⟨hSL, hdS, hRS, hwS, hβS⟩, ⟨hdP, hHP, hwdz, hRP, hWP⟩⟩ :=
        lem_4_2 C hC u hu j hj hej z hzC hz
      have hN : (N C : ℤ) = N (puncture C j) + N (shorten C j) := by
        exact_mod_cast (lem_2_1_iii C j ⟨u, hu.1, by rw [hj]; exact one_ne_zero⟩ hej).2.2
      have hdz0 : del j z ≠ 0 := by
        intro h
        rcases eq_of_del_eq_zero h with h' | h'
        · rw [h'] at hzj; exact zero_ne_one hzj
        · rw [h'] at hzC; exact hej hzC
      have hab : del j u ≠ del j (u + z) := by
        intro h
        rw [del_add] at h
        exact hdz0 (by simpa using h)
      have hFP := Fsum_two hdz0 hHP hRP hab
      have hNS := ih (shorten C j) _ (fun _ => hβS β hβC)
      rw [Fsum_lcd hSL ((hRS _).2 rfl), hwS] at hNS
      have hwdu := wt_del_of_one hj
      have hw := wt_add u z
      rw [hN]
      rcases (by omega : wt z % 4 = 1 ∨ wt z % 4 = 3) with hρ | hρ
      · have hβP : IsBrown (puncture C j) (β - 1) := by
          rw [IsBrown, hWP hρ β hβC, hHP, dim_span_single hdz0, hdP]
        have hNP := ih (puncture C j) (β - 1) (fun _ => hβP)
        rw [hFP, eps_span_single hHP, if_pos (by omega)] at hNP
        have hγP : gammaOf (puncture C j) (β - 1) = gammaOf C β := by
          unfold gammaOf; rw [hHP, dim_span_single hdz0, hdP, dim_hull_of_isLCD hC]; push_cast; omega
        have hγS : gammaOf (shorten C j) (β + ((wt z % 4 : ℕ) : ℤ) - 2) = gammaOf C β := by
          unfold gammaOf; rw [dim_hull_of_isLCD hSL, dim_hull_of_isLCD hC, ← hdS, hρ]; push_cast; omega
        rw [hγP] at hNP
        rw [hγS] at hNS
        unfold Int.ModEq at *
        omega
      · have hnde : ¬ DoublyEven (hull (puncture C j)) := fun h => by
          have := h _ (by rw [hHP]; exact Submodule.mem_span_singleton_self _)
          omega
        have hNP := ih (puncture C j) 0 (fun h => absurd h hnde)
        rw [hFP, eps_of_not_de hnde] at hNP
        have hγS : gammaOf (shorten C j) (β + ((wt z % 4 : ℕ) : ℤ) - 2) = gammaOf C β - 1 := by
          unfold gammaOf; rw [dim_hull_of_isLCD hSL, dim_hull_of_isLCD hC, ← hdS, hρ]; push_cast; omega
        rw [hγS] at hNS
        have e : (gammaOf C β - 1 + 1) * (gammaOf C β - 1)
            = (gammaOf C β + 1) * gammaOf C β - 2 * gammaOf C β := by ring
        unfold Int.ModEq at *
        omega

/-! ## The induction -/

theorem base_case (C : Code 0) (β : ℤ) (hβ : DoublyEven (hull C) → IsBrown C β) :
    (N C : ℤ) ≡ Fsum C β [ZMOD 8] := by
  have h0 : ∀ x : Word 0, x = 0 := fun x => funext fun i => Fin.elim0 i
  have hL : IsLCD C := eq_bot_iff.2 fun x _ => (Submodule.mem_bot _).2 (h0 x)
  have hk : dim C = 0 := Nat.le_zero.1 (dim_le_n C)
  have hu : IsCharVec C 0 := ⟨Submodule.zero_mem _, fun c _ => by rw [h0 c]⟩
  rw [Fsum_lcd hL hu, hk, wt_zero]
  have hN : N C = 1 := by
    unfold N
    have hS : ∀ S : Finset (Fin 0), IsInfoSet C S := fun S =>
      ⟨by rw [hk, card_eq_zero]; exact eq_empty_of_isEmpty S, fun c _ _ => h0 c⟩
    rw [filter_true_of_mem (fun S _ => hS S), card_univ, Fintype.card_finset, Fintype.card_fin, pow_zero]
  have hW : W C = 1 := by
    rw [W_eq, sum_eq_single (0 : Word 0) (fun b _ hb => absurd (h0 b) hb)
      (fun h => absurd (mem_filter_code.2 (Submodule.zero_mem C)) h), wt_zero, pow_zero]
  have hβC := (isBrown_lcd_iff hL).1 (hβ (de_of_isLCD hL))
  rw [hW, hk, pow_zero, one_mul] at hβC
  have h8 := omega_zpow_eq_one hβC.symm
  obtain ⟨q, hq⟩ : ∃ q, β = 8 * q := ⟨β / 8, by unfold Int.ModEq at h8; omega⟩
  have hγ : gammaOf C β = -4 * q := by
    unfold gammaOf; rw [hk, dim_hull_of_isLCD hL, hq]; push_cast; omega
  rw [hN, hγ]
  have e : 2 * ((-4 * q + 1) * (-4 * q)) = 8 * (q * (4 * q - 1)) := by ring
  unfold Int.ModEq
  omega

theorem main_sum : ∀ (n : ℕ) (C : Code n) (β : ℤ), (DoublyEven (hull C) → IsBrown C β) →
    (N C : ℤ) ≡ Fsum C β [ZMOD 8] := by
  intro n
  induction n with
  | zero => exact base_case
  | succ n ih =>
    intro C β hβ
    by_cases hA : ∃ j, ∀ c ∈ C, c j = 0
    · obtain ⟨j, hj⟩ := hA
      have hD : C ≤ zeroAt j := fun c hc => mem_zeroAt.2 (hj c hc)
      rw [(lem_2_1_i C j hj).1, ← Fsum_map_del hD β]
      exact ih (C.map (delLin j)) β fun h => (isBrown_map_del_iff hD β).2 (hβ ((de_hull_map_del_iff hD).1 h))
    · push_neg at hA
      by_cases hL : IsLCD C
      · exact step_lcd ih hL hA β hβ
      · obtain ⟨w, hw, hw0⟩ : ∃ w ∈ hull C, w ≠ 0 := by
          by_contra h
          push_neg at h
          exact hL (eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2 (h x hx))
        obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
          by_contra h; push_neg at h; exact hw0 (funext h)
        exact step_hull ih hw (zmod2_ne_zero.1 hj) β hβ

/-! ## Theorem 1.1 -/

open scoped Classical in
/-- Equation (2), the form of Theorem 1.1 with the sum over the characteristic vectors. -/
theorem thm_1_1_sum (C : Code n) (β : ℤ) (hβ : DoublyEven (hull C) → IsBrown C β) :
    (N C : ℤ) ≡ 2 ^ dim (hull C) * (1 + (dim C : ℤ)) - (∑ r ∈ univ.filter (IsCharVec C), (wt r : ℤ))
      + 4 * eps C * binom (gammaOf C β + 1) (2 - (dim (hull C) : ℤ)) [ZMOD 8] :=
  main_sum n C β hβ

/-- Theorem 1.1. -/
theorem thm_1_1 (C : Code n) (r : Word n) (hr : IsCharVec C r) (β : ℤ)
    (hβ : DoublyEven (hull C) → IsBrown C β) :
    (N C : ℤ) ≡ mainRHS C r β [ZMOD 8] := by
  have h := main_sum n C β hβ
  rwa [Fsum_eq_mainRHS hr] at h

end InfoSetsMod8.Formal
