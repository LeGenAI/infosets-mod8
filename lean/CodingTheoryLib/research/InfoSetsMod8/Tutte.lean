import CodingTheoryLib.research.InfoSetsMod8.Tripartition
import CodingTheoryLib.research.InfoSetsMod8.Main
import CodingTheoryLib.research.InfoSetsMod8.Corollaries
import CodingTheoryLib.research.InfoSetsMod8.Greene

/-!
# Corollary 1.5: Theorem 1.1 in terms of the Tutte polynomial

Greene's theorem at `(1, i)` (`greene`, proved in `Greene.lean`) gives `W_C(1,i) = i^{n-k} (1-i)^k T(i,-i)`;
with `i = ω^2` and `1 - i = √2 ω^{-1}` this is `W_C(1,i) = √2^k ω^{2n-3k} T(i,-i)` (`tu_greene`). So
`T(i,-i) = √2^h ω^θ` iff `β = θ + 2n - 3k` is a Brown invariant (`tu_tutte_iff_isBrown`), and Corollary 1.5 is
Theorem 1.1 rewritten with `N(C) = T(1,1)`, `k = r(E)` and `t = |U(C)|` (Remark 2.5). The cases `b = 0` and
`b = 1` follow from Corollary 1.4(iii) and 1.4(ii).
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-- `i^{n-k} (1-i)^k = √2^k ω^{2n-3k}`. -/
theorem tu_factor (C : Code n) :
    Complex.I ^ (n - dim C) * (1 - Complex.I) ^ dim C
      = (Real.sqrt 2 : ℂ) ^ dim C * omega ^ (2 * (n : ℤ) - 3 * (dim C : ℤ)) := by
  have hk := dim_le_n C
  have e : 2 * (n : ℤ) - 3 * (dim C : ℤ) = ((2 * (n - dim C) : ℕ) : ℤ) + -(dim C : ℤ) := by
    push_cast [Nat.cast_sub hk]; ring
  rw [← sqrt2_mul_omega_inv, ← omega_sq, mul_pow, ← pow_mul, inv_pow, e, zpow_add₀ omega_ne_zero,
    zpow_natCast, zpow_neg, zpow_natCast]
  ring

/-- Greene's theorem at `(1, i)` in the form `W_C(1,i) = √2^k ω^{2n-3k} T(i,-i)`. -/
theorem tu_greene (C : Code n) :
    W C = (Real.sqrt 2 : ℂ) ^ dim C * omega ^ (2 * (n : ℤ) - 3 * (dim C : ℤ))
      * tutte C Complex.I (-Complex.I) := by
  rw [greene, tu_factor]

theorem tu_factor_ne_zero (C : Code n) :
    (Real.sqrt 2 : ℂ) ^ dim C * omega ^ (2 * (n : ℤ) - 3 * (dim C : ℤ)) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ sqrt2_ne_zero) (zpow_ne_zero _ omega_ne_zero)

/-- `T(i,-i) = √2^h ω^θ` iff `θ + 2n - 3k` is a Brown invariant of `C`. -/
theorem tu_tutte_iff_isBrown (C : Code n) (θ : ℤ) :
    tutte C Complex.I (-Complex.I) = (Real.sqrt 2 : ℂ) ^ dim (hull C) * omega ^ θ ↔
      IsBrown C (θ + (2 * (n : ℤ) - 3 * (dim C : ℤ))) := by
  rw [isBrown_iff, tu_greene, zpow_add₀ omega_ne_zero, pow_add]
  constructor
  · intro h
    rw [h]; ring
  · intro h
    apply mul_left_cancel₀ (tu_factor_ne_zero C)
    linear_combination h

/-- `T(i,-i) = 0` iff `W_C(1,i) = 0`. -/
theorem tu_W_eq_zero_iff (C : Code n) : W C = 0 ↔ tutte C Complex.I (-Complex.I) = 0 := by
  rw [tu_greene, mul_eq_zero, or_iff_right (tu_factor_ne_zero C)]

theorem tu_not_de_of_tutte_eq_zero {C : Code n} (h0 : tutte C Complex.I (-Complex.I) = 0) :
    ¬ DoublyEven (hull C) := fun hde => by
  obtain ⟨β, hβ⟩ := (lem_2_4_beta C).2.1 hde
  exact W_ne_zero_of_isBrown hβ ((tu_W_eq_zero_iff C).2 h0)

theorem tu_de_of_tutte_ne_zero {C : Code n} (h0 : tutte C Complex.I (-Complex.I) ≠ 0) :
    DoublyEven (hull C) := by
  by_contra h
  exact h0 ((tu_W_eq_zero_iff C).1 ((lem_2_4_beta C).1 h))

/-- Corollary 1.5(i). -/
theorem cor_1_5_i (C : Code n) (h0 : tutte C Complex.I (-Complex.I) = 0) :
    tutte C (1 : ℤ) 1 ≡ 2 ^ dim (hull C) * (1 + (rk C univ : ℤ) - (tripU C).card)
        - (if dim (hull C) = 0 then 0 else 2 ^ (dim (hull C) - 1) * ((hullSupp C).card : ℤ)) [ZMOD 8] := by
  have hnde := tu_not_de_of_tutte_eq_zero h0
  obtain ⟨r, hr⟩ := exists_charVec C
  have h := thm_1_1 C r hr 0 (fun hde => absurd hde hnde)
  unfold mainRHS at h
  rw [eps_of_not_de hnde, mul_zero, zero_mul, add_zero] at h
  rw [tutte_one_one, mn_rk_univ, rem_2_5_1 C r hr]
  exact h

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
  have hde := tu_de_of_tutte_ne_zero h0
  refine ⟨?_, fun θ hθ => ?_⟩
  · obtain ⟨β, hβ⟩ := (lem_2_4_beta C).2.1 hde
    have hpar := ((lem_2_4_beta C).2.2.1 β hβ).2.1
    refine ⟨β - (2 * (n : ℤ) - 3 * (dim C : ℤ)), ?_, ?_⟩
    · unfold Int.ModEq at *; omega
    · rw [exp_brown, tu_tutte_iff_isBrown, sub_add_cancel]
      exact hβ
  · rw [exp_brown, tu_tutte_iff_isBrown] at hθ
    have hpar := ((lem_2_4_beta C).2.2.1 _ hθ).2.1
    have hγ : gammaOf C (θ + (2 * (n : ℤ) - 3 * (dim C : ℤ)))
        = 2 * (dim C : ℤ) - (n : ℤ) - ((dim (hull C) : ℤ) + θ) / 2 := by
      unfold gammaOf; unfold Int.ModEq at hpar; omega
    obtain ⟨r, hr⟩ := exists_charVec C
    have h := thm_1_1 C r hr _ (fun _ => hθ)
    unfold mainRHS at h
    rw [eps_of_de hde, mul_one, hγ] at h
    rw [tutte_one_one, mn_rk_univ, rem_2_5_1 C r hr]
    exact h

/-! ## The cases `b = 0` and `b = 1` -/

theorem tu_hull_span_of_dim_one {C : Code n} (hb : dim (hull C) = 1) :
    ∃ w : Word n, w ≠ 0 ∧ hull C = Submodule.span (ZMod 2) {w} := by
  have hne : hull C ≠ ⊥ := fun h => by rw [h, dim_bot] at hb; exact zero_ne_one hb
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨w, hw0, (eq_of_le_of_dim_le ((Submodule.span_le).2 (Set.singleton_subset_iff.2 hw)) ?_).symm⟩
  exact hb.trans_le (dim_span_single hw0).symm.le

/-- Corollary 1.5, the case `b = 0`. -/
theorem cor_1_5_b0 (C : Code n) (hb : dim (hull C) = 0) :
    (∃ ν : ℕ, tutte C Complex.I (-Complex.I) = Complex.I ^ ν) ∧
    ∀ ν : ℕ, tutte C Complex.I (-Complex.I) = Complex.I ^ ν →
      tutte C (1 : ℤ) 1 ≡ 1 + 2 * ((n : ℤ) + ν) [ZMOD 4] := by
  have hL : IsLCD C := dim_eq_zero.1 hb
  refine ⟨?_, fun ν hν => ?_⟩
  · obtain ⟨β, hβ⟩ := (lem_2_4_beta C).2.1 (de_of_isLCD hL)
    have hpar := ((lem_2_4_beta C).2.2.1 β hβ).2.1
    have hT : tutte C Complex.I (-Complex.I) = omega ^ (β - (2 * (n : ℤ) - 3 * (dim C : ℤ))) := by
      have h := (tu_tutte_iff_isBrown C (β - (2 * (n : ℤ) - 3 * (dim C : ℤ)))).2
        (by rw [sub_add_cancel]; exact hβ)
      rw [h, hb, pow_zero, one_mul]
    refine ⟨((β - (2 * (n : ℤ) - 3 * (dim C : ℤ))) / 2 % 4).toNat, ?_⟩
    rw [hT, ← omega_sq, ← pow_mul, ← zpow_natCast]
    apply omega_zpow_of_modEq
    have h0 : 0 ≤ (β - (2 * (n : ℤ) - 3 * (dim C : ℤ))) / 2 % 4 := Int.emod_nonneg _ (by norm_num)
    push_cast [Int.toNat_of_nonneg h0]
    rw [hb] at hpar
    unfold Int.ModEq at *
    omega
  · have hT : tutte C Complex.I (-Complex.I)
        = (Real.sqrt 2 : ℂ) ^ dim (hull C) * omega ^ ((2 * ν : ℕ) : ℤ) := by
      rw [hν, hb, pow_zero, one_mul, zpow_natCast, pow_mul, omega_sq]
    have hβ := (tu_tutte_iff_isBrown C _).1 hT
    obtain ⟨u, hu⟩ := exists_charVec C
    have h := (cor_1_4_iii C hL u hu).2 _ hβ
    rw [tutte_one_one]
    unfold Int.ModEq at *
    push_cast at *
    omega

/-- Corollary 1.5, the case `b = 1`. -/
theorem cor_1_5_b1 (C : Code n) (hb : dim (hull C) = 1) :
    (tutte C Complex.I (-Complex.I) = 0 → tutte C (1 : ℤ) 1 ≡ 2 [ZMOD 4]) ∧
    (tutte C Complex.I (-Complex.I) ≠ 0 → tutte C (1 : ℤ) 1 ≡ 0 [ZMOD 4]) := by
  obtain ⟨w, hw0, hH⟩ := tu_hull_span_of_dim_one hb
  have hN := cor_1_4_ii C w hw0 hH
  have hwH : w ∈ hull C := by rw [hH]; exact Submodule.mem_span_singleton_self w
  have hwe := wt_even_of_dot (hull_selfOrth C w hwH w hwH)
  have hde : DoublyEven (hull C) ↔ 4 ∣ wt w := by
    refine ⟨fun h => h w hwH, fun h x hx => ?_⟩
    rw [hH] at hx
    rcases mem_span_single.1 hx with rfl | rfl
    · rw [wt_zero]; exact dvd_zero 4
    · exact h
  rw [tutte_one_one]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have h4 : ¬ 4 ∣ wt w := fun h => tu_not_de_of_tutte_eq_zero h0 (hde.2 h)
    unfold Int.ModEq at *
    omega
  · have h4 := hde.1 (tu_de_of_tutte_ne_zero h0)
    unfold Int.ModEq at *
    omega

end InfoSetsMod8.Formal
