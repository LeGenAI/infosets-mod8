import CodingTheoryLib.research.InfoSetsMod8.Tripartition
import CodingTheoryLib.research.InfoSetsMod8.Main
import CodingTheoryLib.research.InfoSetsMod8.MacWilliams

/-!
# Duality (Remark 7.3)

`C` and `C^⊥` have the same number of information sets (`N_dual`) and the same hull; the classes `U(C)` and
`U(C^⊥)` partition the complement of `B(C)` (Remark 2.5), so `t(C^⊥) = n - s - t`. The MacWilliams identity at
`(1, i)` with `conj ω = ω^{-1}` and `1 + i = √2 ω` gives `β(C^⊥) = n - β(C)` (`du_isBrown_dual`), and then
`γ(C^⊥) = -γ - h`. The invariance of the right-hand side of (1) under duality follows from Theorem 1.1 applied to
`C` and to `C^⊥`, since `N(C^⊥) = N(C)`.
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-- `conj ω = ω^{-1}`. -/
theorem du_conj_omega : (starRingEnd ℂ) omega = omega⁻¹ := by
  have h := congr_arg (starRingEnd ℂ) sqrt2_mul_omega
  rw [map_mul, Complex.conj_ofReal, map_add, map_one, Complex.conj_I] at h
  apply mul_left_cancel₀ sqrt2_ne_zero
  rw [h, sqrt2_mul_omega_inv]
  ring

/-- `β(C^⊥) = n - β(C)`. -/
theorem du_isBrown_dual {C : Code n} {β : ℤ} (hβ : IsBrown C β) : IsBrown (dual C) ((n : ℤ) - β) := by
  rw [isBrown_iff] at hβ ⊢
  have hmw := macWilliams_I C
  rw [hβ, map_mul, map_pow, Complex.conj_ofReal, map_zpow₀, du_conj_omega, inv_zpow'] at hmw
  have hn := dim_add_dim_dual C
  have hsq : (Real.sqrt 2 : ℂ) ^ n = (Real.sqrt 2 : ℂ) ^ dim C * (Real.sqrt 2 : ℂ) ^ dim (dual C) := by
    rw [← pow_add, hn]
  apply mul_right_cancel₀ (pow_ne_zero (dim C) (two_ne_zero : (2 : ℂ) ≠ 0))
  rw [hmw, hull_dual, ← sqrt2_mul_omega, ← sqrt2_pow_two_mul, mul_pow, hsq, zpow_sub₀ omega_ne_zero,
    zpow_natCast, zpow_neg]
  ring

/-- `γ(C^⊥) = -γ - h`. -/
theorem du_gammaOf_dual {C : Code n} {β : ℤ} (hβ : IsBrown C β) :
    gammaOf (dual C) ((n : ℤ) - β) = -gammaOf C β - dim (hull C) := by
  have hn : (dim C : ℤ) + dim (dual C) = n := by exact_mod_cast dim_add_dim_dual C
  have hpar := ((lem_2_4_beta C).2.2.1 β hβ).2.1
  unfold gammaOf
  rw [hull_dual]
  unfold Int.ModEq at hpar
  omega

/-- `t(C^⊥) + s + t = n`. -/
theorem du_tInv_dual {C : Code n} {r r' : Word n} (hr : IsCharVec C r) (hr' : IsCharVec (dual C) r') :
    tInv (dual C) r' + sInv C + tInv C r = n := by
  have h1 : tInv (dual C) r' = ((univ \ hullSupp C) \ tripU C).card := by
    rw [tInv, ← rem_2_5_1 (dual C) r' hr', tp_tripU_dual]
  have h2 : tInv C r = (tripU C).card := by
    rw [tInv, rem_2_5_1 C r hr]
  have hsub : tripU C ⊆ univ \ hullSupp C := fun j hj =>
    mem_sdiff.2 ⟨mem_univ j, (tp_mem_tripU.1 hj).1⟩
  have h3 := card_sdiff_add_card_eq_card hsub
  have h4 := card_sdiff_add_card_eq_card (subset_univ (hullSupp C))
  rw [card_univ, Fintype.card_fin] at h4
  rw [h1, h2, sInv]
  omega

/-- Remark 7.3: `N(C^⊥) = N(C)`; `C` and `C^⊥` have the same hull; `t(C^⊥) = n - s - t`; the MacWilliams identity
at `(1, i)`; `β(C^⊥) = n - β(C)` and `γ(C^⊥) = -γ - h`; the right-hand side of (1) is invariant under duality. -/
theorem rem_7_3 (C : Code n) :
    N (dual C) = N C ∧ hull (dual C) = hull C ∧
      (∀ r r', IsCharVec C r → IsCharVec (dual C) r' → tInv (dual C) r' + sInv C + tInv C r = n) ∧
      W (dual C) * 2 ^ dim C = (1 + Complex.I) ^ n * (starRingEnd ℂ) (W C) ∧
      (∀ β : ℤ, IsBrown C β → IsBrown (dual C) (n - β) ∧
        gammaOf (dual C) (n - β) = -gammaOf C β - dim (hull C)) ∧
      ∀ (r r' : Word n) (β : ℤ), IsCharVec C r → IsCharVec (dual C) r' →
        (DoublyEven (hull C) → IsBrown C β) → mainRHS (dual C) r' (n - β) ≡ mainRHS C r β [ZMOD 8] := by
  refine ⟨N_dual C, hull_dual C, fun r r' hr hr' => du_tInv_dual hr hr', macWilliams_I C,
    fun β hβ => ⟨du_isBrown_dual hβ, du_gammaOf_dual hβ⟩, fun r r' β hr hr' hβ => ?_⟩
  have h1 := thm_1_1 C r hr β hβ
  have h2 := thm_1_1 (dual C) r' hr' ((n : ℤ) - β) fun hde =>
    du_isBrown_dual (hβ (by rwa [hull_dual] at hde))
  rw [N_dual] at h2
  exact h2.symm.trans h1

end InfoSetsMod8.Formal
