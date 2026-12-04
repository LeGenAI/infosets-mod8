import CodingTheoryLib.research.InfoSetsMod8.Main

/-!
# Corollaries 1.2 and 1.4

The special cases of Theorem 1.1 for small hulls.
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## Helpers -/

/-- An integer `β` that is a Brown invariant whenever the hull is doubly-even. -/
theorem cr_exists_beta (C : Code n) : ∃ β : ℤ, DoublyEven (hull C) → IsBrown C β := by
  by_cases hde : DoublyEven (hull C)
  · obtain ⟨β, hβ⟩ := (lem_2_4_beta C).2.1 hde
    exact ⟨β, fun _ => hβ⟩
  · exact ⟨0, fun h => absurd h hde⟩

theorem cr_hullSupp_span_single {C : Code n} {w : Word n} (hH : hull C = Submodule.span (ZMod 2) {w}) :
    hullSupp C = supp w := by
  ext i
  rw [mem_hullSupp, mem_supp]
  constructor
  · rintro ⟨x, hx, hxi⟩
    rw [hH] at hx
    rcases mem_span_single.1 hx with rfl | rfl
    · exact absurd rfl hxi
    · exact hxi
  · intro hwi
    exact ⟨w, by rw [hH]; exact Submodule.mem_span_singleton_self w, hwi⟩

/-- The support of a two-dimensional hull has even size. -/
theorem cr_sInv_even_of_two {C : Code n} (hh : dim (hull C) = 2) : sInv C % 2 = 0 := by
  let bs := Module.finBasisOfFinrankEq (ZMod 2) (hull C) hh
  have ha : (bs 0 : Word n) ∈ hull C := (bs 0).2
  have hb : (bs 1 : Word n) ∈ hull C := (bs 1).2
  have hB : hullSupp C = supp (bs 0 : Word n) ∪ supp (bs 1 : Word n) := by
    ext i
    rw [mem_hullSupp, mem_union, mem_supp, mem_supp]
    constructor
    · rintro ⟨x, hx, hxi⟩
      have hx' := bs.sum_repr ⟨x, hx⟩
      rw [Fin.sum_univ_two] at hx'
      have hxi' := congrArg (fun y : hull C => (y : Word n) i) hx'
      simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxi'
      by_contra hc
      push_neg at hc
      apply hxi
      rw [← hxi', hc.1, hc.2, mul_zero, mul_zero, add_zero]
    · rintro (h | h)
      · exact ⟨_, ha, h⟩
      · exact ⟨_, hb, h⟩
  have hca := wt_even_of_dot (hull_selfOrth C _ ha _ ha)
  have hcb := wt_even_of_dot (hull_selfOrth C _ hb _ hb)
  have hcab := card_inter_even_of_dot (hull_selfOrth C _ ha _ hb)
  have hu := card_union_add_card_inter (supp (bs 0 : Word n)) (supp (bs 1 : Word n))
  unfold sInv
  rw [hB]
  unfold wt at hca hcb
  omega

theorem cr_mainRHS_one {C : Code n} {w : Word n} (hw : w ≠ 0) (hH : hull C = Submodule.span (ZMod 2) {w})
    (r : Word n) (β : ℤ) :
    mainRHS C r β = 2 * (1 + (dim C : ℤ) - tInv C r) - (wt w : ℤ) + 4 * eps C * (gammaOf C β + 1) := by
  have h1 : dim (hull C) = 1 := by rw [hH]; exact dim_span_single hw
  have hs : sInv C = wt w := by unfold sInv; rw [cr_hullSupp_span_single hH]; rfl
  unfold mainRHS
  rw [h1, hs, if_neg one_ne_zero, Nat.cast_one, show (2 : ℤ) - 1 = 1 by norm_num, binom_one]
  ring

theorem cr_mainRHS_two {C : Code n} (hh : dim (hull C) = 2) (r : Word n) (β : ℤ) :
    mainRHS C r β = 4 * (1 + (dim C : ℤ) - tInv C r) - 2 * (sInv C : ℤ) + 4 * eps C := by
  unfold mainRHS
  rw [hh, if_neg two_ne_zero, show ((2 : ℕ) : ℤ) = 2 by norm_num, sub_self, binom_zero]
  ring

theorem cr_mainRHS_ge3 {C : Code n} (hh : 3 ≤ dim (hull C)) (r : Word n) (β : ℤ) :
    mainRHS C r β = 2 ^ dim (hull C) * (1 + (dim C : ℤ) - tInv C r)
      - 2 ^ (dim (hull C) - 1) * (sInv C : ℤ) := by
  have hneg : (2 : ℤ) - (dim (hull C) : ℤ) < 0 := by omega
  unfold mainRHS
  rw [if_neg (by omega : dim (hull C) ≠ 0), binom_neg hneg, mul_zero, add_zero]

/-- `N(C) ≡ 2^h (1 + k - t) - 2^{h-1} s (mod 8)` for `h ≥ 3`. -/
theorem cr_ge3 (C : Code n) (hh : 3 ≤ dim (hull C)) :
    ∃ r, IsCharVec C r ∧ (N C : ℤ) ≡ 2 ^ dim (hull C) * (1 + (dim C : ℤ) - tInv C r)
      - 2 ^ (dim (hull C) - 1) * (sInv C : ℤ) [ZMOD 8] := by
  obtain ⟨r, hr⟩ := exists_charVec C
  obtain ⟨β, hβ⟩ := cr_exists_beta C
  have h := thm_1_1 C r hr β hβ
  rw [cr_mainRHS_ge3 hh] at h
  exact ⟨r, hr, h⟩

/-! ## Corollary 1.2 -/

/-- Corollary 1.2(a). -/
theorem cor_1_2_a (C : Code n) (hC : IsLCD C) (u : Word n) (hu : IsCharVec C u) (β : ℤ)
    (hβ : IsBrown C β) :
    (N C : ℤ) ≡ 1 + (dim C : ℤ) - (wt u : ℤ) + 2 * gammaOf C β * (gammaOf C β + 1) [ZMOD 8] := by
  have h : (N C : ℤ) ≡ Fsum C β [ZMOD 8] := thm_1_1_sum C β (fun _ => hβ)
  rw [Fsum_lcd hC hu β] at h
  rw [show 2 * gammaOf C β * (gammaOf C β + 1) = 2 * ((gammaOf C β + 1) * gammaOf C β) by ring]
  exact h

/-- Corollary 1.2(b). -/
theorem cor_1_2_b (C : Code n) (w : Word n) (hw : w ≠ 0) (hH : hull C = Submodule.span (ZMod 2) {w})
    (r : Word n) (hr : IsCharVec C r) (β : ℤ) (hβ : DoublyEven (hull C) → IsBrown C β) :
    (N C : ℤ) ≡ 2 * (1 + (dim C : ℤ) - (tInv C r : ℤ)) - (wt w : ℤ) + 4 * eps C * (gammaOf C β + 1) [ZMOD 8] := by
  have h := thm_1_1 C r hr β hβ
  rwa [cr_mainRHS_one hw hH r β] at h

/-- Corollary 1.2(c). -/
theorem cor_1_2_c (C : Code n) (hh : dim (hull C) = 2) (r : Word n) (hr : IsCharVec C r) :
    (N C : ℤ) ≡ 4 * (1 + (dim C : ℤ) + (tInv C r : ℤ) + eps C) - 2 * (sInv C : ℤ) [ZMOD 8] := by
  obtain ⟨β, hβ⟩ := cr_exists_beta C
  have h := thm_1_1 C r hr β hβ
  rw [cr_mainRHS_two hh r β] at h
  unfold Int.ModEq at *
  omega

/-- Corollary 1.2(d). -/
theorem cor_1_2_d (C : Code n) (hh : dim (hull C) = 3) : (N C : ℤ) ≡ 4 * (sInv C : ℤ) [ZMOD 8] := by
  obtain ⟨r, _, h⟩ := cr_ge3 C (by omega)
  rw [hh] at h
  norm_num at h
  unfold Int.ModEq at *
  omega

/-- Corollary 1.2(e). -/
theorem cor_1_2_e (C : Code n) (hh : 4 ≤ dim (hull C)) : (N C : ℤ) ≡ 0 [ZMOD 8] := by
  obtain ⟨r, _, h⟩ := cr_ge3 C (by omega)
  obtain ⟨m, hm⟩ : ∃ m, dim (hull C) = m + 4 := ⟨dim (hull C) - 4, by omega⟩
  rw [hm, show m + 4 - 1 = m + 3 by omega] at h
  refine h.trans (Int.modEq_zero_iff_dvd.2 ⟨2 ^ m * (2 * (1 + (dim C : ℤ) - tInv C r) - (sInv C : ℤ)), ?_⟩)
  ring

/-! ## Corollary 1.4 -/

/-- Corollary 1.4(i). -/
theorem cor_1_4_i (C : Code n) (hh : 2 ≤ dim (hull C)) : (N C : ℤ) ≡ 0 [ZMOD 4] := by
  rcases Nat.lt_or_ge (dim (hull C)) 3 with h3 | h3
  · have h2 : dim (hull C) = 2 := by omega
    obtain ⟨r, hr⟩ := exists_charVec C
    have h := cor_1_2_c C h2 r hr
    have hs := cr_sInv_even_of_two h2
    unfold Int.ModEq at *
    omega
  · obtain ⟨r, _, h⟩ := cr_ge3 C h3
    obtain ⟨m, hm⟩ : ∃ m, dim (hull C) = m + 3 := ⟨dim (hull C) - 3, by omega⟩
    rw [hm, show m + 3 - 1 = m + 2 by omega] at h
    have h4 := Int.ModEq.of_dvd (by norm_num : (4 : ℤ) ∣ 8) h
    refine h4.trans (Int.modEq_zero_iff_dvd.2 ⟨2 ^ m * (2 * (1 + (dim C : ℤ) - tInv C r) - (sInv C : ℤ)), ?_⟩)
    ring

/-- Corollary 1.4(ii). -/
theorem cor_1_4_ii (C : Code n) (w : Word n) (hw : w ≠ 0) (hH : hull C = Submodule.span (ZMod 2) {w}) :
    (N C : ℤ) ≡ (wt w : ℤ) [ZMOD 4] := by
  obtain ⟨r, hr⟩ := exists_charVec C
  obtain ⟨β, hβ⟩ := cr_exists_beta C
  have h := cor_1_2_b C w hw hH r hr β hβ
  have hwH : w ∈ hull C := by rw [hH]; exact Submodule.mem_span_singleton_self w
  have h1 : dim (hull C) = 1 := by rw [hH]; exact dim_span_single hw
  have hww := wt_even_of_dot (hull_selfOrth C w hwH w hwH)
  have hrw : dot r w = 0 := by rw [hr.2 w (hull_le C hwH)]; exact hull_selfOrth C w hwH w hwH
  have hI := card_inter_even_of_dot hrw
  have hsplit := card_sdiff_add_card_inter (supp r) (supp w)
  have hpar := (lem_2_4_beta C).2.2.2 r hr
  rw [h1] at hpar
  have ht : tInv C r = (supp r \ supp w).card := by unfold tInv; rw [cr_hullSupp_span_single hH]
  rw [ht] at h
  have e : 4 * eps C * (gammaOf C β + 1) = 4 * (eps C * (gammaOf C β + 1)) := by ring
  rw [e] at h
  unfold wt at hpar
  generalize eps C * (gammaOf C β + 1) = X at h
  unfold Int.ModEq at *
  push_cast at *
  omega

/-- Corollary 1.4(iii). -/
theorem cor_1_4_iii (C : Code n) (hC : IsLCD C) (u : Word n) (hu : IsCharVec C u) :
    (N C : ℤ) ≡ 1 + (dim C : ℤ) - (wt u : ℤ) [ZMOD 4] ∧
      ∀ β : ℤ, IsBrown C β → (N C : ℤ) ≡ 1 + (dim C : ℤ) - β [ZMOD 4] := by
  have key : ∀ β : ℤ, IsBrown C β → (N C : ℤ) ≡ 1 + (dim C : ℤ) - (wt u : ℤ) [ZMOD 4] := by
    intro β hβ
    have h := cor_1_2_a C hC u hu β hβ
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self (gammaOf C β)
    rw [mul_assoc, ht] at h
    have h4 := Int.ModEq.of_dvd (by norm_num : (4 : ℤ) ∣ 8) h
    unfold Int.ModEq at *
    omega
  obtain ⟨β0, hβ0⟩ := (lem_2_4_beta C).2.1 (de_of_isLCD hC)
  refine ⟨key β0 hβ0, fun β hβ => ?_⟩
  have h := key β hβ
  have hc := (lem_2_3_c C hC u hu β hβ).2.2
  unfold Int.ModEq at *
  omega

end InfoSetsMod8.Formal
