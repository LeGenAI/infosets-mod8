import CodingTheoryLib.research.InfoSetsMod8.Corollaries
import CodingTheoryLib.research.InfoSetsMod8.Det
import CodingTheoryLib.research.InfoSetsMod8.OrthBasis

/-!
# Corollaries 6.3 and 6.4

Even LCD codes and the Arf invariant (Corollary 6.3), and orthonormal `0/1` matrices (Corollary 6.4), both from
Corollary 1.2(a).
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## Congruences modulo `8` -/

/-- `2g(g+1) mod 8` depends only on `g mod 4`. -/
theorem sm_two_mul_mod8 (g : ℤ) : 2 * g * (g + 1) ≡ 2 * (g % 4) * (g % 4 + 1) [ZMOD 8] := by
  have hg : g = 4 * (g / 4) + g % 4 := (Int.mul_ediv_add_emod g 4).symm
  generalize g / 4 = q at hg
  generalize g % 4 = r at hg ⊢
  subst hg
  exact Int.modEq_iff_dvd.2 ⟨-(4 * q * q + q * (2 * r + 1)), by ring⟩

/-- `2g(g+1) ≡ 4` if `g ≡ 1, 2` and `≡ 0 (mod 8)` if `g ≡ 0, 3 (mod 4)`. -/
theorem sm_two_mul_cases (g : ℤ) :
    (g % 4 = 0 ∧ 2 * g * (g + 1) % 8 = 0) ∨ (g % 4 = 1 ∧ 2 * g * (g + 1) % 8 = 4) ∨
      (g % 4 = 2 ∧ 2 * g * (g + 1) % 8 = 4) ∨ (g % 4 = 3 ∧ 2 * g * (g + 1) % 8 = 0) := by
  have h := sm_two_mul_mod8 g
  unfold Int.ModEq at h
  have hr : g % 4 = 0 ∨ g % 4 = 1 ∨ g % 4 = 2 ∨ g % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] at h <;> omega

/-- `3^a ≡ 1` for even `a` and `≡ 3 (mod 8)` for odd `a`. -/
theorem sm_three_pow_cases (a : ℕ) :
    ((3 : ℤ) ^ a % 8 = 1 ∧ a % 2 = 0) ∨ ((3 : ℤ) ^ a % 8 = 3 ∧ a % 2 = 1) := by
  induction a with
  | zero => left; norm_num
  | succ m ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with ⟨h, hm⟩ | ⟨h, hm⟩
    · right; rw [h]; exact ⟨by norm_num, by omega⟩
    · left; rw [h]; exact ⟨by norm_num, by omega⟩

/-- `3^a + 2a ≡ 1 + 2a(a+1) (mod 8)`. -/
theorem sm_three_pow (a : ℕ) :
    (3 : ℤ) ^ a + 2 * (a : ℤ) ≡ 1 + 2 * (a : ℤ) * ((a : ℤ) + 1) [ZMOD 8] := by
  have h3 := sm_three_pow_cases a
  have hc := sm_two_mul_cases (a : ℤ)
  unfold Int.ModEq
  generalize (3 : ℤ) ^ a = X at h3 ⊢
  generalize 2 * (a : ℤ) * ((a : ℤ) + 1) = P at hc ⊢
  omega

/-! ## Corollary 6.3 -/

/-- The Arf invariant is `0` or `1`. -/
theorem sm_arf_cases (C : Code n) : arf C = 0 ∨ arf C = 1 := by
  unfold arf
  split_ifs <;> simp

open scoped Classical in
/-- Corollary 6.3; `δ_k = 1` iff `k ≡ 2, 4 (mod 8)`. -/
theorem cor_6_3 (C : Code n) (hC : IsLCD C) (heven : ∀ c ∈ C, wt c % 2 = 0) :
    (N C : ℤ) ≡ 1 + (dim C : ℤ) + 4 * (arf C : ℤ) + 4 * (if dim C % 8 = 2 ∨ dim C % 8 = 4 then 1 else 0)
      [ZMOD 8] := by
  obtain ⟨h0, hk, hW⟩ := lem_2_3_b C hC heven
  have hk2 : dim C % 2 = 0 := Nat.even_iff.1 hk
  have ha := sm_arf_cases C
  have hβ : IsBrown C (4 * (arf C : ℤ)) := by
    rw [isBrown_lcd_iff hC, hW, omega_zpow_four_mul, zpow_natCast]
    have hsq : (Real.sqrt 2 : ℂ) ^ dim C = 2 ^ (dim C / 2) := by
      rw [show dim C = 2 * (dim C / 2) by omega, sqrt2_pow_two_mul]
      congr 1; omega
    rw [hsq]; ring
  have h := cor_1_2_a C hC 0 h0 _ hβ
  rw [wt_zero, Nat.cast_zero] at h
  have hg : gammaOf C (4 * (arf C : ℤ))
      = ((dim C : ℤ) - (dim (hull C) : ℤ) - 4 * (arf C : ℤ)) / 2 := rfl
  have hh := dim_hull_of_isLCD hC
  have hc := sm_two_mul_cases (gammaOf C (4 * (arf C : ℤ)))
  generalize gammaOf C (4 * (arf C : ℤ)) = g at h hg hc
  generalize 2 * g * (g + 1) = P at h hc
  unfold Int.ModEq at *
  split_ifs with hd <;> omega

/-! ## Corollary 6.4 -/

/-- For a `0/1` matrix, the weight of a row modulo `2` is the integer row sum. -/
theorem sm_wt_row {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) (h01 : ∀ l j, G l j = 0 ∨ G l j = 1)
    (l : Fin k) : (wt (rowsMod2 G l) : ℤ) = ∑ j, G l j := by
  rw [wt_eq_sum, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases h01 l j with h | h
  · simp [rowsMod2, h]
  · simp only [rowsMod2, h, Int.cast_one]
    rfl

/-- The sum of the rows modulo `2` is the vector of column sums modulo `2`. -/
theorem sm_sum_rows {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) :
    ∑ l, rowsMod2 G l = fun j => ((∑ l, G l j : ℤ) : ZMod 2) := by
  funext j
  rw [Finset.sum_apply, Int.cast_sum]
  rfl

/-- The first congruence of Corollary 6.4. -/
theorem sm_cor_6_4_first {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) (h01 : ∀ l j, G l j = 0 ∨ G l j = 1)
    (horth : ∀ l m, (∑ j, G l j * G m j) % 2 = if l = m then 1 else 0) :
    (N (rowCode G) : ℤ) ≡ (3 : ℤ) ^ (univ.filter fun l => (∑ j, G l j) % 4 = 3).card + (k : ℤ)
        + 2 * ((univ.filter fun l => (∑ j, G l j) % 4 = 3).card : ℤ)
        - (wt (fun j => ((∑ l, G l j : ℤ) : ZMod 2)) : ℤ) [ZMOD 8] := by
  have h1 : ∀ l, dot (rowsMod2 G l) (rowsMod2 G l) = 1 := fun l => by
    have := rows_orth_mod2 G horth l l
    rw [if_pos rfl] at this
    exact this
  have h0 : ∀ l m, l ≠ m → dot (rowsMod2 G l) (rowsMod2 G m) = 0 := fun l m hlm => by
    have := rows_orth_mod2 G horth l m
    rw [if_neg hlm] at this
    exact this
  have hspan : Submodule.span (ZMod 2) (Set.range (rowsMod2 G)) = rowCode G := rfl
  have hLCD : IsLCD (rowCode G) := ob_isLCD_span (rowsMod2 G) h1 h0
  have hdim := dim_rowCode_orthonormal G h01 horth
  have hh := dim_hull_of_isLCD hLCD
  have hu : IsCharVec (rowCode G) (fun j => ((∑ l, G l j : ℤ) : ZMod 2)) := by
    have := ob_charVec (rowsMod2 G) h1 h0 hspan
    rwa [sm_sum_rows] at this
  have ha' : (univ.filter fun l => wt (rowsMod2 G l) % 4 = 3)
      = univ.filter fun l => (∑ j, G l j) % 4 = 3 := by
    refine filter_congr fun l _ => ?_
    have := sm_wt_row G h01 l
    constructor <;> intro h <;> omega
  have hβ : IsBrown (rowCode G)
      ((k : ℤ) - 2 * ((univ.filter fun l => (∑ j, G l j) % 4 = 3).card : ℤ)) := by
    unfold IsBrown
    rw [hdim, hh, add_zero, ob_W_prod (rowsMod2 G) h1 h0 hspan, ← ha']
    exact ob_prod_factor k (fun l => wt (rowsMod2 G l)) (fun l => ob_wt_odd (h1 l))
  have h := cor_1_2_a (rowCode G) hLCD _ hu _ hβ
  have hga : gammaOf (rowCode G) ((k : ℤ) - 2 * ((univ.filter fun l => (∑ j, G l j) % 4 = 3).card : ℤ))
      = ((univ.filter fun l => (∑ j, G l j) % 4 = 3).card : ℤ) := by
    unfold gammaOf
    rw [hdim, hh]
    omega
  rw [hga, hdim] at h
  have h3 := sm_three_pow (univ.filter fun l => (∑ j, G l j) % 4 = 3).card
  unfold Int.ModEq at *
  omega

open scoped Classical in
/-- Corollary 6.4. -/
theorem cor_6_4 {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) (h01 : ∀ l j, G l j = 0 ∨ G l j = 1)
    (horth : ∀ l m, (∑ j, G l j * G m j) % 2 = if l = m then 1 else 0) :
    (N (rowCode G) : ℤ) ≡ (3 : ℤ) ^ (univ.filter fun l => (∑ j, G l j) % 4 = 3).card + (k : ℤ)
        + 2 * ((univ.filter fun l => (∑ j, G l j) % 4 = 3).card : ℤ)
        - (wt (fun j => ((∑ l, G l j : ℤ) : ZMod 2)) : ℤ) [ZMOD 8] ∧
      numDetTwo G % 2 = (univ.filter fun j => (∑ l, G l j) % 4 = 2).card % 2 := by
  have h1 := sm_cor_6_4_first G h01 horth
  refine ⟨h1, ?_⟩
  have hd1 := rem_3_2_1 G h01 (dim_rowCode_orthonormal G h01 horth)
  have hd2 := det_gram_orthonormal G h01 horth
  unfold Int.ModEq at *
  omega

end InfoSetsMod8.Formal
