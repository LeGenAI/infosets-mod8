import CodingTheoryLib.research.InfoSetsMod8.Corollaries
import CodingTheoryLib.research.InfoSetsMod8.MacWilliams
import CodingTheoryLib.research.InfoSetsMod8.SpanningTrees

/-!
# Self-orthogonal and self-dual codes, graphs (Section 6), and Remark 7.1
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## Helpers -/

theorem s6_mem_codeSupp {D : Code n} {i : Fin n} : i ∈ codeSupp D ↔ ∃ x ∈ D, x i ≠ 0 := by
  unfold codeSupp; simp

theorem s6_hullSupp_eq (C : Code n) : hullSupp C = codeSupp (hull C) := by
  ext i; rw [mem_hullSupp, s6_mem_codeSupp]

theorem s6_hull_of_so {C : Code n} (hso : C ≤ dual C) : hull C = C := inf_eq_left.2 hso

theorem s6_charVec_zero_of_so {C : Code n} (hso : C ≤ dual C) : IsCharVec C 0 :=
  ⟨C.zero_mem, fun c hc => by rw [show dot 0 c = 0 by simp [dot]]; exact (hso hc c hc).symm⟩

theorem s6_tInv_zero (C : Code n) : tInv C 0 = 0 := by
  unfold tInv
  rw [card_eq_zero, sdiff_eq_empty_iff_subset]
  intro i hi
  exact absurd rfl (mem_supp.1 hi)

theorem s6_single_not_mem_of_so {C : Code n} (hso : C ≤ dual C) (j : Fin n) :
    (Pi.single j 1 : Word n) ∉ C := fun h => by
  have := hso h _ h
  rw [dot_single_left] at this
  simp at this

/-- Every coordinate is in the support of a self-dual code. -/
theorem s6_exists_ne_zero_of_sd {C : Code n} (hsd : C = dual C) (j : Fin n) : ∃ c ∈ C, c j ≠ 0 := by
  by_contra h
  push_neg at h
  apply s6_single_not_mem_of_so (hsd ▸ le_refl C : C ≤ dual C) j
  rw [hsd, mem_dual]
  intro x hx
  rw [dot_single_right]
  exact h x (hsd ▸ hx)

theorem s6_hullSupp_univ_of_sd {C : Code n} (hsd : C = dual C) : hullSupp C = univ := by
  rw [eq_univ_iff_forall]
  intro j
  obtain ⟨c, hc, hcj⟩ := s6_exists_ne_zero_of_sd hsd j
  exact mem_hullSupp.2 ⟨c, by rw [s6_hull_of_so (hsd ▸ le_refl C : C ≤ dual C)]; exact hc, hcj⟩

theorem s6_two_dim_of_sd {C : Code n} (hsd : C = dual C) : 2 * dim C = n := by
  have h := dim_add_dim_dual C
  rw [← hsd] at h
  omega

theorem s6_dvd_of_modEq {a : ℕ} {m : ℕ} (h : (a : ℤ) ≡ 0 [ZMOD (m : ℤ)]) : m ∣ a := by
  exact Int.natCast_dvd_natCast.1 (Int.modEq_zero_iff_dvd.1 h)

/-- A one-dimensional hull is spanned by a nonzero word. -/
theorem s6_exists_span_of_one {C : Code n} (hh : dim (hull C) = 1) :
    ∃ w : Word n, w ≠ 0 ∧ hull C = Submodule.span (ZMod 2) {w} := by
  have hne : hull C ≠ ⊥ := fun h => by rw [h, dim_bot] at hh; exact absurd hh (by norm_num)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨w, hw0, (eq_of_le_of_dim_le ((Submodule.span_singleton_le_iff_mem w _).2 hw) ?_).symm⟩
  rw [dim_span_single hw0, hh]

/-- The dual of the punctured code of a self-dual code is the shortened code. -/
theorem s6_dual_puncture {C : Code (n + 1)} (hsd : C = dual C) (j : Fin (n + 1)) :
    dual (puncture C j) = shorten C j := by
  have hso : C ≤ dual C := hsd ▸ le_refl C
  have h0 := s6_exists_ne_zero_of_sd hsd j
  have h1 := s6_single_not_mem_of_so hso j
  obtain ⟨hdP, hdS, -⟩ := lem_2_1_iii C j h0 h1
  have h2 := s6_two_dim_of_sd hsd
  have hP := dim_add_dim_dual (puncture C j)
  refine (eq_of_le_of_dim_le ?_ (by omega)).symm
  intro s hs
  rw [mem_dual]
  intro p hp
  obtain ⟨x, hx, hxj, rfl⟩ := mn_mem_shorten.1 hs
  obtain ⟨y, hy, rfl⟩ := mn_mem_puncture.1 hp
  rw [dot_del', hxj, mul_zero, add_zero]
  exact hso hx y hy

theorem s6_shorten_le_puncture (C : Code (n + 1)) (j : Fin (n + 1)) : shorten C j ≤ puncture C j :=
  Submodule.map_mono inf_le_left

/-! ## Corollary 6.1 -/

open scoped Classical in
/-- Corollary 6.1; `s = |supp(C)|`, `ε = 1` iff `C` is doubly-even. -/
theorem cor_6_1 (C : Code n) (hso : C ≤ dual C) :
    (dim C = 2 → (N C : ℤ) ≡ 4 * (1 + (if DoublyEven C then 1 else 0)) - 2 * ((codeSupp C).card : ℤ) [ZMOD 8]) ∧
      (dim C = 3 → (N C : ℤ) ≡ 4 * ((codeSupp C).card : ℤ) [ZMOD 8]) ∧
      (4 ≤ dim C → (N C : ℤ) ≡ 0 [ZMOD 8]) := by
  have hH := s6_hull_of_so hso
  have hs : sInv C = (codeSupp C).card := by unfold sInv; rw [s6_hullSupp_eq, hH]
  refine ⟨fun h2 => ?_, fun h3 => ?_, fun h4 => ?_⟩
  · have h := cor_1_2_c C (by rw [hH]; exact h2) 0 (s6_charVec_zero_of_so hso)
    rw [s6_tInv_zero, hs, h2] at h
    have he : eps C = if DoublyEven C then 1 else 0 := by
      by_cases hde : DoublyEven C
      · rw [if_pos hde]; exact eps_of_de (by rw [hH]; exact hde)
      · rw [if_neg hde]; exact eps_of_not_de (by rw [hH]; exact hde)
    rw [← he]
    unfold Int.ModEq at *
    push_cast at h
    omega
  · have h := cor_1_2_d C (by rw [hH]; exact h3)
    rwa [hs] at h
  · exact cor_1_2_e C (by rw [hH]; exact h4)

/-- Corollary 6.1, last sentence. -/
theorem cor_6_1_selfdual (C : Code n) (hsd : C = dual C) (hn : 6 ≤ n) : 8 ∣ N C := by
  have hso : C ≤ dual C := hsd ▸ le_refl C
  have hH := s6_hull_of_so hso
  have h2 := s6_two_dim_of_sd hsd
  apply s6_dvd_of_modEq
  rcases Nat.lt_or_ge (dim C) 4 with h4 | h4
  · have h3 : dim (hull C) = 3 := by rw [hH]; omega
    have h := cor_1_2_d C h3
    have hs : sInv C = n := by unfold sInv; rw [s6_hullSupp_univ_of_sd hsd, card_univ, Fintype.card_fin]
    rw [hs] at h
    unfold Int.ModEq at *
    push_cast at *
    omega
  · exact cor_1_2_e C (by rw [hH]; exact h4)

/-! ## Corollary 6.2 -/

/-- Corollary 6.2 (for a self-dual code of length `n + 1`). -/
theorem cor_6_2 (C : Code (n + 1)) (hsd : C = dual C) (j : Fin (n + 1)) :
    N C = 2 * N (puncture C j) ∧ hull (puncture C j) = shorten C j ∧
      2 * (dim (shorten C j) + 1) = n + 1 ∧
      ∀ (r : Word n) (β : ℤ), IsCharVec (puncture C j) r →
        (DoublyEven (hull (puncture C j)) → IsBrown (puncture C j) β) →
        (N C : ℤ) ≡ 2 * mainRHS (puncture C j) r β [ZMOD 16] := by
  have hso : C ≤ dual C := hsd ▸ le_refl C
  obtain ⟨-, hdS, hN⟩ := lem_2_1_iii C j (s6_exists_ne_zero_of_sd hsd j) (s6_single_not_mem_of_so hso j)
  have hD := s6_dual_puncture hsd j
  have hNS : N (shorten C j) = N (puncture C j) := by rw [← hD, N_dual]
  have hN2 : N C = 2 * N (puncture C j) := by rw [hN, hNS]; ring
  have h2 := s6_two_dim_of_sd hsd
  refine ⟨hN2, ?_, by omega, fun r β hr hβ => ?_⟩
  · unfold hull; rw [hD]; exact inf_eq_right.2 (s6_shorten_le_puncture C j)
  · have h := thm_1_1 (puncture C j) r hr β hβ
    rw [hN2]
    unfold Int.ModEq at *
    push_cast
    omega

/-- Corollary 6.2, last sentence. -/
theorem cor_6_2_particular (C : Code (n + 1)) (hsd : C = dual C) :
    (10 ≤ n + 1 → 16 ∣ N C) ∧
      (n + 1 = 8 → ∀ j, (N C : ℤ) ≡ 8 * (codeSupp (shorten C j)).card [ZMOD 16]) := by
  refine ⟨fun h10 => ?_, fun h8 j => ?_⟩
  · obtain ⟨hN2, hH, hd, -⟩ := cor_6_2 C hsd 0
    have h := cor_1_2_e (puncture C 0) (by rw [hH]; omega)
    apply s6_dvd_of_modEq
    rw [hN2]
    unfold Int.ModEq at *
    push_cast at *
    omega
  · obtain ⟨hN2, hH, hd, -⟩ := cor_6_2 C hsd j
    have h := cor_1_2_d (puncture C j) (by rw [hH]; omega)
    have hs : sInv (puncture C j) = (codeSupp (shorten C j)).card := by
      unfold sInv; rw [s6_hullSupp_eq, hH]
    rw [hs] at h
    rw [hN2]
    unfold Int.ModEq at *
    push_cast at *
    omega

/-! ## Corollary 6.5 (graphs) -/

section Graphs

variable {v m : ℕ}

theorem s6_isBrown_of_W {C : Code m} {e : ℕ} (he : dim C + dim (hull C) = e) {β : ℤ}
    (h : W C = (Real.sqrt 2 : ℂ) ^ e * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4)) : IsBrown C β := by
  unfold IsBrown; rw [he]; exact h

theorem s6_W_of_isBrown {C : Code m} {e : ℕ} (he : dim C + dim (hull C) = e) {β : ℤ} (h : IsBrown C β) :
    W C = (Real.sqrt 2 : ℂ) ^ e * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4) := by
  unfold IsBrown at h; rw [he] at h; exact h

/-- Corollary 6.5(a); here `U = supp(u)` for the characteristic vector `u`, and `γ = (|V| - 1 - β)/2`. -/
theorem cor_6_5_a {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 2 ≤ v) (hconn : Connects ends univ)
    (hb : dim (hull (cutSpace ends)) = 0) :
    (∀ u, IsCharVec (cutSpace ends) u →
      (∃ y ∈ dual (cutSpace ends), Disjoint (supp u) (supp y) ∧ supp u ∪ supp y = univ) ∧
      ∀ x ∈ cutSpace ends, ∀ y ∈ dual (cutSpace ends),
        Disjoint (supp x) (supp y) → supp x ∪ supp y = univ → supp x = supp u) ∧
    (∃ β : ℤ, W (cutSpace ends)
      = (Real.sqrt 2 : ℂ) ^ (v - 1) * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4)) ∧
    ∀ u, IsCharVec (cutSpace ends) u → ∀ β : ℤ, W (cutSpace ends)
        = (Real.sqrt 2 : ℂ) ^ (v - 1) * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4) →
      (numSpanningTrees ends : ℤ) ≡ (v : ℤ) - ((supp u).card : ℤ)
        + 2 * (((v : ℤ) - 1 - β) / 2) * (((v : ℤ) - 1 - β) / 2 + 1) [ZMOD 8] := by
  set C := cutSpace ends with hCdef
  have hL : IsLCD C := dim_eq_zero.1 hb
  have hk := cutSpace_dim ends hv hconn
  rw [← hCdef] at hk
  have he : dim C + dim (hull C) = v - 1 := by omega
  obtain ⟨-, -, -, hpart⟩ := lem_2_2_c C hL
  refine ⟨fun u hu => ⟨⟨1 - u, (isCharVec_iff_one_sub.1 hu).2, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact (hpart u hu u hu.1 _ (isCharVec_iff_one_sub.1 hu).2).2 ⟨rfl, rfl⟩
  · intro x hx y hy hdis hcov
    rw [((hpart u hu x hx y hy).1 ⟨hdis, hcov⟩).1]
  · obtain ⟨β, hβ⟩ := (lem_2_4_beta C).2.1 (de_of_isLCD hL)
    exact ⟨β, s6_W_of_isBrown he hβ⟩
  · intro u hu β hW
    have hβ := s6_isBrown_of_W he hW
    have h := cor_1_2_a C hL u hu β hβ
    rw [numSpanningTrees_eq_N ends (by omega) hconn]
    have hg : gammaOf C β = ((v : ℤ) - 1 - β) / 2 := by
      unfold gammaOf; rw [hb]; congr 1; push_cast; omega
    rw [hg] at h
    have hk' : (1 : ℤ) + (dim C : ℤ) = v := by omega
    rw [hk'] at h
    exact h

open scoped Classical in
/-- Corollary 6.5(b); here `U = supp(r) \ B`, `ε = 1` iff `4 ∣ |D_0|`, and `γ = (|V| - 2 - β)/2`. -/
theorem cor_6_5_b {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 2 ≤ v) (hconn : Connects ends univ)
    (D0 : Word m) (hD0 : D0 ≠ 0) (hH : hull (cutSpace ends) = Submodule.span (ZMod 2) {D0}) :
    (4 ∣ wt D0 → ∃ β : ℤ, W (cutSpace ends)
      = (Real.sqrt 2 : ℂ) ^ v * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4)) ∧
    ∀ r, IsCharVec (cutSpace ends) r → ∀ β : ℤ, (4 ∣ wt D0 → W (cutSpace ends)
        = (Real.sqrt 2 : ℂ) ^ v * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4)) →
      (numSpanningTrees ends : ℤ) ≡ 2 * ((v : ℤ) - ((supp r \ hullSupp (cutSpace ends)).card : ℤ)) - (wt D0 : ℤ)
        + 4 * (if 4 ∣ wt D0 then 1 else 0) * (((v : ℤ) - 2 - β) / 2 + 1) [ZMOD 8] := by
  set C := cutSpace ends with hCdef
  have hk := cutSpace_dim ends hv hconn
  rw [← hCdef] at hk
  have h1 : dim (hull C) = 1 := by rw [hH]; exact dim_span_single hD0
  have he : dim C + dim (hull C) = v := by omega
  have hD0H : D0 ∈ hull C := by rw [hH]; exact Submodule.mem_span_singleton_self D0
  have hde_iff : DoublyEven (hull C) ↔ 4 ∣ wt D0 := by
    constructor
    · intro hde; exact hde D0 hD0H
    · intro h4 x hx
      rw [hH] at hx
      rcases mem_span_single.1 hx with rfl | rfl
      · rw [wt_zero]; exact dvd_zero 4
      · exact h4
  refine ⟨fun h4 => ?_, fun r hr β hW => ?_⟩
  · obtain ⟨β, hβ⟩ := (lem_2_4_beta C).2.1 (hde_iff.2 h4)
    exact ⟨β, s6_W_of_isBrown he hβ⟩
  · have hβ : DoublyEven (hull C) → IsBrown C β := fun hde => s6_isBrown_of_W he (hW (hde_iff.1 hde))
    have h := cor_1_2_b C D0 hD0 hH r hr β hβ
    rw [numSpanningTrees_eq_N ends (by omega) hconn]
    have hg : gammaOf C β = ((v : ℤ) - 2 - β) / 2 := by
      unfold gammaOf; rw [h1]; congr 1; push_cast; omega
    have heps : eps C = if 4 ∣ wt D0 then 1 else 0 := by
      by_cases h4 : 4 ∣ wt D0
      · rw [if_pos h4]; exact eps_of_de (hde_iff.2 h4)
      · rw [if_neg h4]; exact eps_of_not_de (fun hde => h4 (hde_iff.1 hde))
    rw [hg, heps] at h
    have hk' : (1 : ℤ) + (dim C : ℤ) - (tInv C r : ℤ) = (v : ℤ) - ((supp r \ hullSupp C).card : ℤ) := by
      unfold tInv; omega
    rw [hk'] at h
    exact h

/-- Corollary 6.5(c); here `ε = 1` iff every bicycle has size divisible by `4`. -/
theorem cor_6_5_c {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 2 ≤ v) (hconn : Connects ends univ)
    (hb : dim (hull (cutSpace ends)) = 2) (r : Word m) (hr : IsCharVec (cutSpace ends) r) :
    (numSpanningTrees ends : ℤ) ≡ 4 * ((v : ℤ) + ((supp r \ hullSupp (cutSpace ends)).card : ℤ) + eps (cutSpace ends))
        - 2 * ((hullSupp (cutSpace ends)).card : ℤ) [ZMOD 8] := by
  have hk := cutSpace_dim ends hv hconn
  have h := cor_1_2_c (cutSpace ends) hb r hr
  rw [numSpanningTrees_eq_N ends (by omega) hconn]
  unfold tInv sInv at h
  unfold Int.ModEq at *
  omega

end Graphs

/-! ## Remark 7.1 -/

/-- Remark 7.1, the general part: `2^{min(h,2)}` divides `N(C)`, and `8 ∣ N(C)` when `h ≥ 4`, and when `h = 3` and
`s` is even. -/
theorem rem_7_1 (C : Code n) :
    2 ^ min (dim (hull C)) 2 ∣ N C ∧ (4 ≤ dim (hull C) → 8 ∣ N C) ∧
      (dim (hull C) = 3 → Even (sInv C) → 8 ∣ N C) := by
  refine ⟨?_, fun h4 => s6_dvd_of_modEq (cor_1_2_e C h4), fun h3 hs => ?_⟩
  · rcases Nat.lt_or_ge (dim (hull C)) 2 with h2 | h2
    · interval_cases hh : dim (hull C)
      · simp
      · obtain ⟨w, hw, hH⟩ := s6_exists_span_of_one hh
        have h := cor_1_4_ii C w hw hH
        have hwH : w ∈ hull C := by rw [hH]; exact Submodule.mem_span_singleton_self w
        have hww := wt_even_of_dot (hull_selfOrth C w hwH w hwH)
        rw [min_eq_left (by norm_num : 1 ≤ 2), pow_one]
        apply s6_dvd_of_modEq
        unfold Int.ModEq at *
        push_cast at *
        omega
    · rw [min_eq_right h2]
      exact s6_dvd_of_modEq (by have := cor_1_4_i C h2; push_cast; exact this)
  · have h := cor_1_2_d C h3
    obtain ⟨t, ht⟩ := hs
    apply s6_dvd_of_modEq
    rw [ht] at h
    unfold Int.ModEq at *
    push_cast at *
    omega

end InfoSetsMod8.Formal
