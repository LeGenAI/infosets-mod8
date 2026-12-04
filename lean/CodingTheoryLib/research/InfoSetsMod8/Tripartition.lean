import CodingTheoryLib.research.InfoSetsMod8.Section4
import CodingTheoryLib.research.InfoSetsMod8.Minors

/-!
# The principal tripartition (Remark 2.5)

For a coordinate `j ∉ B(C)` the unit vector `e_j` is orthogonal to the hull, so `e_j = x + y` with `x ∈ C` and
`y ∈ C^⊥` (`tp_exists_decomp`). For every such decomposition `c · x = c_j` for all `c ∈ C` (`tp_dot_decomp`),
so `x_j = x · x = r_j` for every characteristic vector `r`; hence `U(C) = supp(r) \ B(C)`.

Puncturing and shortening at `j ∉ B(C)`: the image of the hull under deleting `j` lies in the hulls of both
`C \ j` and `C / j` (`tp_le_puncture`, `tp_le_shorten`). If `x_j = 1`, then `del j x` is a new hull word of `C \ j`
(when `e_j ∉ C`) and the hull of `C / j` is the image of the hull of `C`; if `x_j = 0` the roles are exchanged
(when `j` is not a loop).
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## Decompositions `e_j = x + y` -/

/-- For `j ∉ B(C)`, `e_j ∈ C + C^⊥`. -/
theorem tp_exists_decomp {C : Code n} {j : Fin n} (hj : j ∉ hullSupp C) :
    ∃ x ∈ C, ∃ y ∈ dual C, (Pi.single j 1 : Word n) = x + y := by
  have he : (Pi.single j 1 : Word n) ∈ dual (hull C) := fun h hh => by
    rw [dot_single_right]; exact hull_coord_zero hj hh
  rw [hull, dual_inf, dual_dual] at he
  obtain ⟨y, hy, x, hx, hxy⟩ := Submodule.mem_sup.1 he
  exact ⟨x, hx, y, hy, by rw [← hxy, add_comm]⟩

/-- If `e_j = x + y` with `x ∈ C`, `y ∈ C^⊥`, then `c · x = c_j` for every `c ∈ C`. -/
theorem tp_dot_decomp {C : Code n} {j : Fin n} {x y : Word n} (hy : y ∈ dual C)
    (he : (Pi.single j 1 : Word n) = x + y) {c : Word n} (hc : c ∈ C) : dot c x = c j := by
  have h := dot_single_right j c
  rw [he, dot_add_right, hy c hc, add_zero] at h
  exact h

theorem tp_wt_odd_iff (x : Word n) : wt x % 2 = 1 ↔ dot x x = 1 := by
  rw [wt_mod_two]
  rcases zmod2_cases (dot x x) with h | h <;> rw [h] <;> decide

/-- Remark 2.5: for `j ∉ B(C)`, `e_j = x + y` with `x ∈ C`, `y ∈ C^⊥`; for every such decomposition `wt(x)` is
odd iff `r_j = 1`, and iff `x_j = 1`. -/
theorem rem_2_5_0 (C : Code n) (j : Fin n) (hj : j ∉ hullSupp C) :
    (∃ x ∈ C, ∃ y ∈ dual C, (Pi.single j 1 : Word n) = x + y) ∧
    ∀ x ∈ C, ∀ y ∈ dual C, (Pi.single j 1 : Word n) = x + y → ∀ r, IsCharVec C r →
      (wt x % 2 = 1 ↔ r j = 1) ∧ (wt x % 2 = 1 ↔ x j = 1) := by
  refine ⟨tp_exists_decomp hj, fun x hx y hy he r hr => ?_⟩
  have h1 : dot x x = x j := tp_dot_decomp hy he hx
  have h2 : dot x x = r j := by rw [← hr.2 x hx]; exact tp_dot_decomp hy he hr.1
  rw [tp_wt_odd_iff]
  exact ⟨by rw [h2], by rw [h1]⟩

theorem tp_mem_tripU {C : Code n} {j : Fin n} :
    j ∈ tripU C ↔ j ∉ hullSupp C ∧ ∃ x ∈ C, ∃ y ∈ dual C, (Pi.single j 1 : Word n) = x + y ∧ x j = 1 := by
  unfold tripU
  simp only [mem_filter, mem_sdiff, mem_univ, true_and]

/-- For `j ∉ B(C)` and any decomposition `e_j = x + y`, `j ∈ U(C)` iff `x_j = 1`. -/
theorem tp_mem_tripU_iff {C : Code n} {j : Fin n} (hj : j ∉ hullSupp C) {x y : Word n} (hx : x ∈ C)
    (hy : y ∈ dual C) (he : (Pi.single j 1 : Word n) = x + y) : j ∈ tripU C ↔ x j = 1 := by
  rw [tp_mem_tripU]
  constructor
  · rintro ⟨-, x', hx', y', hy', he', hx'j⟩
    obtain ⟨r, hr⟩ := exists_charVec C
    have a := (rem_2_5_0 C j hj).2 x hx y hy he r hr
    have b := (rem_2_5_0 C j hj).2 x' hx' y' hy' he' r hr
    exact a.2.1 (a.1.2 (b.1.1 (b.2.2 hx'j)))
  · intro h
    exact ⟨hj, x, hx, y, hy, he, h⟩

/-- Remark 2.5: `U(C) = supp(r) \ B(C)`, so `t = |U(C)|`. -/
theorem rem_2_5_1 (C : Code n) (r : Word n) (hr : IsCharVec C r) :
    tripU C = supp r \ hullSupp C := by
  ext j
  rw [mem_sdiff, mem_supp']
  by_cases hj : j ∈ hullSupp C
  · exact ⟨fun h => absurd hj (tp_mem_tripU.1 h).1, fun h => absurd hj h.2⟩
  · obtain ⟨x, hx, y, hy, he⟩ := tp_exists_decomp hj
    rw [tp_mem_tripU_iff hj hx hy he]
    have a := (rem_2_5_0 C j hj).2 x hx y hy he r hr
    exact ⟨fun h => ⟨a.1.1 (a.2.2 h), hj⟩, fun h => a.2.1 (a.1.2 h.1)⟩

theorem tp_hullSupp_dual (C : Code n) : hullSupp (dual C) = hullSupp C := by
  ext i
  rw [mem_hullSupp, mem_hullSupp, hull_dual]

/-- The two classes outside `B(C)` are exchanged by duality. -/
theorem tp_tripU_dual (C : Code n) : tripU (dual C) = (univ \ hullSupp C) \ tripU C := by
  ext j
  rw [mem_sdiff, mem_sdiff]
  simp only [mem_univ, true_and]
  by_cases hj : j ∈ hullSupp C
  · have h' : j ∉ tripU (dual C) := fun h =>
      (tp_mem_tripU.1 h).1 (by rw [tp_hullSupp_dual]; exact hj)
    exact ⟨fun h => absurd h h', fun h => absurd hj h.1⟩
  · obtain ⟨x, hx, y, hy, he⟩ := tp_exists_decomp hj
    have hj' : j ∉ hullSupp (dual C) := by rw [tp_hullSupp_dual]; exact hj
    have hx' : x ∈ dual (dual C) := by rw [dual_dual]; exact hx
    rw [tp_mem_tripU_iff hj' hy hx' (by rw [he, add_comm]), tp_mem_tripU_iff hj hx hy he]
    have hsum : x j + y j = 1 := by
      have h := congr_fun he j
      rw [Pi.single_eq_same, Pi.add_apply] at h
      exact h.symm
    constructor
    · intro h
      refine ⟨hj, fun h' => ?_⟩
      rw [h, h'] at hsum
      exact absurd hsum (by decide)
    · rintro ⟨-, h⟩
      rcases zmod2_cases (x j) with h' | h'
      · rw [h', zero_add] at hsum; exact hsum
      · exact absurd h' h

/-! ## Puncturing and shortening at `j ∉ B(C)` -/

theorem tp_hull_le_zeroAt {C : Code n} {j : Fin n} (hj : j ∉ hullSupp C) : hull C ≤ zeroAt j :=
  fun _ hx => mem_zeroAt.2 (hull_coord_zero hj hx)

theorem tp_dim_map_hull {C : Code (n + 1)} {j : Fin (n + 1)} (hj : j ∉ hullSupp C) :
    dim ((hull C).map (delLin j)) = dim (hull C) :=
  dim_map_del (del_inj_of_zeroAt (tp_hull_le_zeroAt hj))

theorem tp_le_puncture {C : Code (n + 1)} {j : Fin (n + 1)} (hj : j ∉ hullSupp C) :
    (hull C).map (delLin j) ≤ hull (puncture C j) := by
  intro z hz
  obtain ⟨h, hh, rfl⟩ := mem_map_del.1 hz
  refine ⟨mn_mem_puncture.2 ⟨h, hh.1, rfl⟩, fun c' hc' => ?_⟩
  obtain ⟨c, hc, rfl⟩ := mn_mem_puncture.1 hc'
  rw [dot_del', hh.2 c hc, hull_coord_zero hj hh, mul_zero, add_zero]

theorem tp_le_shorten {C : Code (n + 1)} {j : Fin (n + 1)} (hj : j ∉ hullSupp C) :
    (hull C).map (delLin j) ≤ hull (shorten C j) := by
  intro z hz
  obtain ⟨h, hh, rfl⟩ := mem_map_del.1 hz
  refine ⟨mn_mem_shorten.2 ⟨h, hh.1, hull_coord_zero hj hh, rfl⟩, fun c' hc' => ?_⟩
  obtain ⟨c, hc, -, rfl⟩ := mn_mem_shorten.1 hc'
  rw [dot_del', hh.2 c hc, hull_coord_zero hj hh, mul_zero, add_zero]

/-- If `e_j = x + y` with `x_j = 1`, the hull of `C / j` is contained in the image of the hull of `C`. -/
theorem tp_shorten_le_of_one {C : Code (n + 1)} {j : Fin (n + 1)} {x y : Word (n + 1)} (hx : x ∈ C)
    (hy : y ∈ dual C) (he : (Pi.single j 1 : Word (n + 1)) = x + y) (hxj : x j = 1) :
    hull (shorten C j) ≤ (hull C).map (delLin j) := by
  intro z hz
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨c, hc, hcj, rfl⟩ := mn_mem_shorten.1 hz1
  refine mem_map_del.2 ⟨c, ⟨hc, fun c'' hc'' => ?_⟩, rfl⟩
  rcases zmod2_cases (c'' j) with h | h
  · have h' := hz2 _ (mn_mem_shorten.2 ⟨c'', hc'', h, rfl⟩)
    rwa [dot_del', hcj, mul_zero, add_zero] at h'
  · have ha : (c'' + x) j = 0 := by rw [Pi.add_apply, h, hxj, zmod2_add_self]
    have h' := hz2 _ (mn_mem_shorten.2 ⟨c'' + x, C.add_mem hc'' hx, ha, rfl⟩)
    rw [dot_del', hcj, mul_zero, add_zero, dot_add_left, dot_comm x c, tp_dot_decomp hy he hc, hcj,
      add_zero] at h'
    exact h'

/-- If `e_j = x + y` with `x_j = 0`, the hull of `C \ j` is contained in the image of the hull of `C`. -/
theorem tp_puncture_le_of_zero {C : Code (n + 1)} {j : Fin (n + 1)} {x y : Word (n + 1)} (hx : x ∈ C)
    (hy : y ∈ dual C) (he : (Pi.single j 1 : Word (n + 1)) = x + y) (hxj : x j = 0) :
    hull (puncture C j) ≤ (hull C).map (delLin j) := by
  intro z hz
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨c, hc, rfl⟩ := mn_mem_puncture.1 hz1
  have hcj : c j = 0 := by
    have h' := hz2 _ (mn_mem_puncture.2 ⟨x, hx, rfl⟩)
    rw [dot_del', hxj, zero_mul, add_zero, dot_comm, tp_dot_decomp hy he hc] at h'
    exact h'
  refine mem_map_del.2 ⟨c, ⟨hc, fun c'' hc'' => ?_⟩, rfl⟩
  have h' := hz2 _ (mn_mem_puncture.2 ⟨c'', hc'', rfl⟩)
  rwa [dot_del', hcj, mul_zero, add_zero] at h'

/-- If `e_j = x + y` with `x_j = 1` and `e_j ∉ C`, `del j x` is a new word of the hull of `C \ j`. -/
theorem tp_lt_puncture_of_one {C : Code (n + 1)} {j : Fin (n + 1)} (hB : j ∉ hullSupp C)
    (h1 : (Pi.single j 1 : Word (n + 1)) ∉ C) {x y : Word (n + 1)} (hx : x ∈ C)
    (hy : y ∈ dual C) (he : (Pi.single j 1 : Word (n + 1)) = x + y) (hxj : x j = 1) :
    (hull C).map (delLin j) < hull (puncture C j) := by
  refine SetLike.lt_iff_le_and_exists.2 ⟨tp_le_puncture hB, del j x, ?_, ?_⟩
  · refine ⟨mn_mem_puncture.2 ⟨x, hx, rfl⟩, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mn_mem_puncture.1 hc'
    rw [dot_del', tp_dot_decomp hy he hc, hxj, mul_one, zmod2_add_self]
  · intro hmem
    obtain ⟨h, hh, hhx⟩ := mem_map_del.1 hmem
    have hd : del j (x - h) = 0 := by rw [del_sub, hhx, sub_self]
    rcases eq_of_del_eq_zero hd with h2 | h2
    · rw [sub_eq_zero] at h2
      have h3 := hull_coord_zero hB hh
      rw [← h2, hxj] at h3
      exact one_ne_zero h3
    · exact h1 (h2 ▸ C.sub_mem hx hh.1)

/-- If `e_j = x + y` with `x_j = 0` and `j` is not a loop, `del j x` is a new word of the hull of `C / j`. -/
theorem tp_lt_shorten_of_zero {C : Code (n + 1)} {j : Fin (n + 1)} (hB : j ∉ hullSupp C)
    (h0 : ∃ c ∈ C, c j ≠ 0) {x y : Word (n + 1)} (hx : x ∈ C)
    (hy : y ∈ dual C) (he : (Pi.single j 1 : Word (n + 1)) = x + y) (hxj : x j = 0) :
    (hull C).map (delLin j) < hull (shorten C j) := by
  refine SetLike.lt_iff_le_and_exists.2 ⟨tp_le_shorten hB, del j x, ?_, ?_⟩
  · refine ⟨mn_mem_shorten.2 ⟨x, hx, hxj, rfl⟩, fun c' hc' => ?_⟩
    obtain ⟨c, hc, hcj, rfl⟩ := mn_mem_shorten.1 hc'
    rw [dot_del', tp_dot_decomp hy he hc, hcj, zero_mul, add_zero]
  · intro hmem
    obtain ⟨h, hh, hhx⟩ := mem_map_del.1 hmem
    have hd : del j (x - h) = 0 := by rw [del_sub, hhx, sub_self]
    have hxh : x - h = 0 :=
      mn_del_inj_of_zero (by rw [Pi.sub_apply, hxj, hull_coord_zero hB hh, sub_zero]) hd
    rw [sub_eq_zero] at hxh
    obtain ⟨c, hc, hcj⟩ := h0
    apply hcj
    rw [← tp_dot_decomp hy he hc, hxh]
    exact hh.2 c hc

/-- Remark 2.5: a coordinate `j ∉ B(C)` that is neither identically zero nor a coloop lies in `U(C)` iff puncturing
at `j` increases the dimension of the hull, and in the third class iff shortening does. -/
theorem rem_2_5_2 (C : Code (n + 1)) (j : Fin (n + 1)) (hB : j ∉ hullSupp C) (h0 : ∃ c ∈ C, c j ≠ 0)
    (h1 : (Pi.single j 1 : Word (n + 1)) ∉ C) :
    (j ∈ tripU C ↔ dim (hull C) < dim (hull (puncture C j))) ∧
      (j ∉ tripU C ↔ dim (hull C) < dim (hull (shorten C j))) := by
  obtain ⟨x, hx, y, hy, he⟩ := tp_exists_decomp hB
  have hdim := tp_dim_map_hull hB
  rw [tp_mem_tripU_iff hB hx hy he]
  rcases zmod2_cases (x j) with hxj | hxj
  · have hlt := Submodule.finrank_lt_finrank_of_lt (tp_lt_shorten_of_zero hB h0 hx hy he hxj)
    have hle := Submodule.finrank_mono (tp_puncture_le_of_zero hx hy he hxj)
    change dim _ < dim _ at hlt
    change dim _ ≤ dim _ at hle
    rw [hdim] at hlt hle
    rw [hxj]
    exact ⟨⟨fun h => absurd h zero_ne_one, fun h => absurd h (not_lt.2 hle)⟩,
      ⟨fun _ => hlt, fun _ => zero_ne_one⟩⟩
  · have hlt := Submodule.finrank_lt_finrank_of_lt (tp_lt_puncture_of_one hB h1 hx hy he hxj)
    have hle := Submodule.finrank_mono (tp_shorten_le_of_one hx hy he hxj)
    change dim _ < dim _ at hlt
    change dim _ ≤ dim _ at hle
    rw [hdim] at hlt hle
    rw [hxj]
    exact ⟨⟨fun _ => hlt, fun _ => rfl⟩, ⟨fun h => absurd rfl h, fun h => absurd h (not_lt.2 hle)⟩⟩

/-! ## Loops and coloops -/

theorem tp_del_single (j : Fin (n + 1)) : del j (Pi.single j 1 : Word (n + 1)) = 0 := by
  ext i
  simp [del, Fin.succAbove_ne]

theorem tp_not_mem_hullSupp_of_coloop {C : Code n} {j : Fin n} (he : (Pi.single j 1 : Word n) ∈ C) :
    j ∉ hullSupp C := by
  rw [mem_hullSupp]
  rintro ⟨h, hh, hhj⟩
  apply hhj
  rw [← dot_single_left j h]
  exact hh.2 _ he

theorem tp_puncture_eq_shorten_of_coloop {C : Code (n + 1)} {j : Fin (n + 1)}
    (he : (Pi.single j 1 : Word (n + 1)) ∈ C) : puncture C j = shorten C j := by
  ext d
  rw [mn_mem_puncture, mn_mem_shorten]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases zmod2_cases (c j) with h | h
    · exact ⟨c, hc, h, rfl⟩
    · refine ⟨c + Pi.single j 1, C.add_mem hc he, ?_, ?_⟩
      · rw [Pi.add_apply, h, Pi.single_eq_same, zmod2_add_self]
      · rw [del_add, tp_del_single, add_zero]
  · rintro ⟨c, hc, -, rfl⟩
    exact ⟨c, hc, rfl⟩

theorem tp_hull_shorten_of_coloop {C : Code (n + 1)} {j : Fin (n + 1)}
    (he : (Pi.single j 1 : Word (n + 1)) ∈ C) : hull (shorten C j) = (hull C).map (delLin j) :=
  le_antisymm (tp_shorten_le_of_one he (dual C).zero_mem (add_zero _).symm (Pi.single_eq_same j 1))
    (tp_le_shorten (tp_not_mem_hullSupp_of_coloop he))

/-- Remark 2.5: removing a loop or a coloop does not change the dimension of the hull; a coloop lies in `U(C)` and
a loop in the third class; the two classes outside `B(C)` are exchanged by duality. -/
theorem rem_2_5_3 (C : Code (n + 1)) :
    (∀ j, (Pi.single j 1 : Word (n + 1)) ∈ C → j ∈ tripU C ∧
        dim (hull (puncture C j)) = dim (hull C) ∧ dim (hull (shorten C j)) = dim (hull C)) ∧
      (∀ j, (∀ c ∈ C, c j = 0) → j ∉ hullSupp C ∧ j ∉ tripU C ∧
        dim (hull (puncture C j)) = dim (hull C) ∧ dim (hull (shorten C j)) = dim (hull C)) ∧
      hullSupp (dual C) = hullSupp C ∧ tripU (dual C) = (univ \ hullSupp C) \ tripU C := by
  refine ⟨fun j he => ?_, fun j hj => ?_, tp_hullSupp_dual C, tp_tripU_dual C⟩
  · have hB := tp_not_mem_hullSupp_of_coloop he
    have hs : dim (hull (shorten C j)) = dim (hull C) := by
      rw [tp_hull_shorten_of_coloop he, tp_dim_map_hull hB]
    refine ⟨tp_mem_tripU.2 ⟨hB, _, he, 0, (dual C).zero_mem, (add_zero _).symm, Pi.single_eq_same j 1⟩,
      ?_, hs⟩
    rw [tp_puncture_eq_shorten_of_coloop he, hs]
  · have hD : C ≤ zeroAt j := fun c hc => mem_zeroAt.2 (hj c hc)
    have hB : j ∉ hullSupp C := by
      rw [mem_hullSupp]
      rintro ⟨h, hh, hhj⟩
      exact hhj (hj h hh.1)
    have hp : dim (hull (puncture C j)) = dim (hull C) := dim_hull_map_del hD
    refine ⟨hB, fun hU => ?_, hp, ?_⟩
    · obtain ⟨-, x, hx, -, -, -, hxj⟩ := tp_mem_tripU.1 hU
      rw [hj x hx] at hxj
      exact zero_ne_one hxj
    · rw [← (lem_2_1_i C j hj).2, hp]

end InfoSetsMod8.Formal
