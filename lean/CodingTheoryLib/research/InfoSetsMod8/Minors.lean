import CodingTheoryLib.research.InfoSetsMod8.CharVec

/-!
# Puncturing, shortening, the Tutte polynomial at `(1,1)`, and `N(C^⊥) = N(C)`

Lemma 2.1 (`lem:dc`) of `papers/infosets_mod8/paper.tex`, the identity `N(C) = T_M(1,1)` of Section 2.4, and the
first claim of Remark 7.3.

Proof outline.
* `mn_van C A` is the subcode of `C` vanishing on `A`; `S` is an information set iff `|S| = dim C` and
  `mn_van C S = 0` (`mn_isInfoSet_iff`). Rank–nullity for the restriction map gives
  `dim C ≤ |A| + dim (mn_van C A)` (`mn_dim_le_card_add_van`).
* `del j c = 0` forces `c ∈ {0, e_j}` (`mn_del_eq_zero`), so deleting `j` is injective on `C` when `e_j ∉ C` and on
  `C ∩ {c_j = 0}` always; hence `dim (C \ j) = dim C` (`mn_dim_puncture`) and, if some `c_j ≠ 0`,
  `dim (C / j) + 1 = dim C` (`mn_dim_shorten_add_one`).
* The information sets of `C` avoiding `j` are the lifts of those of `C \ j` (`mn_isInfoSet_puncture`), and the
  ones containing `j` are `{j} ∪` lifts of those of `C / j` (`mn_isInfoSet_shorten`).
* `S ↦ Sᶜ` maps information sets of `C` to information sets of `C^⊥` (`mn_isInfoSet_dual_compl`).
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## Rank–nullity for a restricted map -/

theorem mn_finrank_map_add_inf_ker {m : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (p : Code m) (f : Word m →ₗ[ZMod 2] V) :
    finrank (ZMod 2) (p.map f) + finrank (ZMod 2) (p ⊓ LinearMap.ker f : Code m) = finrank (ZMod 2) p := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h2 : finrank (ZMod 2) ((LinearMap.ker f).comap p.subtype) =
      finrank (ZMod 2) (p ⊓ LinearMap.ker f : Code m) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  omega

theorem mn_finrank_map_of_inj {m : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (p : Code m) (f : Word m →ₗ[ZMod 2] V) (hf : ∀ x ∈ p, f x = 0 → x = 0) :
    finrank (ZMod 2) (p.map f) = finrank (ZMod 2) p := by
  have h := mn_finrank_map_add_inf_ker p f
  have hb : (p ⊓ LinearMap.ker f : Code m) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, LinearMap.mem_ker] at hx
    exact hf x hx.1 hx.2
  rw [hb, finrank_bot, add_zero] at h
  exact h

/-! ## The subcode vanishing on a set of coordinates -/

/-- The subcode of `C` vanishing on `A` (the subcode appearing in `rk`). -/
def mn_van (C : Code n) (A : Finset (Fin n)) : Code n :=
  C ⊓ ⨅ i ∈ A, LinearMap.ker (LinearMap.proj i : Word n →ₗ[ZMod 2] ZMod 2)

theorem mn_mem_van {C : Code n} {A : Finset (Fin n)} {c : Word n} :
    c ∈ mn_van C A ↔ c ∈ C ∧ ∀ i ∈ A, c i = 0 := by
  simp [mn_van, Submodule.mem_iInf]

theorem mn_van_le (C : Code n) (A : Finset (Fin n)) : mn_van C A ≤ C := inf_le_left

theorem mn_finrank_van_le (C : Code n) (A : Finset (Fin n)) :
    finrank (ZMod 2) (mn_van C A) ≤ dim C :=
  Submodule.finrank_mono (mn_van_le C A)

theorem mn_rk_eq (C : Code n) (A : Finset (Fin n)) :
    rk C A = dim C - finrank (ZMod 2) (mn_van C A) := rfl

theorem mn_isInfoSet_iff (C : Code n) (S : Finset (Fin n)) :
    IsInfoSet C S ↔ S.card = dim C ∧ mn_van C S = ⊥ := by
  unfold IsInfoSet
  rw [Submodule.eq_bot_iff]
  simp only [mn_mem_van, and_imp]

theorem mn_isInfoSet_iff_finrank (C : Code n) (S : Finset (Fin n)) :
    IsInfoSet C S ↔ S.card = dim C ∧ finrank (ZMod 2) (mn_van C S) = 0 := by
  rw [mn_isInfoSet_iff, Submodule.finrank_eq_zero]

theorem mn_van_univ (C : Code n) : mn_van C univ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro c hc
  rw [mn_mem_van] at hc
  funext i
  show c i = 0
  exact hc.2 i (mem_univ i)

theorem mn_rk_univ (C : Code n) : rk C univ = dim C := by
  rw [mn_rk_eq, mn_van_univ, finrank_bot, Nat.sub_zero]

/-- The restriction of words to the coordinates in `A`. -/
def mn_res (A : Finset (Fin n)) : Word n →ₗ[ZMod 2] (A → ZMod 2) :=
  LinearMap.pi fun i : A => (LinearMap.proj (i : Fin n) : Word n →ₗ[ZMod 2] ZMod 2)

theorem mn_res_apply (A : Finset (Fin n)) (x : Word n) (i : A) : mn_res A x i = x i := rfl

theorem mn_inf_ker_res (C : Code n) (A : Finset (Fin n)) :
    (C ⊓ LinearMap.ker (mn_res A) : Code n) = mn_van C A := by
  ext c
  rw [mn_mem_van, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun i hi => ?_⟩
    have := congrFun h ⟨i, hi⟩
    simpa [mn_res_apply] using this
  · rintro ⟨hc, h⟩
    refine ⟨hc, funext fun i => ?_⟩
    rw [mn_res_apply, Pi.zero_apply]
    exact h i i.2

/-- `rk C A ≤ |A|`: the restriction to `A` has kernel `mn_van C A`. -/
theorem mn_dim_le_card_add_van (C : Code n) (A : Finset (Fin n)) :
    dim C ≤ A.card + finrank (ZMod 2) (mn_van C A) := by
  have h := mn_finrank_map_add_inf_ker C (mn_res A)
  rw [mn_inf_ker_res] at h
  have h2 : finrank (ZMod 2) (C.map (mn_res A)) ≤ A.card := by
    calc finrank (ZMod 2) (C.map (mn_res A)) ≤ finrank (ZMod 2) (A → ZMod 2) := Submodule.finrank_le _
      _ = A.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  unfold dim
  omega

/-! ## Section 2.4: `N(C) = T_M(1,1)` -/

theorem mn_tutte_term (k v a : ℕ) (hvk : v ≤ k) (hka : k ≤ a + v) :
    (0 : ℤ) ^ (k - (k - v)) * (0 : ℤ) ^ (a - (k - v)) = if a = k ∧ v = 0 then 1 else 0 := by
  by_cases hv0 : v = 0
  · by_cases hc : a = k
    · rw [if_pos ⟨hc, hv0⟩, show k - (k - v) = 0 by omega, show a - (k - v) = 0 by omega, pow_zero,
        mul_one]
    · rw [if_neg (fun h => hc h.1), zero_pow (show a - (k - v) ≠ 0 by omega), mul_zero]
  · rw [if_neg (fun h => hv0 h.2), zero_pow (show k - (k - v) ≠ 0 by omega), zero_mul]

/-- Section 2.4: `N(C) = T_M(1,1)`. -/
theorem tutte_one_one (C : Code n) : tutte C (1 : ℤ) 1 = N C := by
  unfold tutte N
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [sub_self, mn_rk_univ, mn_rk_eq,
    mn_tutte_term _ _ _ (mn_finrank_van_le C A) (mn_dim_le_card_add_van C A)]
  by_cases hI : IsInfoSet C A
  · rw [if_pos hI, if_pos ((mn_isInfoSet_iff_finrank C A).1 hI), Nat.cast_one]
  · rw [if_neg hI, if_neg (fun h => hI ((mn_isInfoSet_iff_finrank C A).2 h)), Nat.cast_zero]

/-! ## Deleting a coordinate -/

theorem mn_delLin_apply (j : Fin (n + 1)) (x : Word (n + 1)) : delLin j x = del j x := rfl

theorem mn_del_apply (j : Fin (n + 1)) (x : Word (n + 1)) (i : Fin n) : del j x i = x (j.succAbove i) := rfl

theorem mn_del_zero (j : Fin (n + 1)) : del j (0 : Word (n + 1)) = 0 := rfl

theorem mn_mem_zeroAt {j : Fin n} {x : Word n} : x ∈ zeroAt j ↔ x j = 0 := by
  simp only [zeroAt, LinearMap.mem_ker, LinearMap.proj_apply]

theorem mn_eq_single_of_del_eq_zero {j : Fin (n + 1)} {c : Word (n + 1)} (h : del j c = 0) :
    c = Pi.single j (c j) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp
  · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
    rw [Pi.single_apply, if_neg hi]
    have := congrFun h i'
    rw [mn_del_apply, Pi.zero_apply] at this
    exact this

/-- If deleting coordinate `j` kills `c`, then `c ∈ {0, e_j}`. -/
theorem mn_del_eq_zero {j : Fin (n + 1)} {c : Word (n + 1)} (h : del j c = 0) :
    c = 0 ∨ c = Pi.single j 1 := by
  have hc := mn_eq_single_of_del_eq_zero h
  rcases zmod2_cases (c j) with h0 | h1
  · left
    rw [hc, h0, Pi.single_zero]
  · right
    rw [hc, h1]

/-- Deleting `j` is injective on `C` when `e_j ∉ C`. -/
theorem mn_del_inj_of_single_not_mem {C : Code (n + 1)} {j : Fin (n + 1)}
    (h1 : (Pi.single j 1 : Word (n + 1)) ∉ C) {c : Word (n + 1)} (hc : c ∈ C) (hd : del j c = 0) :
    c = 0 := by
  rcases mn_del_eq_zero hd with h | h
  · exact h
  · rw [h] at hc
    exact absurd hc h1

/-- Deleting `j` is injective on the words with `c_j = 0`. -/
theorem mn_del_inj_of_zero {j : Fin (n + 1)} {c : Word (n + 1)} (hcj : c j = 0) (hd : del j c = 0) :
    c = 0 := by
  rcases mn_del_eq_zero hd with h | h
  · exact h
  · rw [h] at hcj
    simp at hcj

theorem mn_mem_puncture {C : Code (n + 1)} {j : Fin (n + 1)} {d : Word n} :
    d ∈ puncture C j ↔ ∃ c ∈ C, del j c = d := by
  unfold puncture
  rw [Submodule.mem_map]
  rfl

theorem mn_mem_shorten {C : Code (n + 1)} {j : Fin (n + 1)} {d : Word n} :
    d ∈ shorten C j ↔ ∃ c ∈ C, c j = 0 ∧ del j c = d := by
  unfold shorten
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Submodule.mem_inf, mn_mem_zeroAt] at hc
    exact ⟨c, hc.1, hc.2, rfl⟩
  · rintro ⟨c, hc, hcj, rfl⟩
    exact ⟨c, Submodule.mem_inf.2 ⟨hc, mn_mem_zeroAt.2 hcj⟩, rfl⟩

/-- `dim (C \ j) = dim C` when `e_j ∉ C`. -/
theorem mn_dim_puncture {C : Code (n + 1)} {j : Fin (n + 1)} (h1 : (Pi.single j 1 : Word (n + 1)) ∉ C) :
    dim (puncture C j) = dim C :=
  mn_finrank_map_of_inj C (delLin j) fun _ hx hd => mn_del_inj_of_single_not_mem h1 hx hd

/-- `dim (C / j) = dim (C ∩ {c_j = 0})`. -/
theorem mn_dim_shorten_eq (C : Code (n + 1)) (j : Fin (n + 1)) :
    dim (shorten C j) = finrank (ZMod 2) (C ⊓ zeroAt j : Code (n + 1)) :=
  mn_finrank_map_of_inj _ (delLin j) fun _ hx hd =>
    mn_del_inj_of_zero (mn_mem_zeroAt.1 (Submodule.mem_inf.1 hx).2) hd

/-- `C ∩ {c_j = 0}` has codimension `1` in `C` when coordinate `j` is not identically zero on `C`. -/
theorem mn_finrank_inf_zeroAt_add_one {C : Code n} {j : Fin n} (h0 : ∃ c ∈ C, c j ≠ 0) :
    finrank (ZMod 2) (C ⊓ zeroAt j : Code n) + 1 = dim C := by
  have h := mn_finrank_map_add_inf_ker C (LinearMap.proj j : Word n →ₗ[ZMod 2] ZMod 2)
  have h1 : finrank (ZMod 2) (C.map (LinearMap.proj j : Word n →ₗ[ZMod 2] ZMod 2)) = 1 := by
    apply le_antisymm
    · calc finrank (ZMod 2) (C.map (LinearMap.proj j : Word n →ₗ[ZMod 2] ZMod 2))
            ≤ finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self (ZMod 2)
    · rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      intro hb
      obtain ⟨c, hc, hcj⟩ := h0
      have hm := Submodule.mem_map_of_mem (f := (LinearMap.proj j : Word n →ₗ[ZMod 2] ZMod 2)) hc
      rw [hb, Submodule.mem_bot, LinearMap.proj_apply] at hm
      exact hcj hm
  have e : (C ⊓ zeroAt j : Code n) = C ⊓ LinearMap.ker (LinearMap.proj j : Word n →ₗ[ZMod 2] ZMod 2) := rfl
  rw [e]
  unfold dim
  omega

/-- `dim (C / j) + 1 = dim C` when coordinate `j` is not identically zero on `C`. -/
theorem mn_dim_shorten_add_one {C : Code (n + 1)} {j : Fin (n + 1)} (h0 : ∃ c ∈ C, c j ≠ 0) :
    dim (shorten C j) + 1 = dim C := by
  rw [mn_dim_shorten_eq]
  exact mn_finrank_inf_zeroAt_add_one h0

/-! ## Lifting coordinate sets along `j.succAbove` -/

/-- The image of `T ⊆ [n]` under `j.succAbove`. -/
def mn_lift (j : Fin (n + 1)) (T : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  T.map ⟨j.succAbove, Fin.succAbove_right_injective⟩

/-- The preimage of `S ⊆ [n+1]` under `j.succAbove`. -/
def mn_down (j : Fin (n + 1)) (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun i => j.succAbove i ∈ S

theorem mn_mem_lift {j : Fin (n + 1)} {T : Finset (Fin n)} {x : Fin (n + 1)} :
    x ∈ mn_lift j T ↔ ∃ i ∈ T, j.succAbove i = x := by
  simp [mn_lift]

theorem mn_succAbove_mem_lift {j : Fin (n + 1)} {T : Finset (Fin n)} {i : Fin n} :
    j.succAbove i ∈ mn_lift j T ↔ i ∈ T :=
  Finset.mem_map' _

theorem mn_not_mem_lift {j : Fin (n + 1)} {T : Finset (Fin n)} : j ∉ mn_lift j T := by
  rw [mn_mem_lift]
  rintro ⟨i, _, hi⟩
  exact Fin.succAbove_ne j i hi

theorem mn_card_lift (j : Fin (n + 1)) (T : Finset (Fin n)) : (mn_lift j T).card = T.card :=
  card_map _

theorem mn_mem_down {j : Fin (n + 1)} {S : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ mn_down j S ↔ j.succAbove i ∈ S := by
  simp [mn_down]

theorem mn_down_lift (j : Fin (n + 1)) (T : Finset (Fin n)) : mn_down j (mn_lift j T) = T := by
  ext i
  rw [mn_mem_down, mn_succAbove_mem_lift]

theorem mn_lift_down {j : Fin (n + 1)} {S : Finset (Fin (n + 1))} (hj : j ∉ S) :
    mn_lift j (mn_down j S) = S := by
  ext x
  by_cases hx : x = j
  · rw [hx]
    exact ⟨fun h => absurd h mn_not_mem_lift, fun h => absurd h hj⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    rw [mn_succAbove_mem_lift, mn_mem_down]

theorem mn_insert_lift_down {j : Fin (n + 1)} {S : Finset (Fin (n + 1))} (hj : j ∈ S) :
    insert j (mn_lift j (mn_down j S)) = S := by
  ext x
  rw [mem_insert]
  by_cases hx : x = j
  · rw [hx]
    exact ⟨fun _ => hj, fun _ => Or.inl rfl⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    rw [mn_succAbove_mem_lift, mn_mem_down]
    exact ⟨fun h => h.resolve_left hx, Or.inr⟩

theorem mn_down_insert_lift (j : Fin (n + 1)) (T : Finset (Fin n)) :
    mn_down j (insert j (mn_lift j T)) = T := by
  ext i
  rw [mn_mem_down, mem_insert, mn_succAbove_mem_lift]
  exact ⟨fun h => h.resolve_left (Fin.succAbove_ne j i), Or.inr⟩

/-! ## Information sets of minors -/

/-- If `e_j ∉ C`, then `T` is an information set of `C \ j` iff its lift is one of `C`. -/
theorem mn_isInfoSet_puncture {C : Code (n + 1)} {j : Fin (n + 1)}
    (h1 : (Pi.single j 1 : Word (n + 1)) ∉ C) (T : Finset (Fin n)) :
    IsInfoSet (puncture C j) T ↔ IsInfoSet C (mn_lift j T) := by
  unfold IsInfoSet
  rw [mn_card_lift, mn_dim_puncture h1]
  apply and_congr_right
  intro _
  constructor
  · intro h c hc hv
    apply mn_del_inj_of_single_not_mem h1 hc
    apply h _ (mn_mem_puncture.2 ⟨c, hc, rfl⟩)
    intro i hi
    rw [mn_del_apply]
    exact hv _ (mn_succAbove_mem_lift.2 hi)
  · intro h d hd hv
    obtain ⟨c, hc, rfl⟩ := mn_mem_puncture.1 hd
    have hc0 : c = 0 := h c hc fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mn_mem_lift.1 hx
      have := hv i hi
      rw [mn_del_apply] at this
      exact this
    rw [hc0, mn_del_zero]

/-- If coordinate `j` is not identically zero on `C`, then `T` is an information set of `C / j` iff
`{j} ∪ lift T` is one of `C`. -/
theorem mn_isInfoSet_shorten {C : Code (n + 1)} {j : Fin (n + 1)} (h0 : ∃ c ∈ C, c j ≠ 0)
    (T : Finset (Fin n)) :
    IsInfoSet (shorten C j) T ↔ IsInfoSet C (insert j (mn_lift j T)) := by
  unfold IsInfoSet
  rw [card_insert_of_notMem mn_not_mem_lift, mn_card_lift, ← mn_dim_shorten_add_one h0]
  refine and_congr ⟨fun h => by omega, fun h => by omega⟩ ?_
  constructor
  · intro h c hc hv
    have hcj : c j = 0 := hv j (mem_insert_self _ _)
    apply mn_del_inj_of_zero hcj
    apply h _ (mn_mem_shorten.2 ⟨c, hc, hcj, rfl⟩)
    intro i hi
    rw [mn_del_apply]
    exact hv _ (mem_insert_of_mem (mn_succAbove_mem_lift.2 hi))
  · intro h d hd hv
    obtain ⟨c, hc, hcj, rfl⟩ := mn_mem_shorten.1 hd
    have hc0 : c = 0 := h c hc fun x hx => by
      rcases mem_insert.1 hx with hxj | hx
      · rw [hxj]
        exact hcj
      · obtain ⟨i, hi, rfl⟩ := mn_mem_lift.1 hx
        have := hv i hi
        rw [mn_del_apply] at this
        exact this
    rw [hc0, mn_del_zero]

/-- If coordinate `j` vanishes on `C`, no information set contains `j`. -/
theorem mn_not_isInfoSet_of_mem {C : Code n} {j : Fin n} (hj : ∀ c ∈ C, c j = 0)
    {S : Finset (Fin n)} (hS : j ∈ S) : ¬ IsInfoSet C S := by
  intro hI
  rw [mn_isInfoSet_iff] at hI
  obtain ⟨hcard, hvan⟩ := hI
  have hv : mn_van C (S.erase j) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [mn_mem_van] at hc
    rw [Submodule.eq_bot_iff] at hvan
    apply hvan c
    rw [mn_mem_van]
    refine ⟨hc.1, fun i hi => ?_⟩
    by_cases hij : i = j
    · rw [hij]
      exact hj c hc.1
    · exact hc.2 i (mem_erase.2 ⟨hij, hi⟩)
  have h := mn_dim_le_card_add_van C (S.erase j)
  rw [hv, finrank_bot, card_erase_of_mem hS] at h
  have hpos : 0 < S.card := card_pos.2 ⟨j, hS⟩
  omega

/-- If `e_j ∈ C`, every information set contains `j`. -/
theorem mn_mem_of_isInfoSet {C : Code n} {j : Fin n} (hj : (Pi.single j 1 : Word n) ∈ C)
    {S : Finset (Fin n)} (hI : IsInfoSet C S) : j ∈ S := by
  by_contra hS
  have h := hI.2 _ hj fun i hi => by
    have hij : i ≠ j := fun h => hS (h ▸ hi)
    rw [Pi.single_apply, if_neg hij]
  have h1 := congrFun h j
  simp at h1

/-! ## Counting -/

theorem mn_N_split (C : Code (n + 1)) (j : Fin (n + 1)) :
    N C = (univ.filter fun S => IsInfoSet C S ∧ j ∉ S).card +
      (univ.filter fun S => IsInfoSet C S ∧ j ∈ S).card := by
  unfold N
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : IsInfoSet C S <;> by_cases h' : j ∈ S <;> simp [h, h']

theorem mn_card_not_mem {C : Code (n + 1)} {j : Fin (n + 1)} (h1 : (Pi.single j 1 : Word (n + 1)) ∉ C) :
    (univ.filter fun S => IsInfoSet C S ∧ j ∉ S).card = N (puncture C j) := by
  unfold N
  symm
  refine card_nbij' (mn_lift j) (mn_down j) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hT ⊢
    exact ⟨(mn_isInfoSet_puncture h1 T).1 hT, mn_not_mem_lift⟩
  · intro S hS
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hS ⊢
    rw [mn_isInfoSet_puncture h1, mn_lift_down hS.2]
    exact hS.1
  · intro T _
    exact mn_down_lift j T
  · intro S hS
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hS
    exact mn_lift_down hS.2

theorem mn_card_mem {C : Code (n + 1)} {j : Fin (n + 1)} (h0 : ∃ c ∈ C, c j ≠ 0) :
    (univ.filter fun S => IsInfoSet C S ∧ j ∈ S).card = N (shorten C j) := by
  unfold N
  symm
  refine card_nbij' (fun T => insert j (mn_lift j T)) (mn_down j) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hT ⊢
    exact ⟨(mn_isInfoSet_shorten h0 T).1 hT, mem_insert_self _ _⟩
  · intro S hS
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hS ⊢
    rw [mn_isInfoSet_shorten h0, mn_insert_lift_down hS.2]
    exact hS.1
  · intro T _
    exact mn_down_insert_lift j T
  · intro S hS
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hS
    exact mn_insert_lift_down hS.2

/-! ## Lemma 2.1 -/

/-- Lemma 2.1(i). -/
theorem lem_2_1_i (C : Code (n + 1)) (j : Fin (n + 1)) (hj : ∀ c ∈ C, c j = 0) :
    N C = N (puncture C j) ∧ puncture C j = shorten C j := by
  have h1 : (Pi.single j 1 : Word (n + 1)) ∉ C := fun h => by
    have := hj _ h
    simp at this
  refine ⟨?_, ?_⟩
  · rw [mn_N_split C j, mn_card_not_mem h1]
    have : (univ.filter fun S => IsInfoSet C S ∧ j ∈ S) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro S - ⟨hI, hS⟩
      exact mn_not_isInfoSet_of_mem hj hS hI
    rw [this, card_empty, add_zero]
  · have hle : C ≤ zeroAt j := fun c hc => mn_mem_zeroAt.2 (hj c hc)
    unfold puncture shorten
    rw [inf_eq_left.2 hle]

/-- Lemma 2.1(ii). -/
theorem lem_2_1_ii (C : Code (n + 1)) (j : Fin (n + 1)) (hj : (Pi.single j 1 : Word (n + 1)) ∈ C) :
    N C = N (shorten C j) := by
  have h0 : ∃ c ∈ C, c j ≠ 0 := ⟨_, hj, by simp⟩
  rw [mn_N_split C j, mn_card_mem h0]
  have : (univ.filter fun S => IsInfoSet C S ∧ j ∉ S) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro S - ⟨hI, hS⟩
    exact hS (mn_mem_of_isInfoSet hj hI)
  rw [this, card_empty, zero_add]

/-- Lemma 2.1(iii). -/
theorem lem_2_1_iii (C : Code (n + 1)) (j : Fin (n + 1)) (h0 : ∃ c ∈ C, c j ≠ 0)
    (h1 : (Pi.single j 1 : Word (n + 1)) ∉ C) :
    dim (puncture C j) = dim C ∧ dim (shorten C j) + 1 = dim C ∧
      N C = N (puncture C j) + N (shorten C j) := by
  refine ⟨mn_dim_puncture h1, mn_dim_shorten_add_one h0, ?_⟩
  rw [mn_N_split C j, mn_card_not_mem h1, mn_card_mem h0]

/-! ## Remark 7.3: `N(C^⊥) = N(C)` -/

/-- The complement of an information set of `C` is an information set of `C^⊥`. -/
theorem mn_isInfoSet_dual_compl {C : Code n} {S : Finset (Fin n)} (hI : IsInfoSet C S) :
    IsInfoSet (dual C) Sᶜ := by
  obtain ⟨hcard, hv⟩ := hI
  have hvan : mn_van C S = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [mn_mem_van] at hc
    exact hv c hc.1 hc.2
  have hk : finrank (ZMod 2) C = S.card := hcard.symm
  have hmap : C.map (mn_res S) = ⊤ := by
    have h := mn_finrank_map_add_inf_ker C (mn_res S)
    rw [mn_inf_ker_res, hvan, finrank_bot, add_zero] at h
    apply Submodule.eq_top_of_finrank_eq
    rw [h, hk, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  refine ⟨?_, ?_⟩
  · rw [card_compl, Fintype.card_fin, hcard]
    have := dim_add_dim_dual C
    omega
  · intro y hy hvy
    funext i
    show y i = 0
    by_cases hi : i ∈ S
    · have hmem : (Pi.single (⟨i, hi⟩ : S) (1 : ZMod 2) : S → ZMod 2) ∈ C.map (mn_res S) := by
        rw [hmap]
        exact Submodule.mem_top
      obtain ⟨c, hc, hce⟩ := Submodule.mem_map.1 hmem
      have hdot : dot c y = y i := by
        unfold dot
        rw [sum_eq_single i]
        · have hci : c i = 1 := by
            have := congrFun hce ⟨i, hi⟩
            simpa [mn_res_apply] using this
          rw [hci, one_mul]
        · intro k _ hki
          by_cases hk : k ∈ S
          · have hck : c k = 0 := by
              have := congrFun hce ⟨k, hk⟩
              simpa [mn_res_apply, Pi.single_apply, hki] using this
            rw [hck, zero_mul]
          · rw [hvy k (mem_compl.2 hk), mul_zero]
        · intro h
          exact absurd (mem_univ i) h
      rw [← hdot]
      exact mem_dual.1 hy c hc
    · exact hvy i (mem_compl.2 hi)

/-- Remark 7.3, first claim: `N(C^⊥) = N(C)`. -/
theorem N_dual (C : Code n) : N (dual C) = N C := by
  unfold N
  refine card_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hS ⊢
    have := mn_isInfoSet_dual_compl hS
    rwa [dual_dual] at this
  · intro S hS
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hS ⊢
    exact mn_isInfoSet_dual_compl hS
  · intro S _
    exact compl_compl S
  · intro S _
    exact compl_compl S

end InfoSetsMod8.Formal
