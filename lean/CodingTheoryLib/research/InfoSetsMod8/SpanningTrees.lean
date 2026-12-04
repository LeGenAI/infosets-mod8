import CodingTheoryLib.research.InfoSetsMod8.MacWilliams

/-!
# Spanning trees and information sets of the cut space

For a connected graph, the edge sets of size `|V| - 1` that connect all vertices are exactly the information sets of
the cut space (`numSpanningTrees_eq_N`, used for Corollary 6.5): the bases of the cycle matroid of a connected graph
are its spanning trees. The cut space is the image of the map `λ ↦ δλ`, `(δλ)(ab) = λ(a) + λ(b)`, on vertex
labellings `λ`, and it has dimension `|V| - 1` (`cutSpace_dim_of_pos`). For an edge set `T`:

* if `T` connects all vertices and `δλ` vanishes on `T`, then `λ` is constant along every path of `T`, so `λ` is
  constant and `δλ = 0` (`st_const_of_connects`);
* if `T` does not connect `a` to `b`, the indicator `λ` of the vertices reachable from `a` through `T` has `δλ = 0`
  on `T`, and `δλ ≠ 0` because `λ(a) ≠ λ(b)` while the kernel of `δ` consists of the constant labellings (the
  graph is connected).

So no nonzero cut vanishes on `T` if and only if `T` connects all vertices (`st_kernel_iff_connects`).
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

/-- A labelling whose cut vanishes on an edge set connecting all vertices is constant. -/
theorem st_const_of_connects {v m : ℕ} {ends : Fin m → Fin v × Fin v} {T : Finset (Fin m)}
    (hT : Connects ends T) {l : Fin v → ZMod 2} (hl : ∀ e ∈ T, mw_cutMap ends l e = 0) (a b : Fin v) :
    l a = l b := by
  have hadj : ∀ x y, adjIn ends T x y → l x = l y := by
    rintro x y ⟨e, he, h | h⟩
    · have h' := hl e he
      rw [mw_cutMap_apply, h] at h'
      exact mw_zmod2_eq_of_add_eq_zero h'
    · have h' := hl e he
      rw [mw_cutMap_apply, h] at h'
      exact (mw_zmod2_eq_of_add_eq_zero h').symm
  obtain h := hT a b
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hadj _ _ hbc)

/-- In a connected graph, no nonzero cut vanishes on the edge set `T` if and only if `T` connects all vertices. -/
theorem st_kernel_iff_connects {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 0 < v)
    (hconn : Connects ends univ) (T : Finset (Fin m)) :
    (∀ c ∈ cutSpace ends, (∀ i ∈ T, c i = 0) → c = 0) ↔ Connects ends T := by
  rw [mw_cutSpace_eq_range]
  constructor
  · intro hK
    by_contra hT
    unfold Connects at hT
    push_neg at hT
    obtain ⟨a, b, hab⟩ := hT
    obtain ⟨l, hl⟩ : ∃ l : Fin v → ZMod 2,
        ∀ x, l x = if Relation.ReflTransGen (adjIn ends T) a x then 1 else 0 := ⟨_, fun _ => rfl⟩
    have hvan : ∀ e ∈ T, mw_cutMap ends l e = 0 := by
      intro e he
      have hxy : adjIn ends T (ends e).1 (ends e).2 := ⟨e, he, Or.inl rfl⟩
      have hyx : adjIn ends T (ends e).2 (ends e).1 := ⟨e, he, Or.inr rfl⟩
      rw [mw_cutMap_apply, hl, hl]
      by_cases h1 : Relation.ReflTransGen (adjIn ends T) a (ends e).1
      · rw [if_pos h1, if_pos (h1.tail hxy)]
        exact zmod2_add_self 1
      · have h2 : ¬ Relation.ReflTransGen (adjIn ends T) a (ends e).2 := fun h => h1 (h.tail hyx)
        rw [if_neg h1, if_neg h2, add_zero]
    have hker : l ∈ LinearMap.ker (mw_cutMap ends) :=
      LinearMap.mem_ker.2 (hK _ (LinearMap.mem_range_self _ l) hvan)
    rw [mw_ker_cutMap ends hv hconn, Submodule.mem_span_singleton] at hker
    obtain ⟨t, ht⟩ := hker
    have ha := congr_fun ht a
    have hb := congr_fun ht b
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at ha hb
    rw [hl, if_pos Relation.ReflTransGen.refl] at ha
    rw [hl, if_neg hab, ha] at hb
    exact absurd hb (by decide)
  · rintro hT c ⟨l, rfl⟩ hc
    have hconst := st_const_of_connects hT hc
    ext e
    rw [mw_cutMap_apply, Pi.zero_apply, hconst (ends e).1 (ends e).2]
    exact zmod2_add_self _

/-- The bases of the cycle matroid of a connected graph are its spanning trees: for a connected graph, the number of
spanning trees equals the number of information sets of the cut space. -/
theorem numSpanningTrees_eq_N {v m : ℕ} (ends : Fin m → Fin v × Fin v) (hv : 1 ≤ v)
    (hconn : Connects ends univ) : numSpanningTrees ends = N (cutSpace ends) := by
  have hk := cutSpace_dim_of_pos ends hv hconn
  unfold numSpanningTrees N
  congr 1
  ext T
  simp only [mem_filter, mem_univ, true_and, IsInfoSet, st_kernel_iff_connects ends hv hconn T]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

end InfoSetsMod8.Formal
