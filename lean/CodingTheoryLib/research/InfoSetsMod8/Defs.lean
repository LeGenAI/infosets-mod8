import Mathlib

/-!
# The number of information sets of a binary code modulo 8: definitions

Definitions only, shared by the Comparator challenge and the proofs for the manuscript
`papers/infosets_mod8/paper.tex`. **Frozen.** The dependency DAG is in
`papers/infosets_mod8/verification/dag.json`. This development imports Mathlib only.

Codes are subspaces of `Word n = Fin n → ZMod 2`. The value `W_C(1, i) = ∑_{c ∈ C} i^{wt c}` of the weight
enumerator is a complex number. As in Section 1 of the paper, `β` is a Brown invariant of `C` if
`W_C(1,i) = 2^{(k+h)/2} e^{πiβ/4}` (`IsBrown`), `γ = (k - h - β)/2` (`gammaOf`), `ε = 1` if the hull is
doubly-even (`eps`), and the binomial coefficient `C(x, m)` is `x(x-1)⋯(x-m+1)/m!` for an integer `x` and
`m ≥ 0`, and `0` for `m < 0` (`binom`).
-/

namespace InfoSetsMod8

open Finset

/-- Binary words of length `n`. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- Binary linear codes of length `n`. -/
abbrev Code (n : ℕ) := Submodule (ZMod 2) (Word n)

variable {n : ℕ}

/-- The dot product `x · y = ∑ x_j y_j` in `F_2`. -/
def dot (x y : Word n) : ZMod 2 := ∑ i, x i * y i

/-- The support of a word. -/
def supp (x : Word n) : Finset (Fin n) := univ.filter fun i => x i ≠ 0

/-- The Hamming weight. -/
def wt (x : Word n) : ℕ := (supp x).card

/-- The dual code `C^⊥`. -/
def dual (C : Code n) : Code n where
  carrier := {y | ∀ x ∈ C, dot x y = 0}
  add_mem' := by
    intro y z hy hz x hx
    simp only [dot, Pi.add_apply, mul_add, sum_add_distrib] at *
    rw [hy x hx, hz x hx, add_zero]
  zero_mem' := by
    intro x _
    simp [dot]
  smul_mem' := by
    intro a y hy x hx
    simp only [dot, Pi.smul_apply, smul_eq_mul] at *
    calc ∑ i, x i * (a * y i) = a * ∑ i, x i * y i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hy x hx, mul_zero]

/-- The hull `C ∩ C^⊥`. -/
def hull (C : Code n) : Code n := C ⊓ dual C

/-- The dimension `k` of a code. -/
noncomputable def dim (C : Code n) : ℕ := Module.finrank (ZMod 2) C

/-- `C` is LCD (linear complementary dual): its hull is zero. -/
def IsLCD (C : Code n) : Prop := hull C = ⊥

/-- `S` is an information set of `C`: `|S| = dim C` and no nonzero codeword vanishes on `S`. -/
def IsInfoSet (C : Code n) (S : Finset (Fin n)) : Prop :=
  S.card = dim C ∧ ∀ c ∈ C, (∀ i ∈ S, c i = 0) → c = 0

/-- The number `N(C)` of information sets. -/
noncomputable def N (C : Code n) : ℕ := by
  classical exact (univ.filter (IsInfoSet C)).card

/-- `r` is a characteristic vector of `C`: `r ∈ C` and `r · c = c · c` for all `c ∈ C`. -/
def IsCharVec (C : Code n) (r : Word n) : Prop := r ∈ C ∧ ∀ c ∈ C, dot r c = dot c c

/-- `B(C)`: the union of the supports of the words of the hull. -/
noncomputable def hullSupp (C : Code n) : Finset (Fin n) := by
  classical exact univ.filter fun i => ∃ x ∈ hull C, x i ≠ 0

/-- `s = |B(C)|`. -/
noncomputable def sInv (C : Code n) : ℕ := (hullSupp C).card

/-- `t = |supp(r) \ B(C)|` for a characteristic vector `r`. -/
noncomputable def tInv (C : Code n) (r : Word n) : ℕ := (supp r \ hullSupp C).card

/-- A code is doubly-even if all its weights are divisible by `4`. -/
def DoublyEven (D : Code n) : Prop := ∀ x ∈ D, 4 ∣ wt x

/-- `ε = 1` if the hull is doubly-even and `ε = 0` otherwise. -/
noncomputable def eps (C : Code n) : ℤ := by
  classical exact if DoublyEven (hull C) then 1 else 0

/-- `W_C(1, i) = ∑_{c ∈ C} i^{wt c}`. -/
noncomputable def W (C : Code n) : ℂ := by
  classical exact ∑ c ∈ univ.filter (· ∈ C), Complex.I ^ wt c

/-- `β` is a Brown invariant of `C`: `W_C(1,i) = 2^{(k+h)/2} e^{πiβ/4}` with `k = dim C`, `h = dim (hull C)`
(written `√2^{k+h}`). -/
def IsBrown (C : Code n) (β : ℤ) : Prop :=
  W C = (Real.sqrt 2 : ℂ) ^ (dim C + dim (hull C)) * Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4)

/-- `γ = (k - h - β)/2`. -/
noncomputable def gammaOf (C : Code n) (β : ℤ) : ℤ := ((dim C : ℤ) - dim (hull C) - β) / 2

/-- The binomial coefficient `C(x, m) = x(x-1)⋯(x-m+1)/m!` for integers `x` and `m ≥ 0`; `C(x, m) = 0` for
`m < 0`. -/
noncomputable def binom (x m : ℤ) : ℤ :=
  if m < 0 then 0 else (descPochhammer ℤ m.toNat).eval x / (m.toNat.factorial : ℤ)

/-- The right-hand side of equation (1) of Theorem 1.1, for a characteristic vector `r` and a Brown invariant `β`:
`2^h (1 + k - t) - 2^{h-1} s + 4 ε C(γ + 1, 2 - h)`, where `2^{h-1} s` is read as `0` when `h = 0`. -/
noncomputable def mainRHS (C : Code n) (r : Word n) (β : ℤ) : ℤ :=
  2 ^ dim (hull C) * (1 + (dim C : ℤ) - tInv C r)
    - (if dim (hull C) = 0 then 0 else 2 ^ (dim (hull C) - 1) * (sInv C : ℤ))
    + 4 * eps C * binom (gammaOf C β + 1) (2 - (dim (hull C) : ℤ))

/-! ## Puncturing and shortening -/

/-- The words with `c_j = 0`. -/
def zeroAt (j : Fin n) : Code n := LinearMap.ker (LinearMap.proj j : Word n →ₗ[ZMod 2] ZMod 2)

/-- Deleting coordinate `j`. -/
def del (j : Fin (n + 1)) (x : Word (n + 1)) : Word n := fun i => x (j.succAbove i)

/-- The linear map deleting coordinate `j`. -/
def delLin (j : Fin (n + 1)) : Word (n + 1) →ₗ[ZMod 2] Word n where
  toFun := del j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The punctured code `C \ j`. -/
def puncture (C : Code (n + 1)) (j : Fin (n + 1)) : Code n := C.map (delLin j)

/-- The shortened code `C / j`: the words with `c_j = 0`, with coordinate `j` deleted. -/
def shorten (C : Code (n + 1)) (j : Fin (n + 1)) : Code n :=
  (C ⊓ zeroAt j).map (delLin j)

/-! ## The Tutte polynomial of the binary matroid of `C` -/

/-- The rank of a set `A` of coordinates in the matroid of `C`: the dimension of `C` minus the dimension of the
subcode vanishing on `A`. -/
noncomputable def rk (C : Code n) (A : Finset (Fin n)) : ℕ :=
  dim C - Module.finrank (ZMod 2) (C ⊓ ⨅ i ∈ A,
    LinearMap.ker (LinearMap.proj i : Word n →ₗ[ZMod 2] ZMod 2) : Code n)

/-- The Tutte polynomial `T_M(x, y) = ∑_A (x-1)^{r(E)-r(A)} (y-1)^{|A|-r(A)}` evaluated in a commutative ring. -/
noncomputable def tutte {R : Type*} [CommRing R] (C : Code n) (x y : R) : R :=
  ∑ A : Finset (Fin n), (x - 1) ^ (rk C univ - rk C A) * (y - 1) ^ (A.card - rk C A)

/-- The part `U(C)` of the principal tripartition (Remark 2.5): the coordinates `j ∉ B(C)` such that `{j}` is the
symmetric difference of a cocycle containing `j` and a cycle, i.e. `e_j = x + y` with `x ∈ C`, `x_j = 1`,
`y ∈ C^⊥`. -/
noncomputable def tripU (C : Code n) : Finset (Fin n) := by
  classical exact (univ \ hullSupp C).filter fun j =>
    ∃ x ∈ C, ∃ y ∈ dual C, Pi.single j 1 = x + y ∧ x j = 1

/-! ## Integer matrices -/

/-- The number `K(G)` of `k`-sets `S` of columns with `det G_S ≡ 2 (mod 4)` (Remark 3.2). -/
noncomputable def numDetTwo {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) : ℕ := by
  classical exact (univ.filter fun S : Finset (Fin n) => ∃ h : S.card = k,
    (G.submatrix id (fun i => (S.orderEmbOfFin h) i)).det % 4 = 2).card

/-- The binary code generated by the rows of an integer matrix read modulo `2`. -/
def rowCode {k : ℕ} (G : Matrix (Fin k) (Fin n) ℤ) : Code n :=
  Submodule.span (ZMod 2) (Set.range fun l => fun j => ((G l j : ℤ) : ZMod 2))

/-! ## Further invariants -/

/-- The support of a code: the coordinates on which some codeword is nonzero. -/
noncomputable def codeSupp (D : Code n) : Finset (Fin n) := by
  classical exact univ.filter fun i => ∃ x ∈ D, x i ≠ 0

/-- The Arf invariant of the quadratic form `Q(c) = wt(c)/2 mod 2` on a code all of whose words have even
weight: the value taken by `Q` on more than half of the codewords (Lemma 2.3(b)). -/
noncomputable def arf (C : Code n) : ℕ := by
  classical exact
    if (univ.filter (· ∈ C)).card < 2 * (univ.filter fun c : Word n => c ∈ C ∧ wt c % 4 = 2).card
    then 1 else 0

/-! ## Graphs (Corollary 6.5)

A graph with vertex set `Fin v` and edge set `Fin m` is given by the ends of its edges; loops and multiple edges are
allowed. -/

/-- The cut space: the span of the rows of the vertex-edge incidence matrix over `F_2` (a loop is incident to its
vertex twice). -/
def cutSpace {v m : ℕ} (ends : Fin m → Fin v × Fin v) : Code m :=
  Submodule.span (ZMod 2) (Set.range fun a : Fin v => fun e : Fin m =>
    ((if (ends e).1 = a then 1 else 0) + (if (ends e).2 = a then 1 else 0) : ZMod 2))

/-- Two vertices are joined by an edge of `T`. -/
def adjIn {v m : ℕ} (ends : Fin m → Fin v × Fin v) (T : Finset (Fin m)) (a b : Fin v) : Prop :=
  ∃ e ∈ T, ends e = (a, b) ∨ ends e = (b, a)

/-- The edge set `T` connects all vertices. -/
def Connects {v m : ℕ} (ends : Fin m → Fin v × Fin v) (T : Finset (Fin m)) : Prop :=
  ∀ a b : Fin v, Relation.ReflTransGen (adjIn ends T) a b

/-- The number `τ(Γ)` of spanning trees: edge sets of size `|V| - 1` connecting all vertices. -/
noncomputable def numSpanningTrees {v m : ℕ} (ends : Fin m → Fin v × Fin v) : ℕ := by
  classical exact (univ.filter fun T : Finset (Fin m) => T.card = v - 1 ∧ Connects ends T).card

end InfoSetsMod8
