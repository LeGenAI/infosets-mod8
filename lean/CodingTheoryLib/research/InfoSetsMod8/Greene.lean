import CodingTheoryLib.research.InfoSetsMod8.Minors

/-!
# Greene's theorem at `(1, i)`

`W_C(1,i) = i^{n-k} (1-i)^k T_M(i,-i)` (equation (4) of the paper; Greene [Gre76] at `(x, y) = (1, i)`), by a direct
computation with the definitions of `Defs.lean`:

* `i^{wt c} = ∏_j (i + (1-i)[c_j = 0])`; expanding the product over the sets `A` of coordinates gives
  `i^{wt c} = ∑_A (1-i)^{|A|} i^{n-|A|} [c vanishes on A]` (`gr_I_pow_wt`);
* summing over `c ∈ C`: the codewords vanishing on `A` form the subcode `mn_van C A`, of dimension
  `v_A = k - r(A)`, so `W_C(1,i) = ∑_A (1-i)^{|A|} i^{n-|A|} 2^{v_A}` (`gr_W_expand`);
* with `2 = i(1-i)^2`, `i - 1 = i^2(1-i)` and `-i - 1 = i^3(1-i)`, the term of `A` equals the term
  `i^{n-k}(1-i)^k (i-1)^{k-r(A)} (-i-1)^{|A|-r(A)}` of the rank expansion of `T_M(i,-i)`: the powers of `1 - i`
  agree, and the powers of `i` differ by `i^{4(|A|-r(A))} = 1` (`gr_term`).
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-- The term of a set `A` with `|A| = a` and `v = dim` of the subcode vanishing on `A`, for a code of dimension `k`;
`v ≤ k ≤ a + v`, `a ≤ n` and `k ≤ n`. -/
theorem gr_term (n k a v : ℕ) (hv : v ≤ k) (hka : k ≤ a + v) (ha : a ≤ n) (hk : k ≤ n) :
    (1 - Complex.I) ^ a * Complex.I ^ (n - a) * 2 ^ v
      = Complex.I ^ (n - k) * (1 - Complex.I) ^ k
        * ((Complex.I - 1) ^ (k - (k - v)) * (-Complex.I - 1) ^ (a - (k - v))) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + v := ⟨k - v, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = r + b := ⟨a - r, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, n = r + b + p := ⟨n - (r + b), by omega⟩
  obtain ⟨q, hq, hbq⟩ : ∃ q, r + b + p - (r + v) = q ∧ b + p = v + q := ⟨_, rfl, by omega⟩
  rw [hq, show r + v - (r + v - v) = v by omega, show r + b - (r + v - v) = b by omega,
    show r + b + p - (r + b) = p by omega]
  have h2 : (2 : ℂ) ^ v = Complex.I ^ v * (1 - Complex.I) ^ (2 * v) := by
    rw [show (2 : ℂ) = Complex.I * (1 - Complex.I) ^ 2 by
      linear_combination (2 - Complex.I) * Complex.I_sq, mul_pow, ← pow_mul]
  have h3 : (Complex.I - 1) ^ v = Complex.I ^ (2 * v) * (1 - Complex.I) ^ v := by
    rw [show Complex.I - 1 = Complex.I ^ 2 * (1 - Complex.I) by
      linear_combination (Complex.I - 1) * Complex.I_sq, mul_pow, ← pow_mul]
  have h4 : (-Complex.I - 1) ^ b = Complex.I ^ (3 * b) * (1 - Complex.I) ^ b := by
    rw [show -Complex.I - 1 = Complex.I ^ 3 * (1 - Complex.I) by
      linear_combination (Complex.I ^ 2 - Complex.I - 1) * Complex.I_sq, mul_pow, ← pow_mul]
  have e : Complex.I ^ q * Complex.I ^ (2 * v) * Complex.I ^ (3 * b) = Complex.I ^ p * Complex.I ^ v := by
    calc Complex.I ^ q * Complex.I ^ (2 * v) * Complex.I ^ (3 * b) = Complex.I ^ (p + v + 4 * b) := by
          rw [← pow_add, ← pow_add, show q + 2 * v + 3 * b = p + v + 4 * b by omega]
      _ = Complex.I ^ p * Complex.I ^ v * (Complex.I ^ 4) ^ b := by ring
      _ = Complex.I ^ p * Complex.I ^ v := by rw [Complex.I_pow_four, one_pow, mul_one]
  rw [h2, h3, h4]
  generalize 1 - Complex.I = u
  linear_combination (-(u ^ (r + b + 2 * v))) * e

/-- `i^{wt c} = ∑_A (1-i)^{|A|} i^{n-|A|} [c vanishes on A]`. -/
theorem gr_I_pow_wt (c : Word n) :
    Complex.I ^ wt c = ∑ A : Finset (Fin n),
      (1 - Complex.I) ^ A.card * Complex.I ^ (n - A.card) * (if ∀ i ∈ A, c i = 0 then 1 else 0) := by
  have hfac : ∀ j, Complex.I ^ (c j).val = (1 - Complex.I) * (if c j = 0 then 1 else 0) + Complex.I := by
    intro j
    rcases zmod2_cases (c j) with h | h
    · rw [h, if_pos rfl]
      show Complex.I ^ 0 = _
      ring
    · rw [h, if_neg (by decide)]
      show Complex.I ^ 1 = _
      ring
  rw [wt_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [hfac]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine sum_congr rfl fun A _ => ?_
  rw [Finset.prod_mul_distrib, prod_const, Finset.prod_boole, prod_const, ← compl_eq_univ_sdiff, card_compl,
    Fintype.card_fin]
  rw [mul_right_comm]
  split_ifs <;> simp_all

/-- `W_C(1,i) = ∑_A (1-i)^{|A|} i^{n-|A|} 2^{v_A}`, `v_A` the dimension of the subcode vanishing on `A`. -/
theorem gr_W_expand (C : Code n) :
    W C = ∑ A : Finset (Fin n),
      (1 - Complex.I) ^ A.card * Complex.I ^ (n - A.card) * 2 ^ dim (mn_van C A) := by
  rw [W_eq]
  simp_rw [gr_I_pow_wt]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← Finset.mul_sum, Finset.sum_boole]
  have hc : ((univ.filter (· ∈ C)).filter (fun c : Word n => ∀ i ∈ A, c i = 0)).card
      = 2 ^ dim (mn_van C A) := by
    rw [← card_code]
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and, mn_mem_van]
  congr 1
  exact_mod_cast hc

/-- Greene's theorem [Gre76] at `(x, y) = (1, i)`, equation (4) of the paper:
`W_C(1, i) = i^{n-k} (1 - i)^k T_M(i, -i)`. -/
theorem greene (C : Code n) :
    W C = Complex.I ^ (n - dim C) * (1 - Complex.I) ^ dim C * tutte C Complex.I (-Complex.I) := by
  rw [gr_W_expand, tutte, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [mn_rk_univ, mn_rk_eq]
  have ha : A.card ≤ n := by simpa using card_le_univ A
  exact gr_term n (dim C) A.card (dim (mn_van C A)) (mn_finrank_van_le C A) (mn_dim_le_card_add_van C A) ha
    (dim_le_n C)

end InfoSetsMod8.Formal
