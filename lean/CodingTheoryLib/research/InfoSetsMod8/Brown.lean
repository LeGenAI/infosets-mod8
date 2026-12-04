import CodingTheoryLib.research.InfoSetsMod8.CharVec

/-!
# The Brown invariant (Section 2.3 of the paper)

`ω = e^{πi/4}`, the value of `W` on a self-orthogonal code, the structure of LCD codes (`lcd_brown`: `W_C(1,i) =
2^{k/2} ω^β` with `β ≡ k (mod 2)` and `wt(u_C) ≡ β (mod 4)`), Lemma 2.3(b), the last sentence of Lemma 2.3, Lemma
2.4 and its consequences.
-/

namespace InfoSetsMod8.Formal

open InfoSetsMod8 Finset Module

open scoped Classical

variable {n : ℕ}

/-! ## The eighth root of unity `ω = e^{πi/4}` -/

/-- `ω = e^{πi/4}`. -/
noncomputable def omega : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / 4)

theorem omega_ne_zero : omega ≠ 0 := Complex.exp_ne_zero _

theorem exp_brown (β : ℤ) : Complex.exp ((Real.pi : ℂ) * Complex.I * (β : ℂ) / 4) = omega ^ β := by
  rw [omega, ← Complex.exp_int_mul]; congr 1; ring

theorem sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

theorem sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]; exact Real.sqrt_ne_zero'.2 (by norm_num)

theorem sqrt2_mul_omega : (Real.sqrt 2 : ℂ) * omega = 1 + Complex.I := by
  have h : omega = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [omega]; congr 1; push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by rw [← sq, sqrt2_sq]
  linear_combination (1 / 2 + Complex.I / 2) * this

theorem omega_sq : omega ^ 2 = Complex.I := by
  have h2 : ((Real.sqrt 2 : ℂ) * omega) ^ 2 = (1 + Complex.I) ^ 2 := by rw [sqrt2_mul_omega]
  rw [mul_pow, sqrt2_sq] at h2
  have : (1 + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
  rw [this] at h2
  exact mul_left_cancel₀ two_ne_zero h2

theorem omega_pow_four : omega ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, omega_sq, Complex.I_sq]

theorem omega_pow_eight : omega ^ 8 = 1 := by
  rw [show 8 = 4 * 2 from rfl, pow_mul, omega_pow_four]; norm_num

theorem sqrt2_mul_omega_inv : (Real.sqrt 2 : ℂ) * omega⁻¹ = 1 - Complex.I := by
  have h := sqrt2_mul_omega
  have h1 : (1 + Complex.I) * (1 - Complex.I) = 2 := by ring_nf; rw [Complex.I_sq]; ring
  have hne : (1 + Complex.I) ≠ 0 := by rw [← h]; exact mul_ne_zero sqrt2_ne_zero omega_ne_zero
  apply mul_left_cancel₀ hne
  rw [h1, ← h, show (Real.sqrt 2 : ℂ) * omega * ((Real.sqrt 2 : ℂ) * omega⁻¹)
      = (Real.sqrt 2 : ℂ) ^ 2 * (omega * omega⁻¹) by ring, sqrt2_sq, mul_inv_cancel₀ omega_ne_zero, mul_one]

theorem omega_zpow_eight_mul (q : ℤ) : omega ^ (8 * q) = 1 := by
  rw [zpow_mul, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, omega_pow_eight, one_zpow]

theorem omega_zpow_four_mul (q : ℤ) : omega ^ (4 * q) = (-1) ^ q := by
  rw [zpow_mul, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, omega_pow_four]

theorem omega_zpow_eq_one {d : ℤ} (h : omega ^ d = 1) : d ≡ 0 [ZMOD 8] := by
  rw [← exp_brown, Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have h1 : (d : ℂ) = ((8 * m : ℤ) : ℂ) := by
    apply mul_left_cancel₀ hpi; push_cast; linear_combination 4 * hm
  have h2 : d = 8 * m := by exact_mod_cast h1
  rw [h2]; exact Int.modEq_zero_iff_dvd.2 (dvd_mul_right 8 m)

theorem omega_zpow_inj {β β' : ℤ} (h : omega ^ β = omega ^ β') : β ≡ β' [ZMOD 8] := by
  have h1 : omega ^ (β - β') = 1 := by
    rw [zpow_sub₀ omega_ne_zero, h, div_self (zpow_ne_zero _ omega_ne_zero)]
  have := omega_zpow_eq_one h1
  unfold Int.ModEq at *; omega

theorem omega_zpow_of_modEq {β β' : ℤ} (h : β ≡ β' [ZMOD 8]) : omega ^ β = omega ^ β' := by
  obtain ⟨q, hq⟩ := (Int.ModEq.dvd h.symm)
  have : β = β' + 8 * q := by omega
  rw [this, zpow_add₀ omega_ne_zero, omega_zpow_eight_mul, mul_one]

theorem I_pow_mod_four (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- `1 + i^m` for odd `m`: `√2 ω` if `m ≡ 1` and `√2 ω^{-1}` if `m ≡ 3 (mod 4)`. -/
theorem one_add_I_pow_odd {m : ℕ} (hm : m % 2 = 1) :
    1 + Complex.I ^ m = (Real.sqrt 2 : ℂ) * omega ^ (if m % 4 = 1 then (1 : ℤ) else -1) := by
  rw [I_pow_mod_four]
  split_ifs with h
  · rw [h, pow_one, zpow_one, sqrt2_mul_omega]
  · have h3 : m % 4 = 3 := by omega
    rw [h3, zpow_neg_one, sqrt2_mul_omega_inv, pow_succ, Complex.I_sq]; ring

theorem one_add_I_pow_odd_mod {m : ℕ} (hm : m % 2 = 1) :
    (m : ℤ) ≡ (if m % 4 = 1 then (1 : ℤ) else -1) [ZMOD 4] := by
  unfold Int.ModEq; split_ifs with h <;> omega

theorem I_pow_even {m : ℕ} (hm : m % 2 = 0) :
    (m % 4 = 0 ∧ Complex.I ^ m = 1) ∨ (m % 4 = 2 ∧ Complex.I ^ m = -1) := by
  rw [I_pow_mod_four]
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 2) with h | h
  · left; rw [h]; simp
  · right; rw [h, Complex.I_sq]; simp

theorem sqrt2_pow_two_mul (m : ℕ) : (Real.sqrt 2 : ℂ) ^ (2 * m) = 2 ^ m := by
  rw [pow_mul, sqrt2_sq]

/-! ## Sums over codes -/

theorem sum_code_add {β : Type*} [AddCommMonoid β] {D : Code n} {x0 : Word n} (hx0 : x0 ∈ D)
    (f : Word n → β) :
    ∑ x ∈ univ.filter (· ∈ D), f (x + x0) = ∑ x ∈ univ.filter (· ∈ D), f x := by
  refine sum_nbij' (fun x => x + x0) (fun x => x + x0) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact D.add_mem hx hx0
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact D.add_mem hx hx0
  · intro x _; simp only; rw [add_assoc, word_add_self, add_zero]
  · intro x _; simp only; rw [add_assoc, word_add_self, add_zero]
  · intro x _; rfl

theorem sum_span_single {β : Type*} [AddCommMonoid β] {w : Word n} (hw : w ≠ 0) (g : Word n → β) :
    ∑ x ∈ univ.filter (· ∈ Submodule.span (ZMod 2) {w}), g x = g 0 + g w := by
  have : univ.filter (· ∈ Submodule.span (ZMod 2) {w}) = {0, w} := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; exact mem_span_single
  rw [this, sum_pair (Ne.symm hw)]

theorem wt_mod_two (x : Word n) : wt x % 2 = (dot x x).val := by
  rw [← ZMod.val_natCast, cast_wt]

theorem wt_odd_of_dot {x : Word n} (h : dot x x = 1) : wt x % 2 = 1 := by
  rw [wt_mod_two, h]; rfl

theorem wt_even_of_dot {x : Word n} (h : dot x x = 0) : wt x % 2 = 0 := by
  rw [wt_mod_two, h]; rfl

theorem card_inter_even_of_dot {x y : Word n} (h : dot x y = 0) : (supp x ∩ supp y).card % 2 = 0 := by
  rw [← ZMod.val_natCast, cast_card_inter, h]; rfl

theorem card_inter_odd_of_dot {x y : Word n} (h : dot x y = 1) : (supp x ∩ supp y).card % 2 = 1 := by
  rw [← ZMod.val_natCast, cast_card_inter, h]; rfl

/-- `x · y = 0` implies `wt(x + y) ≡ wt(x) + wt(y) (mod 4)`. -/
theorem wt_add_modEq_four {x y : Word n} (h : dot x y = 0) :
    (wt (x + y) : ℤ) ≡ wt x + wt y [ZMOD 4] := by
  have h1 := wt_add x y
  have h2 := card_inter_even_of_dot h
  unfold Int.ModEq; omega

/-- `x · y = 1` implies `wt(x + y) ≡ wt(x) + wt(y) + 2 (mod 4)`. -/
theorem wt_add_modEq_four_of_one {x y : Word n} (h : dot x y = 1) :
    (wt (x + y) : ℤ) ≡ wt x + wt y + 2 [ZMOD 4] := by
  have h1 := wt_add x y
  have h2 := card_inter_odd_of_dot h
  unfold Int.ModEq; omega

/-! ## Self-orthogonal codes -/

theorem hull_selfOrth (C : Code n) : ∀ x ∈ hull C, ∀ y ∈ hull C, dot x y = 0 :=
  fun _ hx _ hy => dot_hull_left hx hy.1

/-- `W_D(1,i) = 2^{dim D}` if the self-orthogonal code `D` is doubly-even, and `0` otherwise. -/
theorem W_selfOrth {D : Code n} (hD : ∀ x ∈ D, ∀ y ∈ D, dot x y = 0) :
    (DoublyEven D → W D = 2 ^ dim D) ∧ (¬ DoublyEven D → W D = 0) := by
  constructor
  · intro hde
    rw [W_eq, show (2 : ℂ) ^ dim D = ((univ.filter (· ∈ D)).card : ℂ) by rw [card_code]; push_cast; ring,
      card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨q, hq⟩ := hde x (mem_filter_code.1 hx)
    rw [hq, pow_mul, Complex.I_pow_four, one_pow, Nat.cast_one]
  · intro hde
    simp only [DoublyEven, not_forall] at hde
    obtain ⟨x0, hx0, hndvd⟩ := hde
    have h2 : wt x0 % 4 = 2 := by
      have := wt_even_of_dot (hD x0 hx0 x0 hx0)
      omega
    have hI : Complex.I ^ wt x0 = -1 := by rw [I_pow_mod_four, h2, Complex.I_sq]
    have key : W D = - W D := by
      conv_lhs => rw [W_eq, ← sum_code_add hx0]
      rw [W_eq, ← sum_neg_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [I_pow_wt_add_of_dot _ _ (hD x (mem_filter_code.1 hx) x0 hx0), hI, mul_neg_one]
    have : (2 : ℂ) * W D = 0 := by linear_combination key
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-! ## Brown invariants -/

theorem isBrown_iff {C : Code n} {β : ℤ} :
    IsBrown C β ↔ W C = (Real.sqrt 2 : ℂ) ^ (dim C + dim (hull C)) * omega ^ β := by
  rw [IsBrown, exp_brown]

theorem dim_hull_of_isLCD {C : Code n} (hC : IsLCD C) : dim (hull C) = 0 := by
  rw [show hull C = ⊥ from hC, dim_bot]

theorem isBrown_lcd_iff {C : Code n} (hC : IsLCD C) {β : ℤ} :
    IsBrown C β ↔ W C = (Real.sqrt 2 : ℂ) ^ dim C * omega ^ β := by
  rw [isBrown_iff, dim_hull_of_isLCD hC, add_zero]

theorem modEq_of_W {C : Code n} {m : ℕ} {β β' : ℤ} (h1 : W C = (Real.sqrt 2 : ℂ) ^ m * omega ^ β)
    (h2 : W C = (Real.sqrt 2 : ℂ) ^ m * omega ^ β') : β ≡ β' [ZMOD 8] :=
  omega_zpow_inj (mul_left_cancel₀ (pow_ne_zero _ sqrt2_ne_zero) (h1.symm.trans h2))

theorem W_ne_zero_of_isBrown {C : Code n} {β : ℤ} (h : IsBrown C β) : W C ≠ 0 := by
  rw [isBrown_iff.1 h]
  exact mul_ne_zero (pow_ne_zero _ sqrt2_ne_zero) (zpow_ne_zero _ omega_ne_zero)

/-! ## Orthogonal sums and LCD codes -/

theorem isCharVec_orth_sup {A B : Code n} (horth : ∀ a ∈ A, ∀ b ∈ B, dot a b = 0)
    {a b : Word n} (ha : IsCharVec A a) (hb : IsCharVec B b) : IsCharVec (A ⊔ B) (a + b) := by
  refine ⟨Submodule.add_mem_sup ha.1 hb.1, fun c hc => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hc
  have e1 := ha.2 x hx
  have e2 := hb.2 y hy
  have e3 := horth a ha.1 y hy
  have e4 := horth x hx b hb.1
  rw [dot_comm] at e4
  rw [dot_add_left, dot_add_right, dot_add_right, e1, e2, e3, e4, dot_self_add]; ring

theorem split_of_isLCD {C X : Code n} (hXC : X ≤ C) (hX : IsLCD X) :
    X ⊓ (C ⊓ dual X) = ⊥ ∧ X ⊔ (C ⊓ dual X) = C := by
  have hc := isCompl_dual_of_isLCD hX
  constructor
  · rw [eq_bot_iff]
    intro x hx
    have : x ∈ X ⊓ dual X := ⟨hx.1, hx.2.2⟩
    rw [hc.inf_eq_bot] at this
    exact this
  · have h := sup_inf_assoc_of_le (dual X) hXC
    rw [hc.sup_eq_top, top_inf_eq] at h
    rw [inf_comm C (dual X), ← h]

theorem isLCD_inf_dual {C X : Code n} (hC : IsLCD C) (hXC : X ≤ C) (hX : IsLCD X) :
    IsLCD (C ⊓ dual X) := by
  rw [IsLCD, eq_bot_iff]
  intro y hy
  obtain ⟨hy1, hy2⟩ := hy
  apply eq_of_isLCD hC hy1.1
  intro c hc
  rw [← (split_of_isLCD hXC hX).2] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
  rw [dot_add_right, dot_comm y a, hy1.2 a ha, dot_comm y b, hy2 b hb, add_zero]

theorem dim_inf_dual {C X : Code n} (hXC : X ≤ C) (hX : IsLCD X) : dim X + dim (C ⊓ dual X) = dim C := by
  have h := dim_sup_add_dim_inf X (C ⊓ dual X)
  rw [(split_of_isLCD hXC hX).1, (split_of_isLCD hXC hX).2, dim_bot] at h
  omega

theorem W_inf_dual {C X : Code n} (hXC : X ≤ C) (hX : IsLCD X) : W C = W X * W (C ⊓ dual X) :=
  W_of_orth_sup X (C ⊓ dual X) C (split_of_isLCD hXC hX).1 (split_of_isLCD hXC hX).2
    (fun a ha _ hb => hb.2 a ha)

theorem isLCD_span_single {x : Word n} (hx : dot x x = 1) : IsLCD (Submodule.span (ZMod 2) {x}) := by
  rw [IsLCD, eq_bot_iff]
  intro y hy
  obtain ⟨hy1, hy2⟩ := hy
  rcases mem_span_single.1 hy1 with h | h
  · rw [h]; exact Submodule.zero_mem _
  · have := hy2 x (Submodule.mem_span_singleton_self x)
    rw [h, hx] at this
    exact absurd this one_ne_zero

theorem ne_zero_of_dot_one {x y : Word n} (h : dot x y = 1) : x ≠ 0 := by
  rintro rfl; rw [dot_zero_left] at h; exact zero_ne_one h

theorem ne_zero_of_dot_one' {x y : Word n} (h : dot x y = 1) : y ≠ 0 := by
  rintro rfl; rw [dot_zero_right] at h; exact zero_ne_one h

/-- The plane spanned by `e, f` with `e · e = f · f = 0`, `e · f = 1`. -/
theorem hyperbolic_plane {e f : Word n} (hee : dot e e = 0) (hff : dot f f = 0) (hef : dot e f = 1) :
    Submodule.span (ZMod 2) {e} ⊓ Submodule.span (ZMod 2) {f} = ⊥ ∧
      IsLCD (Submodule.span (ZMod 2) {e} ⊔ Submodule.span (ZMod 2) {f}) ∧
      dim (Submodule.span (ZMod 2) {e} ⊔ Submodule.span (ZMod 2) {f}) = 2 ∧
      ∃ δ : ℤ, δ ≡ 0 [ZMOD 4] ∧
        W (Submodule.span (ZMod 2) {e} ⊔ Submodule.span (ZMod 2) {f}) = (Real.sqrt 2 : ℂ) ^ 2 * omega ^ δ := by
  have he0 : e ≠ 0 := ne_zero_of_dot_one hef
  have hf0 : f ≠ 0 := ne_zero_of_dot_one' hef
  have hfe : dot f e = 1 := by rw [dot_comm]; exact hef
  have hinf : Submodule.span (ZMod 2) {e} ⊓ Submodule.span (ZMod 2) {f} = ⊥ := by
    rw [eq_bot_iff]
    intro y ⟨h1, h2⟩
    rcases mem_span_single.1 h1 with h | h
    · rw [h]; exact Submodule.zero_mem _
    · rcases mem_span_single.1 h2 with h' | h'
      · rw [h']; exact Submodule.zero_mem _
      · rw [h] at h'; rw [h', hff] at hef; exact absurd hef zero_ne_one
  refine ⟨hinf, ?_, ?_, ?_⟩
  · rw [IsLCD, eq_bot_iff]
    intro y ⟨h1, h2⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h1
    have hde := h2 e (Submodule.mem_sup_left (Submodule.mem_span_singleton_self e))
    have hdf := h2 f (Submodule.mem_sup_right (Submodule.mem_span_singleton_self f))
    rcases mem_span_single.1 ha with rfl | rfl <;> rcases mem_span_single.1 hb with rfl | rfl
    · rw [add_zero]; exact Submodule.zero_mem _
    · rw [zero_add, hef] at hde; exact absurd hde one_ne_zero
    · rw [add_zero, hfe] at hdf; exact absurd hdf one_ne_zero
    · rw [dot_add_right, hee, hef, zero_add] at hde; exact absurd hde one_ne_zero
  · have h := dim_sup_add_dim_inf (Submodule.span (ZMod 2) {e}) (Submodule.span (ZMod 2) {f})
    rw [hinf, dim_bot, dim_span_single he0, dim_span_single hf0] at h
    omega
  · have hW : W (Submodule.span (ZMod 2) {e} ⊔ Submodule.span (ZMod 2) {f})
        = 1 + Complex.I ^ wt f + Complex.I ^ wt e + Complex.I ^ wt (e + f) := by
      rw [W_eq, sum_code_of_sup _ _ _ hinf rfl, sum_span_single he0, sum_span_single hf0,
        sum_span_single hf0]
      simp only [add_zero, zero_add, wt_zero, pow_zero]
      ring
    rw [I_pow_wt_add, hef, if_neg one_ne_zero] at hW
    rcases I_pow_even (wt_even_of_dot hee) with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
      rcases I_pow_even (wt_even_of_dot hff) with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [ha, hb] at hW
    · exact ⟨0, rfl, by rw [hW, sqrt2_sq, zpow_zero]; ring⟩
    · exact ⟨0, rfl, by rw [hW, sqrt2_sq, zpow_zero]; ring⟩
    · exact ⟨0, rfl, by rw [hW, sqrt2_sq, zpow_zero]; ring⟩
    · refine ⟨4 * 1, Int.modEq_zero_iff_dvd.2 (dvd_mul_right 4 1), ?_⟩
      rw [hW, sqrt2_sq, omega_zpow_four_mul]; norm_num

/-- The structure of LCD codes: `W_C(1,i) = 2^{k/2} ω^β` with `β ≡ k (mod 2)` and `wt(u_C) ≡ β (mod 4)`. -/
theorem lcd_struct : ∀ (d : ℕ) (C : Code n), dim C = d → IsLCD C →
    ∃ β : ℤ, W C = (Real.sqrt 2 : ℂ) ^ dim C * omega ^ β ∧ β ≡ dim C [ZMOD 2] ∧
      ∀ u, IsCharVec C u → (wt u : ℤ) ≡ β [ZMOD 4] := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro C hd hC
  by_cases hbot : C = ⊥
  · subst hbot
    refine ⟨0, by rw [W_bot, dim_bot]; simp, by rw [dim_bot]; rfl, fun u hu => ?_⟩
    have : u = 0 := (Submodule.mem_bot _).1 hu.1
    subst this
    simp [wt_zero]
  by_cases hodd : ∃ x ∈ C, dot x x = 1
  · obtain ⟨x, hxC, hxx⟩ := hodd
    set X := Submodule.span (ZMod 2) {x} with hXdef
    have hXC : X ≤ C := (Submodule.span_le).2 (Set.singleton_subset_iff.2 hxC)
    have hXL : IsLCD X := isLCD_span_single hxx
    have hdimX : dim X = 1 := dim_span_single (ne_zero_of_dot_one hxx)
    have hdim := dim_inf_dual hXC hXL
    have hL' := isLCD_inf_dual hC hXC hXL
    obtain ⟨β', hW', hβ', hu'⟩ := ih (dim (C ⊓ dual X)) (by omega) (C ⊓ dual X) rfl hL'
    have hwt := wt_odd_of_dot hxx
    set e : ℤ := if wt x % 4 = 1 then 1 else -1 with he
    refine ⟨e + β', ?_, ?_, ?_⟩
    · rw [W_inf_dual hXC hXL, hW', W_span_single (ne_zero_of_dot_one hxx), one_add_I_pow_odd hwt,
        zpow_add₀ omega_ne_zero, ← hdim, hdimX, pow_add, pow_one, ← he]
      ring
    · have : e ≡ 1 [ZMOD 2] := by rw [he]; split_ifs <;> decide
      unfold Int.ModEq at *; omega
    · intro u hu
      obtain ⟨u', hu'c⟩ := exists_charVec_of_isLCD hL'
      have hxX : IsCharVec X x := by
        refine ⟨Submodule.mem_span_singleton_self x, fun c hc => ?_⟩
        rcases mem_span_single.1 hc with rfl | rfl
        · rw [dot_zero_right, dot_zero_left]
        · rfl
      have hsum := isCharVec_orth_sup (A := X) (B := C ⊓ dual X) (fun a ha b hb => hb.2 a ha) hxX hu'c
      rw [(split_of_isLCD hXC hXL).2] at hsum
      have hueq : u = x + u' := charVec_unique_of_isLCD hC hsum hu
      have hdot : dot x u' = 0 := hu'c.1.2 x (Submodule.mem_span_singleton_self x)
      have h1 := wt_add_modEq_four hdot
      have h2 := hu' u' hu'c
      have h3 := one_add_I_pow_odd_mod hwt
      rw [hueq]
      unfold Int.ModEq at *
      rw [← he] at h3
      omega
  · push_neg at hodd
    have heven : ∀ x ∈ C, dot x x = 0 := fun x hx => by
      rcases zmod2_cases (dot x x) with h | h
      · exact h
      · exact absurd h (hodd x hx)
    obtain ⟨e, heC, he0⟩ := (Submodule.ne_bot_iff C).1 hbot
    obtain ⟨f, hfC, hef⟩ : ∃ f ∈ C, dot e f = 1 := by
      by_contra hno
      push_neg at hno
      exact he0 (eq_of_isLCD hC heC fun c hc => by
        rcases zmod2_cases (dot e c) with h | h
        · exact h
        · exact absurd h (hno c hc))
    obtain ⟨_, hXL, hdimX, δ, hδ, hWX⟩ := hyperbolic_plane (heven e heC) (heven f hfC) hef
    set X := Submodule.span (ZMod 2) {e} ⊔ Submodule.span (ZMod 2) {f} with hXdef
    have hXC : X ≤ C := sup_le ((Submodule.span_le).2 (Set.singleton_subset_iff.2 heC))
      ((Submodule.span_le).2 (Set.singleton_subset_iff.2 hfC))
    have hdim := dim_inf_dual hXC hXL
    have hL' := isLCD_inf_dual hC hXC hXL
    obtain ⟨β', hW', hβ', hu'⟩ := ih (dim (C ⊓ dual X)) (by omega) (C ⊓ dual X) rfl hL'
    have h0' : IsCharVec (C ⊓ dual X) 0 :=
      ⟨Submodule.zero_mem _, fun c hc => by rw [dot_zero_left, heven c hc.1]⟩
    have h0 : IsCharVec C 0 := ⟨Submodule.zero_mem _, fun c hc => by rw [dot_zero_left, heven c hc]⟩
    have hβ'4 := hu' 0 h0'
    rw [wt_zero] at hβ'4
    refine ⟨δ + β', ?_, ?_, ?_⟩
    · rw [W_inf_dual hXC hXL, hW', hWX, zpow_add₀ omega_ne_zero, ← hdim, hdimX, pow_add]
      ring
    · unfold Int.ModEq at *; omega
    · intro u hu
      rw [charVec_unique_of_isLCD hC h0 hu, wt_zero]
      unfold Int.ModEq at *; omega

theorem lcd_brown {C : Code n} (hC : IsLCD C) :
    ∃ β : ℤ, W C = (Real.sqrt 2 : ℂ) ^ dim C * omega ^ β ∧ β ≡ dim C [ZMOD 2] ∧
      ∀ u, IsCharVec C u → (wt u : ℤ) ≡ β [ZMOD 4] :=
  lcd_struct (dim C) C rfl hC

/-- Lemma 2.3, last sentence. -/
theorem lem_2_3_c (C : Code n) (hC : IsLCD C) (u : Word n) (hu : IsCharVec C u) (β : ℤ) (hβ : IsBrown C β) :
    β ≡ dim C [ZMOD 2] ∧ (wt u : ℤ) ≡ dim C [ZMOD 2] ∧ (wt u : ℤ) ≡ β [ZMOD 4] := by
  obtain ⟨β0, hW0, hβ0, hu0⟩ := lcd_brown hC
  have h8 : β ≡ β0 [ZMOD 8] := modEq_of_W ((isBrown_lcd_iff hC).1 hβ) hW0
  have h4 := hu0 u hu
  unfold Int.ModEq at *
  omega

/-- `W_C(1,i) = ∑_{c ∈ C} i^{wt c}` for a code with all weights even. -/
theorem W_even_eq {C : Code n} (heven : ∀ c ∈ C, wt c % 2 = 0) :
    W C = ((univ.filter (· ∈ C)).card : ℂ) - 2 * ((univ.filter fun c : Word n => c ∈ C ∧ wt c % 4 = 2).card : ℂ) := by
  rw [W_eq]
  have : ∀ c ∈ univ.filter (· ∈ C), Complex.I ^ wt c = 1 - 2 * (if wt c % 4 = 2 then 1 else 0) := by
    intro c hc
    rcases I_pow_even (heven c (mem_filter_code.1 hc)) with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h', if_neg (by omega)]; ring
    · rw [h', if_pos h]; ring
  rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, sum_boole,
    filter_filter]

/-- Lemma 2.3(b); `β = 4 Arf(Q)`. -/
theorem lem_2_3_b (C : Code n) (hC : IsLCD C) (heven : ∀ c ∈ C, wt c % 2 = 0) :
    IsCharVec C 0 ∧ Even (dim C) ∧ W C = (-1) ^ arf C * 2 ^ (dim C / 2) := by
  have hdot : ∀ c ∈ C, dot c c = 0 := fun c hc => by
    have h := heven c hc
    rw [wt_mod_two] at h
    rcases zmod2_cases (dot c c) with h' | h'
    · exact h'
    · rw [h'] at h; exact absurd h (by decide)
  have h0 : IsCharVec C 0 := ⟨Submodule.zero_mem _, fun c hc => by rw [dot_zero_left, hdot c hc]⟩
  obtain ⟨β0, hW0, hβ0, hu0⟩ := lcd_brown hC
  have h4 := hu0 0 h0
  rw [wt_zero] at h4
  have hk : dim C % 2 = 0 := by unfold Int.ModEq at *; omega
  have hkev : Even (dim C) := Nat.even_iff.2 hk
  refine ⟨h0, hkev, ?_⟩
  obtain ⟨q, hq⟩ : (4 : ℤ) ∣ β0 := by
    have := (Int.ModEq.dvd h4.symm); simpa using this
  have hsq : (Real.sqrt 2 : ℂ) ^ dim C = 2 ^ (dim C / 2) := by
    rw [show dim C = 2 * (dim C / 2) by omega, sqrt2_pow_two_mul]
    congr 1; omega
  rw [hq, omega_zpow_four_mul, hsq] at hW0
  -- `W C` as an integer
  have hWint := W_even_eq heven
  have hPpos : (0 : ℤ) < 2 ^ (dim C / 2) := by positivity
  rcases Int.even_or_odd q with hq2 | hq2
  · rw [hq2.neg_one_zpow, mul_one] at hW0
    have hc : ((univ.filter (· ∈ C)).card : ℤ)
        - 2 * ((univ.filter fun c : Word n => c ∈ C ∧ wt c % 4 = 2).card : ℤ) = 2 ^ (dim C / 2) := by
      have := hWint.symm.trans hW0
      exact_mod_cast this
    have harf : arf C = 0 := by
      unfold arf
      rw [if_neg]
      generalize (2 : ℤ) ^ (dim C / 2) = P at hc hPpos
      omega
    rw [harf, hW0, pow_zero, one_mul]
  · rw [hq2.neg_one_zpow] at hW0
    have hc : ((univ.filter (· ∈ C)).card : ℤ)
        - 2 * ((univ.filter fun c : Word n => c ∈ C ∧ wt c % 4 = 2).card : ℤ) = - 2 ^ (dim C / 2) := by
      have h1 := hWint.symm.trans hW0
      have h2 : ((((univ.filter (· ∈ C)).card : ℤ)
          - 2 * ((univ.filter fun c : Word n => c ∈ C ∧ wt c % 4 = 2).card : ℤ) : ℤ) : ℂ)
          = ((- 2 ^ (dim C / 2) : ℤ) : ℂ) := by push_cast; rw [h1]; ring
      exact_mod_cast h2
    have harf : arf C = 1 := by
      unfold arf
      rw [if_pos]
      generalize (2 : ℤ) ^ (dim C / 2) = P at hc hPpos
      omega
    rw [harf, hW0, pow_one]; ring

/-! ## Lemma 2.4 -/

/-- Lemma 2.4. -/
theorem lem_2_4 (C C' : Code n) (hle : C' ≤ C) (hdis : C' ⊓ hull C = ⊥) (hsup : C' ⊔ hull C = C) :
    IsLCD C' ∧ dim C' + dim (hull C) = dim C ∧ (∀ r, IsCharVec C' r → IsCharVec C r) ∧
      W C = W C' * W (hull C) ∧
      (DoublyEven (hull C) → W (hull C) = 2 ^ dim (hull C)) ∧ (¬ DoublyEven (hull C) → W (hull C) = 0) ∧
      (DoublyEven (hull C) → ∀ β : ℤ, IsBrown C β ↔ IsBrown C' β) := by
  have hL := compl_hull_isLCD hle hdis hsup
  have hd := dim_compl_hull hdis hsup
  have hW : W C = W C' * W (hull C) :=
    W_of_orth_sup C' (hull C) C hdis hsup (fun a ha b hb => hb.2 a (hle ha))
  have hH := W_selfOrth (hull_selfOrth C)
  refine ⟨hL, hd, fun r hr => isCharVec_of_compl hle hsup hr, hW, hH.1, hH.2, fun hde β => ?_⟩
  rw [isBrown_lcd_iff hL, isBrown_iff, hW, hH.1 hde, ← hd]
  have h2 : (Real.sqrt 2 : ℂ) ^ (dim C' + dim (hull C) + dim (hull C))
      = (Real.sqrt 2 : ℂ) ^ dim C' * 2 ^ dim (hull C) := by
    rw [add_assoc, pow_add, ← two_mul, sqrt2_pow_two_mul]
  rw [h2]
  constructor
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero (dim (hull C)) (two_ne_zero : (2 : ℂ) ≠ 0))
    rw [h]; ring
  · intro h; rw [h]; ring

/-- Lemma 2.4, the consequences stated after it and in Section 1: `W_C(1,i) = 0` if `ε = 0`; if `ε = 1`, a Brown
invariant exists, it is determined modulo `8`, and `β ≡ k - h (mod 2)`; `wt(r) ≡ k - h (mod 2)` for every
characteristic vector. -/
theorem lem_2_4_beta (C : Code n) :
    (¬ DoublyEven (hull C) → W C = 0) ∧ (DoublyEven (hull C) → ∃ β : ℤ, IsBrown C β) ∧
      (∀ β : ℤ, IsBrown C β → DoublyEven (hull C) ∧ β ≡ dim C - dim (hull C) [ZMOD 2] ∧
        ∀ β' : ℤ, IsBrown C β' ↔ β' ≡ β [ZMOD 8]) ∧
      ∀ r, IsCharVec C r → (wt r : ℤ) ≡ dim C - dim (hull C) [ZMOD 2] := by
  obtain ⟨C', hle, hdis, hsup⟩ := exists_compl_hull C
  obtain ⟨hL, hd, hchar, hW, _, hnde, hbr⟩ := lem_2_4 C C' hle hdis hsup
  obtain ⟨β0, hW0, hβ0, hu0⟩ := lcd_brown hL
  have hnde' : ¬ DoublyEven (hull C) → W C = 0 := fun h => by rw [hW, hnde h, mul_zero]
  refine ⟨hnde', fun h => ⟨β0, (hbr h β0).2 ((isBrown_lcd_iff hL).2 hW0)⟩, fun β hβ => ?_, fun r hr => ?_⟩
  · have hde : DoublyEven (hull C) := by
      by_contra h
      exact W_ne_zero_of_isBrown hβ (hnde' h)
    have hβ' := (isBrown_lcd_iff hL).1 ((hbr hde β).1 hβ)
    have h8 := modEq_of_W hβ' hW0
    refine ⟨hde, by unfold Int.ModEq at *; omega, fun β' => ?_⟩
    rw [isBrown_iff, isBrown_iff.1 hβ]
    constructor
    · intro h
      exact (omega_zpow_inj (mul_left_cancel₀ (pow_ne_zero _ sqrt2_ne_zero) h)).symm
    · intro h
      rw [omega_zpow_of_modEq h]
  · obtain ⟨u', hu'⟩ := exists_charVec_of_isLCD hL
    have hx := (isCharVec_iff_sub (hchar u' hu')).1 hr
    have hxe := wt_even_of_dot (dot_hull_left hx hx.1)
    have h2 := wt_add_mod_two u' (r - u')
    rw [show u' + (r - u') = r by abel] at h2
    have h4 := hu0 u' hu'
    unfold Int.ModEq at *
    omega

end InfoSetsMod8.Formal
