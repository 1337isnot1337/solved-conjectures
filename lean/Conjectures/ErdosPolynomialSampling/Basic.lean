/-
Sampling polynomials with all zeros on the unit circle: fixed samples.

The samples are `exp (t j * I)` for angles `t 0 < t 1 < ... < t n < t 0 + 2 * π`.
`theorem_two` below computes the weighted sampled minimum over monic polynomials of
degree `n` with unit roots, and identifies all minimizers.
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace ErdosPolynomialSampling

open Complex Polynomial Finset
open scoped Real ComplexConjugate

variable {n : ℕ}

/-- The sample with angle `t j`. -/
noncomputable def w (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℂ := exp (t j * I)

/-- Angles in strictly increasing order within one turn. -/
def IsSorted (t : Fin (n + 1) → ℝ) : Prop :=
  StrictMono t ∧ t (Fin.last n) < t 0 + 2 * π

/-- The angle following `t j` on the circle. -/
noncomputable def nxt (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  if j = Fin.last n then t 0 + 2 * π else t (j + 1)

/-- `‖W'(w_j)‖` for `W = ∏ (z - w_k)`. -/
noncomputable def absW (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  ∏ k ∈ univ.erase j, ‖w t j - w t k‖

/-- The real half-angle interpolant with data `b`. -/
noncomputable def F (t b : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ j, b j * ∏ k ∈ univ.erase j, Real.sin ((x - t k) / 2) / Real.sin ((t j - t k) / 2)

/-- The complex interpolant of degree at most `n` with data `exp (i n t_j / 2) b_j`. -/
noncomputable def Q (t b : Fin (n + 1) → ℝ) : ℂ[X] :=
  Lagrange.interpolate univ (w t) (fun j => exp (((n : ℝ) * t j / 2 : ℝ) * I) * (b j : ℂ))

/-- The coefficient of `z ^ n` in `Q t b`. -/
noncomputable def L (t b : Fin (n + 1) → ℝ) : ℂ := (Q t b).coeff n

/-- The planar signed vector sum associated with `b`. -/
noncomputable def V (t b : Fin (n + 1) → ℝ) : ℂ :=
  ∑ j, (((-1) ^ (n - j.val) * b j / absW t j : ℝ) : ℂ) * exp ((t j / 2 : ℝ) * I)

/-- The monic normalization of `Q t b`. -/
noncomputable def normQ (t b : Fin (n + 1) → ℝ) : ℂ[X] := C (L t b)⁻¹ * Q t b

/-- Monic polynomials of degree `n` with all zeros on the unit circle. -/
def IsAdm (n : ℕ) (P : ℂ[X]) : Prop :=
  ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) ∧ P = ∏ i, (X - C (z i))

lemma norm_w (t : Fin (n + 1) → ℝ) (j) : ‖w t j‖ = 1 := by
  simp [w, norm_exp_ofReal_mul_I]

lemma IsSorted.lt_add {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (j k) : t j < t k + 2 * π := by
  have h1 : t j ≤ t (Fin.last n) := ht.1.monotone (Fin.le_last j)
  have h2 : t 0 ≤ t k := ht.1.monotone (Fin.zero_le k)
  have := ht.2
  linarith

lemma exp_sub_exp (x y : ℝ) :
    exp (x * I) - exp (y * I) =
      2 * I * exp (((x + y) / 2 : ℝ) * I) * (Real.sin ((x - y) / 2) : ℂ) := by
  have h1 : (x : ℂ) * I = (((x + y) / 2 : ℝ) : ℂ) * I + (((x - y) / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have h2 : (y : ℂ) * I = (((x + y) / 2 : ℝ) : ℂ) * I + (-(((x - y) / 2 : ℝ) : ℂ)) * I := by
    push_cast; ring
  rw [h1, h2, exp_add, exp_add, ofReal_sin, Complex.sin]
  linear_combination (exp (((x + y) / 2 : ℝ) * I) * (exp ((((x - y) / 2 : ℝ) : ℂ) * I) -
    exp (-(((x - y) / 2 : ℝ) : ℂ) * I))) * I_sq

lemma norm_exp_sub_exp (x y : ℝ) :
    ‖exp (x * I) - exp (y * I)‖ = 2 * |Real.sin ((x - y) / 2)| := by
  rw [exp_sub_exp, norm_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_real, norm_I,
    Real.norm_eq_abs, RCLike.norm_ofNat, mul_one, mul_one]

lemma absW_eq (t : Fin (n + 1) → ℝ) (j) :
    absW t j = ∏ k ∈ univ.erase j, 2 * |Real.sin ((t j - t k) / 2)| :=
  prod_congr rfl fun _ _ => norm_exp_sub_exp _ _

lemma sin_half_ne {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {j k} (h : j ≠ k) :
    Real.sin ((t j - t k) / 2) ≠ 0 := by
  have h1 := ht.lt_add j k
  have h2 := ht.lt_add k j
  rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)]
  intro h3
  exact h (ht.1.injective (by linarith))

lemma w_injective {t : Fin (n + 1) → ℝ} (ht : IsSorted t) : Function.Injective (w t) := by
  intro j k h
  by_contra hne
  have := norm_exp_sub_exp (t j) (t k)
  unfold w at h
  rw [h, sub_self, norm_zero] at this
  exact sin_half_ne ht hne (abs_eq_zero.1 (by linarith))

lemma absW_pos {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (j) : 0 < absW t j := by
  refine prod_pos fun k hk => norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
  exact (mem_erase.1 hk).1 (w_injective ht h).symm

lemma card_erase_univ (j : Fin (n + 1)) : (univ.erase j).card = n := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega

lemma degree_Q {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (b) : (Q t b).degree < ((n + 1 : ℕ)) := by
  have := Lagrange.degree_interpolate_lt
    (fun j => exp (((n : ℝ) * t j / 2 : ℝ) * I) * (b j : ℂ))
    (s := univ) (w_injective ht).injOn
  simpa [Q] using this

lemma eval_Q_node {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (b) (j) :
    (Q t b).eval (w t j) = exp (((n : ℝ) * t j / 2 : ℝ) * I) * (b j : ℂ) :=
  Lagrange.eval_interpolate_at_node _ (w_injective ht).injOn (mem_univ j)

lemma eval_Q {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (b) (x : ℝ) :
    (Q t b).eval (exp (x * I)) = exp (((n : ℝ) * x / 2 : ℝ) * I) * (F t b x : ℂ) := by
  rw [Q, Lagrange.interpolate_apply, eval_finsetSum, F, ofReal_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have key : (Lagrange.basis univ (w t) j).eval (exp (x * I)) =
      exp ((((n : ℝ) * (x - t j) / 2) : ℝ) * I) *
        ((∏ k ∈ univ.erase j, Real.sin ((x - t k) / 2) / Real.sin ((t j - t k) / 2) : ℝ) : ℂ) := by
    have e : exp ((((n : ℝ) * (x - t j) / 2) : ℝ) * I) =
        ∏ _k ∈ univ.erase j, exp ((((x - t j) / 2) : ℝ) * I) := by
      rw [prod_const, card_erase_univ, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [e, Lagrange.basis, eval_prod, ofReal_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hjk : j ≠ k := (mem_erase.1 hk).1.symm
    have hs : (Real.sin ((t j - t k) / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sin_half_ne ht hjk)
    have hw : w t j - w t k ≠ 0 := sub_ne_zero.2 fun h => hjk (w_injective ht h)
    have hx : exp ((((x + t k) / 2 : ℝ)) * I) =
        exp ((((x - t j) / 2) : ℝ) * I) * exp ((((t j + t k) / 2 : ℝ)) * I) := by
      rw [← exp_add]; congr 1; push_cast; ring
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
    rw [inv_mul_eq_iff_eq_mul₀ hw]
    unfold w
    rw [exp_sub_exp, exp_sub_exp, hx, ofReal_div]
    field_simp
    rw [← ofReal_mul, mul_div_cancel₀ _ (sin_half_ne ht hjk)]
  rw [eval_mul, eval_C, key, ofReal_mul]
  have : exp (((n : ℝ) * t j / 2 : ℝ) * I) * exp ((((n : ℝ) * (x - t j) / 2) : ℝ) * I)
      = exp (((n : ℝ) * x / 2 : ℝ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [← this]; ring

lemma continuous_F (t b : Fin (n + 1) → ℝ) : Continuous (F t b) := by
  unfold F; fun_prop

lemma F_node {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (b) (j) : F t b (t j) = b j := by
  have h := eval_Q ht b (t j)
  rw [show exp (t j * I) = w t j from rfl, eval_Q_node ht] at h
  exact_mod_cast (mul_left_cancel₀ (exp_ne_zero _) h).symm

lemma F_add_two_pi (t b : Fin (n + 1) → ℝ) (x : ℝ) :
    F t b (x + 2 * π) = (-1) ^ n * F t b x := by
  unfold F
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have : ∀ k, Real.sin ((x + 2 * π - t k) / 2) / Real.sin ((t j - t k) / 2)
      = (-1) * (Real.sin ((x - t k) / 2) / Real.sin ((t j - t k) / 2)) := by
    intro k
    rw [show (x + 2 * π - t k) / 2 = (x - t k) / 2 + π by ring, Real.sin_add_pi]; ring
  rw [prod_congr rfl (fun k _ => this k), prod_mul_distrib, prod_const, card_erase_univ]
  ring

lemma sin_prod_sign {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (j) :
    ∏ k ∈ univ.erase j, Real.sin ((t j - t k) / 2)
      = (-1) ^ (n - j.val) * ∏ k ∈ univ.erase j, |Real.sin ((t j - t k) / 2)| := by
  have h : ∀ k ∈ univ.erase j, Real.sin ((t j - t k) / 2)
      = (if j < k then -1 else 1) * |Real.sin ((t j - t k) / 2)| := by
    intro k hk
    have hkj : k ≠ j := (mem_erase.1 hk).1
    have h1 := ht.lt_add j k
    have h2 := ht.lt_add k j
    split_ifs with hlt
    · have := ht.1 hlt
      have : Real.sin ((t j - t k) / 2) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      rw [abs_of_neg this]; ring
    · have := ht.1 (lt_of_le_of_ne (not_lt.1 hlt) hkj)
      have : 0 < Real.sin ((t j - t k) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [abs_of_pos this]; ring
  have hf : (univ.erase j).filter (fun k => j < k) = Ioi j := by
    ext k
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
  rw [prod_congr rfl h, prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one, hf,
    Fin.card_Ioi]
  congr 2

/-- The unit constant relating `L` and `V`. -/
noncomputable def phase (t : Fin (n + 1) → ℝ) : ℂ :=
  (I ^ n * exp (((∑ k, t k) / 2 : ℝ) * I))⁻¹

lemma norm_phase (t : Fin (n + 1) → ℝ) : ‖phase t‖ = 1 := by
  simp only [phase, norm_inv, norm_mul, norm_pow, norm_I, one_pow, norm_exp_ofReal_mul_I, mul_one,
    inv_one]

lemma prod_w_sub {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (j) :
    ∏ k ∈ univ.erase j, (w t j - w t k)
      = I ^ n * exp (((((n : ℝ) - 1) * t j + ∑ k, t k) / 2 : ℝ) * I)
        * (((-1) ^ (n - j.val) * absW t j : ℝ) : ℂ) := by
  have h1 : ∀ k ∈ univ.erase j, w t j - w t k = I * exp ((((t j + t k) / 2 : ℝ)) * I)
      * ((2 * Real.sin ((t j - t k) / 2) : ℝ) : ℂ) := by
    intro k _
    unfold w; rw [exp_sub_exp, ofReal_mul]; push_cast; ring
  have h2 : ∏ k ∈ univ.erase j, exp ((((t j + t k) / 2 : ℝ)) * I)
      = exp (((((n : ℝ) - 1) * t j + ∑ k, t k) / 2 : ℝ) * I) := by
    rw [← exp_sum]; congr 1
    rw [← sum_mul, ← ofReal_sum]
    congr 2
    rw [← sum_div, sum_add_distrib, sum_const, card_erase_univ, sum_erase_eq_sub (mem_univ j)]
    simp; ring
  have h3 : ∏ k ∈ univ.erase j, (2 * Real.sin ((t j - t k) / 2))
      = (-1) ^ (n - j.val) * absW t j := by
    rw [absW_eq, prod_mul_distrib, prod_mul_distrib, sin_prod_sign ht]; ring
  rw [prod_congr rfl h1, prod_mul_distrib, prod_mul_distrib, prod_const, card_erase_univ, h2,
    ← ofReal_prod, h3]

lemma L_eq {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (b) : L t b = phase t * V t b := by
  have hc := Lagrange.coeff_eq_sum (s := univ) (v := w t) (w_injective ht).injOn (P := Q t b)
    (by simpa using degree_Q ht b)
  simp only [card_univ, Fintype.card_fin, add_tsub_cancel_right] at hc
  rw [L, hc, V, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_Q_node ht, prod_w_sub ht, phase]
  have ha : (absW t j : ℂ) ≠ 0 := ofReal_ne_zero.2 (absW_pos ht j).ne'
  have he : exp (((n : ℝ) * t j / 2 : ℝ) * I)
      = exp (((((n : ℝ) - 1) * t j + ∑ k, t k) / 2 : ℝ) * I)
        * (exp (((∑ k, t k) / 2 : ℝ) * I))⁻¹ * exp ((t j / 2 : ℝ) * I) := by
    rw [← exp_neg, ← exp_add, ← exp_add]; congr 1; push_cast; ring
  have hs : ((-1 : ℂ) ^ (n - j.val)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hs0 : (-1 : ℂ) ^ (n - j.val) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [he]
  push_cast
  field_simp
  rw [hs, mul_one]

lemma norm_L {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (b) : ‖L t b‖ = ‖V t b‖ := by
  rw [L_eq ht, norm_mul, norm_phase, one_mul]

/-- The projection of `V` onto the direction `s`. -/
lemma re_V (t b : Fin (n + 1) → ℝ) (s : ℝ) :
    (exp (-(s : ℂ) * I) * V t b).re
      = ∑ j, (-1) ^ (n - j.val) * b j / absW t j * Real.cos (s - t j / 2) := by
  rw [V, mul_sum, re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, ← exp_add,
    show -(s : ℂ) * I + ((t j / 2 : ℝ) : ℂ) * I = ((t j / 2 - s : ℝ) : ℂ) * I by push_cast; ring,
    re_ofReal_mul, exp_ofReal_mul_I_re, ← Real.cos_neg, neg_sub]

lemma re_arg (z : ℂ) : (exp (-(arg z : ℂ) * I) * z).re = ‖z‖ := by
  have h := norm_mul_exp_arg_mul_I z
  have : exp (-(arg z : ℂ) * I) * z = (‖z‖ : ℂ) := by
    conv_lhs => arg 2; rw [← h]
    rw [mul_left_comm, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
  rw [this, ofReal_re]

/-- If `‖z‖ ≤ R` and the projection in direction `s` is `R`, then `z = R e^{is}`. -/
lemma eq_of_re {z : ℂ} {R s : ℝ} (h1 : ‖z‖ ≤ R) (h2 : (exp (-(s : ℂ) * I) * z).re = R) :
    z = R * exp (s * I) := by
  set u := exp (-(s : ℂ) * I) * z with hu
  have hun : ‖u‖ = ‖z‖ := by rw [hu, norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
  have him : u.im = 0 := by
    have h3 := Complex.sq_norm u
    rw [normSq_apply, hun, h2] at h3
    have : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg u.im]
  have : u = R := Complex.ext (by simpa using h2) (by simpa using him)
  rw [← this, hu, mul_comm (exp _) z, mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero,
    mul_one]

lemma prod_X_sub_eq_of_roots {P : ℂ[X]} (hP : P.degree < ((n + 1 : ℕ))) (h0 : P.coeff n ≠ 0)
    (z : Fin n → ℂ) (hz : Function.Injective z) (hr : ∀ i, P.eval (z i) = 0) :
    C (P.coeff n)⁻¹ * P = ∏ i, (X - C (z i)) := by
  set M := ∏ i, (X - C (z i)) with hM
  have hMm : M.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hMd : M.natDegree = n := by
    rw [hM, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]
  have hD : P - C (P.coeff n) * M = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := univ) (v := z) hz.injOn ?_ ?_
    · rw [card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
      intro m hm
      rcases hm.eq_or_lt with rfl | hm
      · have : M.coeff n = 1 := by
          have := hMm.coeff_natDegree; rwa [hMd] at this
        rw [coeff_sub, coeff_C_mul, this, mul_one, sub_self]
      · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hMd.trans_lt hm), mul_zero,
          sub_zero]
        refine coeff_eq_zero_of_degree_lt (hP.trans_le ?_)
        exact_mod_cast Nat.succ_le_of_lt hm
    · intro i _
      rw [eval_sub, eval_mul, hr, hM, eval_prod,
        prod_eq_zero (mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self]), mul_zero, sub_zero]
  rw [sub_eq_zero] at hD
  conv_lhs => arg 2; rw [hD]
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h0, C_1, one_mul]

lemma nxt_le {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (j) : nxt t j ≤ t 0 + 2 * π := by
  unfold nxt
  split_ifs
  · rfl
  · exact (ht.lt_add _ _).le

lemma nxt_le_of_lt {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {j k} (h : j < k) : nxt t j ≤ t k := by
  have hj : j ≠ Fin.last n := (h.trans_le (Fin.le_last _)).ne
  rw [nxt, ite_eq_right hj]
  exact ht.1.monotone (Fin.add_one_le_of_lt h)

lemma lt_nxt {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (j) : t j < nxt t j := by
  unfold nxt
  split_ifs with h
  · exact ht.lt_add _ _
  · exact ht.1 (Fin.lt_add_one_iff.2 (lt_of_le_of_ne (Fin.le_last _) h))

lemma exp_ne_of_lt {x y : ℝ} (h : x < y) (h' : y < x + 2 * π) : exp (x * I) ≠ exp (y * I) := by
  intro e
  have h1 := norm_exp_sub_exp y x
  rw [e, sub_self, norm_zero] at h1
  have := Real.sin_pos_of_pos_of_lt_pi (x := (y - x) / 2) (by linarith) (by linarith)
  rw [abs_of_pos this] at h1
  linarith

/-- Points chosen in pairwise different gaps give different points of the circle. -/
lemma exp_gap_ne {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {j k : Fin (n + 1)} (h : j ≠ k)
    {x y : ℝ} (hx : x ∈ Set.Ioo (t j) (nxt t j)) (hy : y ∈ Set.Ioo (t k) (nxt t k)) :
    exp (x * I) ≠ exp (y * I) := by
  have aux : ∀ j k : Fin (n + 1), j < k → ∀ x y : ℝ, x ∈ Set.Ioo (t j) (nxt t j) →
      y ∈ Set.Ioo (t k) (nxt t k) → exp (x * I) ≠ exp (y * I) := by
    intro j k hjk x y hx hy
    have h1 := nxt_le_of_lt ht hjk
    have h2 := nxt_le ht k
    have h3 : t 0 ≤ t j := ht.1.monotone (Fin.zero_le _)
    exact exp_ne_of_lt (by linarith [hx.2, hy.1]) (by linarith [hx.1, hy.2])
  rcases h.lt_or_gt with h | h
  · exact aux j k h x y hx hy
  · exact (aux k j h y x hy hx).symm

/-- `τ` picks one point in every gap except gap `i`. -/
def GapPoints (t : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (τ : Fin n → ℝ) : Prop :=
  ∀ k, τ k ∈ Set.Ioo (t (i.succAbove k)) (nxt t (i.succAbove k))

/-- `P` has one simple zero in each gap except gap `i`, and no other zeros. -/
def OmitsGap (t : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (P : ℂ[X]) : Prop :=
  ∃ τ : Fin n → ℝ, GapPoints t i τ ∧ P = ∏ k, (X - C (exp (τ k * I)))

lemma GapPoints.injective {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {i τ} (h : GapPoints t i τ) :
    Function.Injective fun k => exp (τ k * I) := by
  intro a b hab
  by_contra hne
  exact exp_gap_ne ht (fun e => hne (i.succAbove_right_injective e)) (h a) (h b) hab

lemma OmitsGap.isAdm {t : Fin (n + 1) → ℝ} {i P} (h : OmitsGap t i P) : IsAdm n P := by
  obtain ⟨τ, _, rfl⟩ := h
  exact ⟨_, fun k => norm_exp_ofReal_mul_I _, rfl⟩

/-- The omitted gap of a polynomial is unique. -/
lemma OmitsGap.unique {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {i i' P} (h : OmitsGap t i P)
    (h' : OmitsGap t i' P) : i = i' := by
  obtain ⟨τ, hτ, rfl⟩ := h
  obtain ⟨τ', hτ', e⟩ := h'
  by_contra hne
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
  have h0 : (∏ k, (X - C (exp (τ k * I)))).eval (exp (τ k * I)) = 0 := by
    rw [eval_prod, prod_eq_zero (mem_univ k)]; simp
  rw [e, eval_prod, prod_eq_zero_iff] at h0
  obtain ⟨m, _, hm⟩ := h0
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hm
  exact exp_gap_ne ht (j := i.succAbove k) (k := i'.succAbove m)
    (by rw [hk]; exact (Fin.succAbove_ne _ _).symm) (hτ k) (hτ' m) hm

lemma exists_root_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (h : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨x, hx, e⟩ := intermediate_value_Ioo' hab.le hf.continuousOn ⟨hb, ha⟩
    exact ⟨x, hx, e⟩
  · obtain ⟨x, hx, e⟩ := intermediate_value_Ioo hab.le hf.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx, e⟩

/-- The sign used in the extremal data. -/
noncomputable def sg (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma sg_mul_self (x : ℝ) : sg x * x = |x| := by
  unfold sg; split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h)]; ring

lemma abs_sg (x : ℝ) : |sg x| = 1 := by unfold sg; split_ifs <;> simp

lemma sg_neg {x : ℝ} (h : x ≠ 0) : sg (-x) = -sg x := by
  unfold sg
  rcases h.lt_or_gt with h | h
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; norm_num
  · rw [ite_eq_right (by linarith), ite_eq_left h.le]

lemma sg_mul_sg {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sg x * sg y = sg (x * y) := by
  unfold sg
  rcases hx.lt_or_gt with h | h <;> rcases hy.lt_or_gt with h' | h'
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_left (mul_pos_of_neg_of_neg h h').le]; norm_num
  · rw [ite_eq_right (by linarith), ite_eq_left h'.le, ite_eq_right (not_le.2 (mul_neg_of_neg_of_pos h h'))]
    norm_num
  · rw [ite_eq_left h.le, ite_eq_right (by linarith), ite_eq_right (not_le.2 (mul_neg_of_pos_of_neg h h'))]
    norm_num
  · rw [ite_eq_left h.le, ite_eq_left h'.le, ite_eq_left (mul_pos h h').le]; norm_num

/-- The alternating data determined by the direction `s` and magnitudes `a`. -/
noncomputable def alt (t : Fin (n + 1) → ℝ) (s : ℝ) (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  (-1) ^ (n - j.val) * sg (Real.cos (s - t j / 2)) * a j

lemma neg_one_pow_sq (m : ℕ) : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by
  rw [← mul_pow]; simp

lemma re_V_alt (t : Fin (n + 1) → ℝ) (s : ℝ) (a) :
    (exp (-(s : ℂ) * I) * V t (alt t s a)).re
      = ∑ j, a j / absW t j * |Real.cos (s - t j / 2)| := by
  rw [re_V]
  refine sum_congr rfl fun j _ => ?_
  rw [← sg_mul_self, alt]
  linear_combination (sg (Real.cos (s - t j / 2)) * a j / absW t j
    * Real.cos (s - t j / 2)) * neg_one_pow_sq (n - j.val)

lemma V_alt_ne {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {s : ℝ} {a : Fin (n + 1) → ℝ}
    (ha : ∀ j, 0 < a j) (hc : ∀ j, Real.cos (s - t j / 2) ≠ 0) : V t (alt t s a) ≠ 0 := by
  intro h
  have := re_V_alt t s a
  rw [h, mul_zero, zero_re] at this
  have : 0 < ∑ j, a j / absW t j * |Real.cos (s - t j / 2)| :=
    sum_pos (fun j _ => mul_pos (div_pos (ha j) (absW_pos ht j)) (abs_pos.2 (hc j)))
      univ_nonempty
  linarith

lemma cos_nxt {t : Fin (n + 1) → ℝ} (s : ℝ) (j : Fin (n + 1)) :
    Real.cos (s - nxt t j / 2)
      = (if j = Fin.last n then -1 else 1) * Real.cos (s - t (j + 1) / 2) := by
  unfold nxt
  split_ifs with h
  · subst h
    rw [Fin.last_add_one, show s - (t 0 + 2 * π) / 2 = s - t 0 / 2 - π by ring, Real.cos_sub_pi]
    ring
  · rw [one_mul]

lemma F_alt_nxt {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (s : ℝ) (a) (j : Fin (n + 1))
    (hc : ∀ j, Real.cos (s - t j / 2) ≠ 0) :
    F t (alt t s a) (nxt t j)
      = -((-1) ^ (n - j.val)) * sg (Real.cos (s - nxt t j / 2)) * a (j + 1) := by
  rw [cos_nxt]
  unfold nxt
  split_ifs with h
  · subst h
    rw [Fin.last_add_one, F_add_two_pi, F_node ht]
    simp only [alt, Fin.val_zero, Fin.val_last, Nat.sub_zero, Nat.sub_self, pow_zero,
      neg_one_mul (Real.cos _)]
    rw [sg_neg (hc 0)]
    linear_combination (sg (Real.cos (s - t 0 / 2)) * a 0) * neg_one_pow_sq n
  · rw [one_mul, F_node ht, alt]
    have hj : j.val < n := by
      have := Fin.val_lt_last h; exact this
    have h1 : (j + 1 : Fin (n + 1)).val = j.val + 1 := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 h)
    have h2 : n - j.val = (n - (j.val + 1)) + 1 := by omega
    rw [h1, h2, pow_succ]; ring

/-- At most one gap has a change of sign of the cosine. -/
lemma cos_change_unique {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {s : ℝ} {j k : Fin (n + 1)}
    (hj : Real.cos (s - t j / 2) * Real.cos (s - nxt t j / 2) < 0)
    (hk : Real.cos (s - t k / 2) * Real.cos (s - nxt t k / 2) < 0) : j = k := by
  have root : ∀ j : Fin (n + 1), Real.cos (s - t j / 2) * Real.cos (s - nxt t j / 2) < 0 →
      ∃ x ∈ Set.Ioo (t j) (nxt t j), Real.cos (s - x / 2) = 0 := fun j h =>
    exists_root_of_mul_neg (f := fun x => Real.cos (s - x / 2)) (by fun_prop) (lt_nxt ht j) h
  by_contra hne
  obtain ⟨x, hx, ex⟩ := root j hj
  obtain ⟨y, hy, ey⟩ := root k hk
  apply exp_gap_ne ht hne hx hy
  obtain ⟨p, hp⟩ := Real.cos_eq_zero_iff.1 ex
  obtain ⟨q, hq⟩ := Real.cos_eq_zero_iff.1 ey
  have : (x : ℂ) * I = y * I + ((q - p : ℤ) : ℂ) * (2 * π * I) := by
    have : x = y + ((q - p : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    conv_lhs => rw [this]
    push_cast; ring
  rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma exists_omitted {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {s : ℝ}
    (hc : ∀ j, Real.cos (s - t j / 2) ≠ 0) :
    ∃ i, ∀ j ≠ i, 0 < Real.cos (s - t j / 2) * Real.cos (s - nxt t j / 2) := by
  have hne : ∀ j, Real.cos (s - t j / 2) * Real.cos (s - nxt t j / 2) ≠ 0 := by
    intro j
    refine mul_ne_zero (hc j) ?_
    rw [cos_nxt]
    exact mul_ne_zero (by split_ifs <;> norm_num) (hc _)
  by_cases h : ∃ i, Real.cos (s - t i / 2) * Real.cos (s - nxt t i / 2) < 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, fun j hj => ?_⟩
    rcases (hne j).lt_or_gt with h | h
    · exact absurd (cos_change_unique ht h hi) hj
    · exact h
  · push Not at h
    exact ⟨0, fun j _ => lt_of_le_of_ne (h j) (hne j).symm⟩

/-- Alternating data with positive magnitudes give an admissible polynomial. -/
lemma alt_omits {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {s : ℝ} {a : Fin (n + 1) → ℝ}
    (ha : ∀ j, 0 < a j) (hc : ∀ j, Real.cos (s - t j / 2) ≠ 0) {i : Fin (n + 1)}
    (hi : ∀ j ≠ i, 0 < Real.cos (s - t j / 2) * Real.cos (s - nxt t j / 2)) :
    OmitsGap t i (normQ t (alt t s a)) := by
  have hroot : ∀ j ≠ i, ∃ x ∈ Set.Ioo (t j) (nxt t j), F t (alt t s a) x = 0 := by
    intro j hj
    refine exists_root_of_mul_neg (continuous_F _ _) (lt_nxt ht j) ?_
    have hn : Real.cos (s - nxt t j / 2) ≠ 0 := right_ne_zero_of_mul (hi j hj).ne'
    have hsg : sg (Real.cos (s - t j / 2)) * sg (Real.cos (s - nxt t j / 2)) = 1 := by
      rw [sg_mul_sg (hc j) hn, sg, ite_eq_left (hi j hj).le]
    have e : F t (alt t s a) (t j) * F t (alt t s a) (nxt t j) = -(a j * a (j + 1)) := by
      rw [F_node ht, F_alt_nxt ht _ _ _ hc, alt]
      linear_combination (-(a j * a (j + 1)) * sg (Real.cos (s - t j / 2))
        * sg (Real.cos (s - nxt t j / 2))) * neg_one_pow_sq (n - j.val)
        - (a j * a (j + 1)) * hsg
    rw [e]
    exact neg_neg_of_pos (mul_pos (ha _) (ha _))
  choose τ hτ h0 using fun k => hroot (i.succAbove k) (Fin.succAbove_ne i k)
  refine ⟨τ, hτ, ?_⟩
  have hL : L t (alt t s a) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_L ht, norm_ne_zero_iff]; exact V_alt_ne ht ha hc
  refine prod_X_sub_eq_of_roots (degree_Q ht _) hL _ (GapPoints.injective ht hτ) fun k => ?_
  rw [eval_Q ht, h0, ofReal_zero, mul_zero]

/-! ### Admissible polynomials give real data -/

lemma admissible_data {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {P : ℂ[X]} (hP : IsAdm n P) :
    ∃ b : Fin (n + 1) → ℝ, ‖V t b‖ = 1 ∧ (∀ j, |b j| = ‖P.eval (w t j)‖) ∧ P = normQ t b := by
  obtain ⟨z, hz, rfl⟩ := hP
  set u : Fin n → ℝ := fun i => arg (z i) with hu
  have hzu : ∀ i, z i = exp (u i * I) := by
    intro i
    have := norm_mul_exp_arg_mul_I (z i)
    rw [hz i, ofReal_one, one_mul] at this
    exact this.symm
  set K : ℂ := ∏ i, I * exp ((u i / 2 : ℝ) * I) with hK
  have hKn : ‖K‖ = 1 := by simp [hK, norm_exp_ofReal_mul_I, -ofReal_div]
  have hK0 : K ≠ 0 := norm_pos_iff.1 (hKn ▸ one_pos)
  set g : ℝ → ℝ := fun x => ∏ i, 2 * Real.sin ((x - u i) / 2) with hg
  set P := ∏ i, (X - C (z i)) with hPdef
  have heval : ∀ x : ℝ, P.eval (exp (x * I)) = K * exp (((n : ℝ) * x / 2 : ℝ) * I) * g x := by
    intro x
    have e : exp (((n : ℝ) * x / 2 : ℝ) * I) = ∏ _i : Fin n, exp ((x / 2 : ℝ) * I) := by
      rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [hPdef, eval_prod, e, hK, hg, ofReal_prod, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have : exp ((((x + u i) / 2 : ℝ)) * I) = exp ((u i / 2 : ℝ) * I) * exp ((x / 2 : ℝ) * I) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [eval_sub, eval_X, eval_C, hzu i, exp_sub_exp, this, ofReal_mul, ofReal_ofNat]
    ring
  have hPm : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hPd : P.natDegree = n := by
    rw [hPdef, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]
  have hQ : Q t (fun j => g (t j)) = C K⁻¹ * P := by
    refine (Lagrange.eq_interpolate_of_eval_eq _ (w_injective ht).injOn ?_ fun j _ => ?_).symm
    · rw [degree_C_mul (inv_ne_zero hK0), degree_eq_natDegree hPm.ne_zero, hPd, card_univ,
        Fintype.card_fin]
      exact_mod_cast n.lt_succ_self
    · rw [eval_mul, eval_C, show w t j = exp (t j * I) from rfl, heval, ← mul_assoc,
        ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
  have hL : L t (fun j => g (t j)) = K⁻¹ := by
    have h1 : P.coeff n = 1 := by
      have := hPm.coeff_natDegree; rwa [hPd] at this
    rw [L, hQ, coeff_C_mul, h1, mul_one]
  refine ⟨fun j => g (t j), ?_, fun j => ?_, ?_⟩
  · rw [← norm_L ht, hL, norm_inv, hKn, inv_one]
  · rw [show w t j = exp (t j * I) from rfl, heval, norm_mul, norm_mul, hKn,
      norm_exp_ofReal_mul_I, one_mul, one_mul, norm_real, Real.norm_eq_abs]
  · rw [normQ, hL, inv_inv, hQ, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hK0, C_1, one_mul]

/-! ### Theorem 2 -/

/-- The function `h` of Theorem 2. -/
noncomputable def h (t lam : Fin (n + 1) → ℝ) (s : ℝ) : ℝ :=
  ∑ j, (lam j * absW t j)⁻¹ * |Real.cos (s - t j / 2)|

/-- `s` maximizes `h`. -/
def IsMax (t lam : Fin (n + 1) → ℝ) (s : ℝ) : Prop := ∀ s', h t lam s' ≤ h t lam s

lemma h_periodic (t lam : Fin (n + 1) → ℝ) : Function.Periodic (h t lam) π := by
  intro s
  unfold h
  refine sum_congr rfl fun j _ => ?_
  rw [show s + π - t j / 2 = s - t j / 2 + π by ring, Real.cos_add_pi, abs_neg]

lemma exists_isMax (t lam : Fin (n + 1) → ℝ) : ∃ s, IsMax t lam s := by
  have hc : Continuous (h t lam) := by unfold h; fun_prop
  obtain ⟨s, _, hs⟩ := (isCompact_Icc (a := 0) (b := π)).exists_isMaxOn
    (Set.nonempty_Icc.2 Real.pi_pos.le) hc.continuousOn
  refine ⟨s, fun s' => ?_⟩
  obtain ⟨y, hy, e⟩ := (h_periodic t lam).exists_mem_Ico₀ Real.pi_pos s'
  rw [e]
  exact hs (Set.Ico_subset_Icc_self hy)

variable {t lam : Fin (n + 1) → ℝ}

lemma sum_le_h (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {v : Fin (n + 1) → ℝ} {M : ℝ}
    (hv : ∀ j, lam j * |v j| ≤ M) (s : ℝ) :
    ∑ j, (-1) ^ (n - j.val) * v j / absW t j * Real.cos (s - t j / 2) ≤ M * h t lam s := by
  rw [h, mul_sum]
  refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
  have ha := absW_pos ht j
  have hl := hlam j
  rw [abs_mul, abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos ha]
  have : |v j| ≤ M / lam j := by
    rw [le_div_iff₀ hl, mul_comm]; exact hv j
  calc |v j| / absW t j * |Real.cos (s - t j / 2)|
      ≤ M / lam j / absW t j * |Real.cos (s - t j / 2)| := by gcongr
    _ = _ := by rw [mul_inv]; ring

lemma norm_V_le (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {v : Fin (n + 1) → ℝ} {M R : ℝ}
    (hM : 0 ≤ M) (hv : ∀ j, lam j * |v j| ≤ M) (hR : ∀ s, h t lam s ≤ R) : ‖V t v‖ ≤ M * R := by
  rw [← re_arg (V t v), re_V]
  exact (sum_le_h hlam ht hv _).trans (mul_le_mul_of_nonneg_left (hR _) hM)

/-- Every admissible polynomial has weighted sampled maximum at least `1 / R`. -/
theorem lower_bound (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ} (hs : IsMax t lam s)
    {P : ℂ[X]} (hP : IsAdm n P) {M : ℝ} (hM : ∀ j, lam j * ‖P.eval (w t j)‖ ≤ M) :
    1 ≤ M * h t lam s := by
  obtain ⟨b, hb, hab, _⟩ := admissible_data ht hP
  have hM0 : 0 ≤ M := (mul_nonneg (hlam 0).le (norm_nonneg _)).trans (hM 0)
  rw [← hb]
  exact norm_V_le hlam ht hM0 (fun j => (hab j).symm ▸ hM j) hs

lemma h_pos (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ} (hs : IsMax t lam s) :
    0 < h t lam s := by
  refine lt_of_lt_of_le ?_ (hs (t 0 / 2))
  have hnn : ∀ j, 0 ≤ (lam j * absW t j)⁻¹ * |Real.cos (t 0 / 2 - t j / 2)| := fun j =>
    mul_nonneg (inv_nonneg.2 (mul_nonneg (hlam j).le (absW_pos ht j).le)) (abs_nonneg _)
  refine sum_pos' (fun j _ => hnn j) ⟨0, mem_univ _, ?_⟩
  rw [sub_self, Real.cos_zero, abs_one, mul_one]
  exact inv_pos.2 (mul_pos (hlam 0) (absW_pos ht 0))

/-- The unit-magnitude data of formula (4). -/
noncomputable def ext4 (t lam : Fin (n + 1) → ℝ) (s : ℝ) : Fin (n + 1) → ℝ :=
  alt t s fun j => (lam j)⁻¹

/-- The polynomial of formula (4). -/
noncomputable def Pmin (t lam : Fin (n + 1) → ℝ) (s : ℝ) : ℂ[X] := normQ t (ext4 t lam s)

lemma h_eq_sum (t lam : Fin (n + 1) → ℝ) (s : ℝ) :
    ∑ j, (lam j)⁻¹ / absW t j * |Real.cos (s - t j / 2)| = h t lam s :=
  sum_congr rfl fun j _ => by rw [mul_inv]; ring

lemma abs_ext4 (hlam : ∀ j, 0 < lam j) (s : ℝ) (j) : |ext4 t lam s j| = (lam j)⁻¹ := by
  rw [ext4, alt, abs_mul, abs_mul, abs_neg_one_pow, abs_sg, one_mul, one_mul,
    abs_of_pos (inv_pos.2 (hlam j))]

lemma V_ext4 (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ} (hs : IsMax t lam s) :
    V t (ext4 t lam s) = (h t lam s : ℂ) * exp (s * I) := by
  refine eq_of_re ?_ (by rw [ext4, re_V_alt, h_eq_sum])
  have := norm_V_le (M := 1) hlam ht zero_le_one (v := ext4 t lam s)
    (fun j => by rw [abs_ext4 hlam, mul_inv_cancel₀ (hlam j).ne']) hs
  rwa [one_mul] at this

/-- No cosine vanishes at a maximizer. -/
lemma cos_ne_zero (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ} (hs : IsMax t lam s) (m) :
    Real.cos (s - t m / 2) ≠ 0 := by
  intro h0
  set v := Function.update (ext4 t lam s) m (-ext4 t lam s m) with hv
  have hre : (exp (-(s : ℂ) * I) * V t v).re = h t lam s := by
    rw [← h_eq_sum, ← re_V_alt, re_V, re_V]
    refine sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j m with rfl | hj
    · rw [h0, mul_zero, mul_zero]
    · rw [hv, Function.update_of_ne hj]; rfl
  have hvn : ‖V t v‖ ≤ h t lam s := by
    have := norm_V_le (M := 1) hlam ht zero_le_one (v := v) (fun j => by
      have : |v j| = (lam j)⁻¹ := by
        rcases eq_or_ne j m with rfl | hj
        · rw [hv, Function.update_self, abs_neg, abs_ext4 hlam]
        · rw [hv, Function.update_of_ne hj, abs_ext4 hlam]
      rw [this, mul_inv_cancel₀ (hlam j).ne']) hs
    rwa [one_mul] at this
  have heq : V t v - V t (ext4 t lam s) = 0 := by
    rw [eq_of_re hvn hre, V_ext4 hlam ht hs, sub_self]
  rw [V, V, ← sum_sub_distrib, sum_eq_single m] at heq
  · rw [hv, Function.update_self, ← sub_mul, mul_eq_zero, or_iff_left (exp_ne_zero _),
      ← ofReal_sub, ofReal_eq_zero] at heq
    have h1 : (-1 : ℝ) ^ (n - m.val) * ext4 t lam s m / absW t m = 0 := by
      have e : (-1 : ℝ) ^ (n - m.val) * -ext4 t lam s m / absW t m
          = -((-1 : ℝ) ^ (n - m.val) * ext4 t lam s m / absW t m) := by ring
      rw [e] at heq; linarith
    have h2 : ext4 t lam s m ≠ 0 := by
      rw [← abs_ne_zero, abs_ext4 hlam]; exact inv_ne_zero (hlam m).ne'
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h2) (absW_pos ht m).ne' h1
  · intro j _ hj
    rw [hv, Function.update_of_ne hj, sub_self]
  · simp

lemma norm_L_ext4 (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ} (hs : IsMax t lam s) :
    ‖L t (ext4 t lam s)‖ = h t lam s := by
  rw [norm_L ht, V_ext4 hlam ht hs, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos (h_pos hlam ht hs)]

lemma eval_normQ_node (ht : IsSorted t) (b) (j) :
    ‖(normQ t b).eval (w t j)‖ = |b j| / ‖L t b‖ := by
  rw [normQ, eval_mul, eval_C, eval_Q_node ht, norm_mul, norm_mul, norm_inv,
    norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs, inv_mul_eq_div]

/-- Formula (4) is weighted-equioscillating with value `1 / R`. -/
theorem Pmin_value (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ} (hs : IsMax t lam s) (j) :
    lam j * ‖(Pmin t lam s).eval (w t j)‖ = (h t lam s)⁻¹ := by
  rw [Pmin, eval_normQ_node ht, abs_ext4 hlam, norm_L_ext4 hlam ht hs, ← mul_div_assoc,
    mul_inv_cancel₀ (hlam j).ne', one_div]

/-- Formula (4) omits exactly one gap, the one where the cosine changes sign. -/
theorem Pmin_omits (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ} (hs : IsMax t lam s)
    {i : Fin (n + 1)}
    (hi : ∀ j ≠ i, 0 < Real.cos (s - t j / 2) * Real.cos (s - nxt t j / 2)) :
    OmitsGap t i (Pmin t lam s) :=
  alt_omits ht (fun j => inv_pos.2 (hlam j)) (cos_ne_zero hlam ht hs) hi

theorem Pmin_exists_omits (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ}
    (hs : IsMax t lam s) : ∃ i, OmitsGap t i (Pmin t lam s) := by
  obtain ⟨i, hi⟩ := exists_omitted ht (cos_ne_zero hlam ht hs)
  exact ⟨i, Pmin_omits hlam ht hs hi⟩

/-- Every minimizer is given by formula (4). -/
theorem eq_Pmin_of_le (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ} (hs : IsMax t lam s)
    {P : ℂ[X]} (hP : IsAdm n P) (hM : ∀ j, lam j * ‖P.eval (w t j)‖ ≤ (h t lam s)⁻¹) :
    ∃ s', IsMax t lam s' ∧ P = Pmin t lam s' := by
  obtain ⟨b, hb, hab, hPb⟩ := admissible_data ht hP
  set R := h t lam s with hR
  have hR0 : 0 < R := h_pos hlam ht hs
  set s' := arg (V t b) with hs'
  have hsum : ∑ j, (-1) ^ (n - j.val) * b j / absW t j * Real.cos (s' - t j / 2) = 1 := by
    rw [← re_V, hs', re_arg, hb]
  have hbM : ∀ j, lam j * |b j| ≤ R⁻¹ := fun j => (hab j).symm ▸ hM j
  have hle := sum_le_h hlam ht hbM s'
  rw [hsum] at hle
  have hmax : IsMax t lam s' := by
    have h1 : R ≤ h t lam s' := by
      have := mul_le_mul_of_nonneg_left hle hR0.le
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hR0.ne', one_mul] at this
    exact fun x => (hs x).trans h1
  refine ⟨s', hmax, ?_⟩
  have hR' : h t lam s' = R := le_antisymm (hs _) (hmax _)
  have hc := cos_ne_zero hlam ht hmax
  have hbound : ∀ j, (-1) ^ (n - j.val) * b j / absW t j * Real.cos (s' - t j / 2)
      ≤ R⁻¹ * ((lam j * absW t j)⁻¹ * |Real.cos (s' - t j / 2)|) := by
    intro j
    have ha := absW_pos ht j
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos ha]
    have : |b j| ≤ R⁻¹ / lam j := by
      rw [le_div_iff₀ (hlam j), mul_comm]; exact hbM j
    calc |b j| / absW t j * |Real.cos (s' - t j / 2)|
        ≤ R⁻¹ / lam j / absW t j * |Real.cos (s' - t j / 2)| := by gcongr
      _ = _ := by rw [mul_inv]; ring
  have heq := (sum_eq_sum_iff_of_le fun j _ => hbound j).1 (by
    rw [hsum, ← mul_sum]
    change 1 = R⁻¹ * h t lam s'
    rw [hR', inv_mul_cancel₀ hR0.ne'])
  have hb' : b = fun j => R⁻¹ * ext4 t lam s' j := by
    funext j
    have h1 := heq j (mem_univ j)
    have ha := (absW_pos ht j).ne'
    have hl := (hlam j).ne'
    rw [← sg_mul_self] at h1
    have h2 : (-1) ^ (n - j.val) * b j = R⁻¹ * ((lam j)⁻¹ * sg (Real.cos (s' - t j / 2))) := by
      refine mul_right_cancel₀ (div_ne_zero (hc j) ha) ?_
      rw [mul_inv] at h1
      linear_combination h1
    rw [ext4, alt]
    linear_combination (-1) ^ (n - j.val) * h2 - b j * neg_one_pow_sq (n - j.val)
  rw [hPb, hb', Pmin]
  exact normQ_smul _ (inv_ne_zero hR0.ne')
where
  normQ_smul (c : ℝ) (hc : c ≠ 0) {b : Fin (n + 1) → ℝ} :
      normQ t (fun j => c * b j) = normQ t b := by
    have hQ : Q t (fun j => c * b j) = C (c : ℂ) * Q t b := by
      unfold Q
      rw [Lagrange.interpolate_apply, Lagrange.interpolate_apply, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← C_mul, ofReal_mul]; ring_nf
    rw [normQ, normQ, L, L, hQ, coeff_C_mul, mul_inv, C_mul, mul_mul_mul_comm, ← C_mul,
      inv_mul_cancel₀ (ofReal_ne_zero.2 hc), C_1, one_mul]

/-- Two minimizers with the same omitted gap coincide. -/
theorem Pmin_unique (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s s' : ℝ} (hs : IsMax t lam s)
    (hs' : IsMax t lam s') {i : Fin (n + 1)} (h1 : OmitsGap t i (Pmin t lam s))
    (h2 : OmitsGap t i (Pmin t lam s')) : Pmin t lam s = Pmin t lam s' := by
  have hc := cos_ne_zero hlam ht hs
  have hc' := cos_ne_zero hlam ht hs'
  have gap : ∀ {s : ℝ}, IsMax t lam s → OmitsGap t i (Pmin t lam s) →
      ∀ j ≠ i, 0 < Real.cos (s - t j / 2) * Real.cos (s - nxt t j / 2) := by
    intro s hs ho j hj
    obtain ⟨i', hi'⟩ := exists_omitted ht (cos_ne_zero hlam ht hs)
    have := (Pmin_omits hlam ht hs hi').unique ht ho
    exact hi' j (this ▸ hj)
  set e : Fin (n + 1) → ℝ := fun j =>
    sg (Real.cos (s - t j / 2)) * sg (Real.cos (s' - t j / 2)) with he
  have hsq : ∀ x, sg x * sg x = 1 := fun x => by unfold sg; split_ifs <;> norm_num
  have step : ∀ j : Fin (n + 1), j ≠ i → j ≠ Fin.last n → e (j + 1) = e j := by
    intro j hj hjl
    have key : ∀ {s : ℝ}, (∀ j, Real.cos (s - t j / 2) ≠ 0) →
        0 < Real.cos (s - t j / 2) * Real.cos (s - nxt t j / 2) →
        sg (Real.cos (s - t (j + 1) / 2)) = sg (Real.cos (s - t j / 2)) := by
      intro s hc hp
      rw [cos_nxt, ite_eq_right hjl, one_mul] at hp
      have h3 : sg (Real.cos (s - t j / 2)) * sg (Real.cos (s - t (j + 1) / 2)) = 1 := by
        rw [sg_mul_sg (hc _) (hc _), sg, ite_eq_left hp.le]
      linear_combination (-sg (Real.cos (s - t (j + 1) / 2)))
        * hsq (Real.cos (s - t j / 2)) + sg (Real.cos (s - t j / 2)) * h3
    simp only [he, key hc (gap hs h1 j hj), key hc' (gap hs' h2 j hj)]
  have wrap : Fin.last n ≠ i → e 0 = e (Fin.last n) := by
    intro hj
    have key : ∀ {s : ℝ}, (∀ j, Real.cos (s - t j / 2) ≠ 0) →
        0 < Real.cos (s - t (Fin.last n) / 2) * Real.cos (s - nxt t (Fin.last n) / 2) →
        sg (Real.cos (s - t 0 / 2)) = -sg (Real.cos (s - t (Fin.last n) / 2)) := by
      intro s hc hp
      rw [cos_nxt, ite_eq_left rfl, Fin.last_add_one] at hp
      have h3 : sg (Real.cos (s - t (Fin.last n) / 2)) * sg (-Real.cos (s - t 0 / 2)) = 1 := by
        rw [sg_mul_sg (hc _) (neg_ne_zero.2 (hc _)), sg, ite_eq_left (by linarith)]
      rw [sg_neg (hc 0)] at h3
      linear_combination (-sg (Real.cos (s - t 0 / 2)))
        * hsq (Real.cos (s - t (Fin.last n) / 2))
        - sg (Real.cos (s - t (Fin.last n) / 2)) * h3
    simp only [he, key hc (gap hs h1 _ hj), key hc' (gap hs' h2 _ hj), neg_mul_neg]
  have hsucc : ∀ (k : ℕ) (hk : k < n), (⟨k, by omega⟩ : Fin (n + 1)) + 1 = ⟨k + 1, by omega⟩ := by
    intro k hk
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simpa using hk))]
  have nl : ∀ (k : ℕ) (hk : k < n), (⟨k, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
    intro k hk h; rw [Fin.ext_iff] at h; simp at h; omega
  have low : ∀ (k : ℕ) (hk : k ≤ i.val), e ⟨k, by omega⟩ = e 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      rw [← hsucc k hkn, step _ (fun h => by rw [Fin.ext_iff] at h; simp at h; omega) (nl k hkn),
        ih (by omega)]
  have high : ∀ (d k : ℕ) (hk : k + d = n), i.val < k → e ⟨k, by omega⟩ = e (Fin.last n) := by
    intro d
    induction d with
    | zero =>
      intro k hk _
      congr 1; apply Fin.ext; simp; omega
    | succ d ih =>
      intro k hk hik
      have hkn : k < n := by omega
      rw [← step _ (fun h => by rw [Fin.ext_iff] at h; simp at h; omega) (nl k hkn), hsucc k hkn]
      exact ih (k + 1) (by omega) (by omega)
  have const : ∀ j, e j = e 0 := by
    intro j
    by_cases hj : j.val ≤ i.val
    · exact low j.val hj
    · have hji : i.val < j.val := by omega
      have hil : Fin.last n ≠ i := by
        intro h; rw [Fin.ext_iff] at h; simp at h; have := j.isLt; omega
      rw [wrap hil]
      exact high (n - j.val) j.val (by omega) hji
  have hpm : e 0 = 1 ∨ e 0 = -1 := by
    simp only [he, sg]; split_ifs <;> norm_num
  have hdata : ext4 t lam s = fun j => e 0 * ext4 t lam s' j := by
    funext j
    rw [← const j]
    simp only [ext4, alt, he]
    linear_combination (-((-1) ^ (n - j.val) * sg (Real.cos (s - t j / 2)) * (lam j)⁻¹))
      * hsq (Real.cos (s' - t j / 2))
  unfold Pmin
  rw [hdata]
  exact eq_Pmin_of_le.normQ_smul _ (by rcases hpm with h | h <;> rw [h] <;> norm_num)

/-- A polynomial is a weighted minimizer for the sampled maximum. -/
def IsMinimizer (t lam : Fin (n + 1) → ℝ) (P : ℂ[X]) : Prop :=
  IsAdm n P ∧ ∀ P', IsAdm n P' → ∀ M : ℝ, (∀ j, lam j * ‖P'.eval (w t j)‖ ≤ M) →
    ∀ j, lam j * ‖P.eval (w t j)‖ ≤ M

/-- **Theorem 2**: the weighted minimum for fixed distinct samples is `1 / max h`, it is
attained, every minimizer is given by formula (4), equioscillates at all samples and omits
exactly one gap, and there is at most one minimizer for each omitted gap. -/
theorem theorem_two (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ} (hs : IsMax t lam s) :
    0 < h t lam s ∧
    IsLeast {M : ℝ | ∃ P, IsAdm n P ∧ IsGreatest (Set.range fun j => lam j * ‖P.eval (w t j)‖) M}
      (h t lam s)⁻¹ ∧
    (∀ P, IsMinimizer t lam P ↔ ∃ s', IsMax t lam s' ∧ P = Pmin t lam s') ∧
    (∀ P, IsMinimizer t lam P →
      (∀ j, lam j * ‖P.eval (w t j)‖ = (h t lam s)⁻¹) ∧ ∃ i, OmitsGap t i P) ∧
    (∀ P P' i, IsMinimizer t lam P → IsMinimizer t lam P' → OmitsGap t i P → OmitsGap t i P' →
      P = P') := by
  have hR := h_pos hlam ht hs
  have hRs : ∀ s', IsMax t lam s' → h t lam s' = h t lam s := fun s' h' =>
    le_antisymm (hs _) (h' _)
  have hmem : ∀ s', IsMax t lam s' → IsAdm n (Pmin t lam s') := fun s' h' => by
    obtain ⟨i, hi⟩ := Pmin_exists_omits hlam ht h'
    exact hi.isAdm
  have hval : ∀ s', IsMax t lam s' → ∀ j, lam j * ‖(Pmin t lam s').eval (w t j)‖
      = (h t lam s)⁻¹ := fun s' h' j => by rw [Pmin_value hlam ht h', hRs s' h']
  have hlow : ∀ P, IsAdm n P → ∀ M : ℝ, (∀ j, lam j * ‖P.eval (w t j)‖ ≤ M) →
      (h t lam s)⁻¹ ≤ M := by
    intro P hP M hM
    have := lower_bound hlam ht hs hP hM
    rw [inv_eq_one_div, div_le_iff₀ hR]; exact this
  have hmin : ∀ P, IsMinimizer t lam P ↔ ∃ s', IsMax t lam s' ∧ P = Pmin t lam s' := by
    intro P
    constructor
    · rintro ⟨hP, hopt⟩
      exact eq_Pmin_of_le hlam ht hs hP
        (hopt _ (hmem s hs) _ fun j => (hval s hs j).le)
    · rintro ⟨s', h', rfl⟩
      exact ⟨hmem s' h', fun P' hP' M hM j => (hval s' h' j).le.trans (hlow P' hP' M hM)⟩
  refine ⟨hR, ⟨⟨_, hmem s hs, ?_⟩, ?_⟩, hmin, ?_, ?_⟩
  · refine ⟨⟨0, hval s hs 0⟩, ?_⟩
    rintro x ⟨j, rfl⟩
    exact (hval s hs j).le
  · rintro M ⟨P, hP, hg⟩
    exact hlow P hP M fun j => hg.2 ⟨j, rfl⟩
  · intro P hP
    obtain ⟨s', h', rfl⟩ := (hmin P).1 hP
    exact ⟨hval s' h', Pmin_exists_omits hlam ht h'⟩
  · intro P P' i hP hP' ho ho'
    obtain ⟨s1, h1, rfl⟩ := (hmin P).1 hP
    obtain ⟨s2, h2, rfl⟩ := (hmin P').1 hP'
    exact Pmin_unique hlam ht h1 h2 ho ho'

end ErdosPolynomialSampling
