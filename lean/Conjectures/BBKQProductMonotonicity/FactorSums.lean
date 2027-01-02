import Conjectures.BBKQProductMonotonicity.Phase
import Conjectures.BBKQProductMonotonicity.LocalDamping

/-!
# Sums over the factors

Exponential bounds for `(v / sinh v)²` and `v³ cosh v / sinh³ v`, and the resulting bounds for
sums over the arithmetic progression `v = (i + 5/2) σ`. They replace the integrals `𝓗` and `𝓖` of
the written proof.
-/

namespace BBKQProductMonotonicity

open Real Finset

theorem exp_le_cubic' {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.6) :
    exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 4 := by
  have h := exp_bound' hx (by linarith) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have : x ^ 4 ≤ 0.6 * x ^ 3 := by nlinarith [pow_nonneg hx 3]
  nlinarith [pow_nonneg hx 3]

theorem exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have := le_of_hasDerivAt (f := fun x => exp (-x)) (f' := fun x => -exp (-x))
    (g := fun x => 1 - x + 1 / 2 * x ^ (1 + 1)) (fun x => by
      simpa using (hasDerivAt_neg x).exp) (fun x => ((hasDerivAt_id x).const_sub 1).add
        (hasDerivAt_poly _ _ _)) (by simp) (fun x hx => by
      have := add_one_le_exp (-x)
      norm_num
      linarith) hx
  norm_num at this
  linarith

/-- `e^d ≥ 1 + d + d²/2 + d³/6` for all `d`. -/
theorem cubic_le_exp (d : ℝ) : 1 + d + d ^ 2 / 2 + d ^ 3 / 6 ≤ exp d := by
  rcases le_total 0 d with h | h
  · have := sum_le_exp_of_nonneg h 4
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  · have := le_of_hasDerivAt (g := fun x => exp (-x)) (g' := fun x => -exp (-x))
      (f := fun x => 1 - x + 1 / 2 * x ^ (1 + 1) + -1 / 6 * x ^ (2 + 1)) (fun x =>
        (((hasDerivAt_id x).const_sub 1).add (hasDerivAt_poly _ _ _)).add (hasDerivAt_poly _ _ _))
      (fun x => by simpa using (hasDerivAt_neg x).exp) (by simp) (fun x hx => by
        have := exp_neg_le_quad hx
        norm_num
        linarith) (neg_nonneg.2 h)
    norm_num at this
    linarith

theorem exp_pow_bounds (k : ℕ) : 2.7182818283 ^ k ≤ exp k ∧ exp k ≤ 2.7182818286 ^ k := by
  rw [← mul_one (k : ℝ), exp_nat_mul]
  exact ⟨pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le k,
    pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le k⟩

/-- `(v / sinh v)² ≤ 1.76 e^(-0.8 v)`. -/
theorem sq_div_sinh_sq_le {v : ℝ} (hv : 0 < v) :
    v ^ 2 / sinh v ^ 2 ≤ 1.76 * exp (-(0.8 * v)) := by
  have hS := sinh_pos_iff.2 hv
  rw [div_le_iff₀ (by positivity)]
  rcases le_total v 0.69 with h | h
  · have h1 : v ^ 2 ≤ sinh v ^ 2 := pow_le_pow_left₀ hv.le (self_le_sinh_iff.2 hv.le) 2
    have h2 : 1 ≤ 1.76 * exp (-(0.8 * v)) := by
      rw [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)]
      refine (exp_le_cubic' (by positivity) (by linarith)).trans ?_
      have h3 : 0.8 * v ≤ 0.552 := by linarith
      have h4 : (0.8 * v) ^ 2 ≤ 0.552 ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      have h5 : (0.8 * v) ^ 3 ≤ 0.552 ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
      norm_num at h4 h5 ⊢
      nlinarith
    nlinarith [sq_nonneg (sinh v)]
  · obtain ⟨d, rfl⟩ : ∃ d, v = 1.4 + d := ⟨v - 1.4, by ring⟩
    have e1 : exp (-(0.8 * (1.4 + d))) * sinh (1.4 + d) ^ 2 =
        (exp (1.2 * (1.4 + d)) - 2 * exp (-(0.8 * (1.4 + d))) + exp (-(2.8 * (1.4 + d)))) / 4 := by
      rw [sinh_eq, div_pow, sub_sq, ← exp_nat_mul, ← exp_nat_mul, mul_assoc (2 : ℝ), ← exp_add,
        ← mul_div_assoc, mul_add, mul_sub, ← exp_add, mul_left_comm, ← exp_add, ← exp_add]
      norm_num
      ring_nf
    have e2 : exp (1.2 * (1.4 + d)) = exp 1.68 * exp (1.2 * d) := by rw [← exp_add]; ring_nf
    have e3 : exp (-(0.8 * (1.4 + d))) = exp (-1.12) * exp (-(0.8 * d)) := by
      rw [← exp_add]; ring_nf
    have h1 : 5.36 ≤ exp 1.68 := by
      have := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.68 by norm_num) 9
      simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
      norm_num at this ⊢
      linarith
    have h2 : exp (-1.12) ≤ 0.327 := by
      have h3 : (3.06 : ℝ) ≤ exp 1.12 := by
        have := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.12 by norm_num) 7
        simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
        norm_num at this ⊢
        linarith
      rw [exp_neg]
      refine (inv_anti₀ (by norm_num) h3).trans (by norm_num)
    have h3 := cubic_le_exp (1.2 * d)
    have h4 : exp (-(0.8 * d)) ≤ 1 - 0.8 * d + 0.32 * d ^ 2 + 0.128 * |d| ^ 3 := by
      rcases le_total 0 d with hd | hd
      · have := exp_neg_le_quad (show 0 ≤ 0.8 * d by positivity)
        have h5 : 0 ≤ 0.128 * |d| ^ 3 := by positivity
        linarith
      · have := exp_le_cubic' (x := -(0.8 * d)) (by linarith) (by linarith)
        rw [abs_of_nonpos hd]
        linarith
    rw [mul_assoc, e1, e2, e3]
    have h6 : 5.36 * (1 + 1.2 * d + (1.2 * d) ^ 2 / 2 + (1.2 * d) ^ 3 / 6) ≤
        exp 1.68 * exp (1.2 * d) := by
      refine (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans ?_
      exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    have h7 : exp (-1.12) * exp (-(0.8 * d)) ≤
        0.327 * (1 - 0.8 * d + 0.32 * d ^ 2 + 0.128 * |d| ^ 3) :=
      mul_le_mul h2 h4 (exp_pos _).le (by norm_num)
    have h8 := exp_pos (-(2.8 * (1.4 + d)))
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd] at h7
      nlinarith [pow_nonneg hd 3, mul_nonneg hd (sq_nonneg (d - 1)), sq_nonneg d]
    · rw [abs_of_nonpos hd] at h7
      have hd' : 0 ≤ d + 0.71 := by linarith
      have h9 : 0.14 * (1 - 2.8 * (d + 0.7)) ≤ exp (-(2.8 * (1.4 + d))) := by
        have e4 : exp (-(2.8 * (1.4 + d))) = exp (-1.96) * exp (-(2.8 * (d + 0.7))) := by
          rw [← exp_add]; ring_nf
        have h10 : 0.14 ≤ exp (-1.96) := by
          have h11 : exp 1.96 ≤ 7.14 := by
            have h12 : exp 1.96 = exp 2 * exp (-0.04) := by rw [← exp_add]; norm_num
            have h13 := (exp_pow_bounds 2).2
            have h14 := exp_neg_le_quad (show (0 : ℝ) ≤ 0.04 by norm_num)
            have h15 := exp_pos (-0.04 : ℝ)
            rw [h12]
            norm_num at h13 h14 h15 ⊢
            nlinarith
          rw [exp_neg]
          exact le_trans (by norm_num) (inv_anti₀ (exp_pos _) h11)
        have h16 := add_one_le_exp (-(2.8 * (d + 0.7)))
        rw [e4]
        exact (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)).trans
          (mul_le_mul_of_nonneg_right h10 (exp_pos _).le)
      have h17 : 0 ≤ d ^ 2 * (d + 0.71) := mul_nonneg (sq_nonneg d) hd'
      nlinarith [sq_nonneg (d + 0.5), mul_nonneg hd' (sq_nonneg (d + 0.5))]

/-- `v³ cosh v / sinh³ v ≤ 2 e^(-v/2)`. -/
theorem gthree_le_exp {v : ℝ} (hv : 0 < v) : gthree v ≤ 2 * exp (-(0.5 * v)) := by
  have hS := sinh_pos_iff.2 hv
  rcases le_total v 1.38 with h | h
  · refine (gthree_le_one hv).trans ?_
    rw [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)]
    have h1 : exp (0.5 * v) ≤ exp 0.69 := exp_le_exp.2 (by linarith)
    have h2 := log_two_gt_d9
    have h3 : exp 0.69 ≤ exp (log 2) := exp_le_exp.2 (by linarith)
    rw [exp_log two_pos] at h3
    linarith
  · have hC : cosh v ≤ 1.136 * sinh v := by
      have h1 : 15.75 ≤ exp (2 * v) := by
        refine le_trans ?_ (exp_le_exp.2 (show (2.76 : ℝ) ≤ 2 * v by linarith))
        have := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2.76 by norm_num) 10
        simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
        norm_num at this ⊢
        linarith
      have h3 : exp (2 * v) = exp v * exp v := by rw [← exp_add]; ring_nf
      have h4 : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
      rw [cosh_eq, sinh_eq]
      have h5 : 15.75 * exp (-v) ≤ exp v := by
        have := mul_le_mul_of_nonneg_right h1 (exp_pos (-v)).le
        rw [h3, mul_assoc, h4, mul_one] at this
        exact this
      have := exp_pos (-v)
      linarith
    rw [gthree, div_le_iff₀ (pow_pos hS 3)]
    have h1 : v ^ 3 * cosh v ≤ 1.136 * v ^ 3 * sinh v := by
      nlinarith [mul_le_mul_of_nonneg_left hC (pow_nonneg hv.le 3)]
    refine h1.trans ?_
    have h2 : 1.136 * v ^ 3 ≤ 2 * exp (-(0.5 * v)) * sinh v ^ 2 := by
      obtain ⟨d, rfl⟩ : ∃ d, v = 2 + d := ⟨v - 2, by ring⟩
      have e1 : exp (-(0.5 * (2 + d))) * sinh (2 + d) ^ 2 =
          (exp (1.5 * (2 + d)) - 2 * exp (-(0.5 * (2 + d))) + exp (-(2.5 * (2 + d)))) / 4 := by
        rw [sinh_eq, div_pow, sub_sq, ← exp_nat_mul, ← exp_nat_mul, mul_assoc (2 : ℝ), ← exp_add,
          ← mul_div_assoc, mul_add, mul_sub, ← exp_add, mul_left_comm, ← exp_add, ← exp_add]
        norm_num
        ring_nf
      have e2 : exp (1.5 * (2 + d)) = exp 3 * exp (1.5 * d) := by rw [← exp_add]; ring_nf
      have h3 : 20.08 ≤ exp 3 := by
        have := (exp_pow_bounds 3).1
        norm_num at this ⊢
        linarith
      have h4 : exp (-(0.5 * (2 + d))) ≤ 0.51 := by
        rw [exp_neg]
        have h5 : 1.97 ≤ exp (0.5 * (2 + d)) := by
          refine le_trans ?_ (exp_le_exp.2 (show (0.69 : ℝ) ≤ 0.5 * (2 + d) by linarith))
          have := cubic_le_exp 0.69
          norm_num at this ⊢
          linarith
        refine (inv_anti₀ (by norm_num) h5).trans (by norm_num)
      have h5 := cubic_le_exp (1.5 * d)
      have h6 : 20.08 * (1 + 1.5 * d + (1.5 * d) ^ 2 / 2 + (1.5 * d) ^ 3 / 6) ≤
          exp 3 * exp (1.5 * d) := by
        refine (mul_le_mul_of_nonneg_left h5 (by norm_num)).trans ?_
        exact mul_le_mul_of_nonneg_right h3 (exp_pos _).le
      have h7 := exp_pos (-(2.5 * (2 + d)))
      rw [mul_assoc, e1, e2]
      have hd' : 0 ≤ d + 0.62 := by linarith
      nlinarith [mul_nonneg hd' (sq_nonneg d), sq_nonneg (d + 0.3)]
    calc _ ≤ 2 * exp (-(0.5 * v)) * sinh v ^ 2 * sinh v := mul_le_mul_of_nonneg_right h2 hS.le
      _ = _ := by ring

/-! ### Sums over the arithmetic progression -/

/-- The numbers `z = x / 2` for `x ∈ X = {5, 7, …, 2 A + 3}`. -/
noncomputable def zz (i : ℕ) : ℝ := i + 5 / 2

theorem zz_pos (i : ℕ) : 0 < zz i := by rw [zz]; positivity

/-- `∑ e^(-c z σ) ≤ 1 / (c σ)`. -/
theorem sum_exp_zz_le (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑ i ∈ range A, exp (-(c * zz i)) ≤ 1 / c := by
  have hq : exp (-c) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.2 (by linarith)
  have h1 : ∀ i ∈ range A, exp (-(c * zz i)) = exp (-(c * (5 / 2))) * exp (-c) ^ i := fun i _ => by
    rw [← exp_nat_mul, ← exp_add, zz]
    ring_nf
  rw [sum_congr rfl h1, ← mul_sum]
  have h2 : ∑ i ∈ range A, exp (-c) ^ i ≤ 1 / (1 - exp (-c)) := by
    rw [geom_sum_eq hq.ne, ← neg_div_neg_eq]
    refine div_le_div_of_nonneg_right ?_ (by linarith) |>.trans (le_of_eq (by rw [neg_sub]))
    have := pow_pos (exp_pos (-c)) A
    linarith
  have h3 : exp (-(c * (5 / 2))) ≤ exp (-c) := exp_le_exp.2 (by linarith)
  have h4 := add_one_le_exp c
  have h5 : exp (-c) * exp c = 1 := by rw [← exp_add]; simp
  have h6 := exp_pos (-c)
  calc _ ≤ exp (-c) * (1 / (1 - exp (-c))) :=
        mul_le_mul h3 h2 (sum_nonneg fun _ _ => by positivity) h6.le
    _ ≤ 1 / c := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) hc]
        nlinarith

/-- The part of a geometric sum beyond `X`. -/
theorem sum_exp_tail_le (A : ℕ) {σ X : ℝ} (hσ : 0 < σ) : ∀ v : ℝ,
    ∑ i ∈ range A, (if X ≤ v + i * σ then exp (-(2 * (v + i * σ))) else 0) ≤
      exp (-(2 * max X v)) / (1 - exp (-(2 * σ))) := by
  have hq : exp (-(2 * σ)) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.2 (by linarith)
  have hq' : 0 < 1 - exp (-(2 * σ)) := by linarith
  induction A with
  | zero => intro v; simp only [range_zero, sum_empty]; positivity
  | succ A ih =>
    intro v
    rw [sum_range_succ']
    have h1 : ∑ i ∈ range A, (if X ≤ v + ((i + 1 : ℕ) : ℝ) * σ then
        exp (-(2 * (v + ((i + 1 : ℕ) : ℝ) * σ))) else 0) =
        ∑ i ∈ range A, (if X ≤ (v + σ) + i * σ then exp (-(2 * ((v + σ) + i * σ))) else 0) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show v + ((i + 1 : ℕ) : ℝ) * σ = (v + σ) + i * σ by push_cast; ring]
    rw [h1]
    refine (add_le_add_left (ih (v + σ)) _).trans ?_
    rw [Nat.cast_zero, zero_mul, add_zero]
    split_ifs with h
    · rw [max_eq_right (by linarith), max_eq_right h, ← sub_nonneg]
      have : exp (-(2 * (v + σ))) = exp (-(2 * v)) * exp (-(2 * σ)) := by rw [← exp_add]; ring_nf
      rw [this]
      refine le_of_eq ?_
      field_simp
      ring
    · rw [add_zero]
      refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) hq'.le
      have := le_max_left X (v + σ)
      rw [max_eq_left (not_le.1 h).le]
      linarith

end BBKQProductMonotonicity
