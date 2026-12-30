import Conjectures.LyonGammaMedian.Defs
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The positive series for the incomplete gamma function (DLMF 8.11.4)
-/

namespace LyonGammaMedian

open Real Set Filter Topology MeasureTheory intervalIntegral Finset

/-- `x^n / (a+1)_n`. -/
noncomputable def term (a x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => term a x n * (x / (a + n + 1))

lemma term_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : ∀ n, 0 ≤ term a x n
  | 0 => zero_le_one
  | n + 1 => mul_nonneg (term_nonneg ha hx n) (div_nonneg hx (by positivity))

lemma term_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : ∀ n, term a x n ≤ x ^ n / n.factorial
  | 0 => by simp [term]
  | n + 1 => by
    have ih := term_le ha hx n
    have h : x / (a + n + 1) ≤ x / (n + 1) :=
      div_le_div_of_nonneg_left hx (by positivity) (by linarith)
    have e : x ^ (n + 1) / ((n + 1).factorial : ℝ) = x ^ n / n.factorial * (x / (n + 1)) := by
      rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
    rw [e]
    exact mul_le_mul ih h (div_nonneg hx (by positivity)) (by positivity)

lemma summable_term {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : Summable (term a x) :=
  Summable.of_nonneg_of_le (term_nonneg ha hx) (term_le ha hx) (summable_pow_div_factorial x)

lemma integral_ker_step {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, ker b t) = (x ^ b * exp (-x) + ∫ t in (0:ℝ)..x, ker (b + 1) t) / b := by
  have hd : ∀ t ∈ Ioo (0:ℝ) x, HasDerivAt (fun t => t ^ b * exp (-t))
      (b * ker b t - ker (b + 1) t) t := by
    intro t ht
    have := (hasDerivAt_rpow_const (p := b) (Or.inl ht.1.ne')).mul (hasDerivAt_neg t).exp
    refine this.congr_deriv ?_
    unfold ker
    rw [add_sub_cancel_right]; ring
  have c : ContinuousOn (fun t => t ^ b * exp (-t)) (Icc 0 x) :=
    ((continuous_id.rpow_const (fun _ => Or.inr hb.le)).mul (by fun_prop)).continuousOn
  have i1 := (ker_intervalIntegrable hb le_rfl hx).const_mul b
  have i2 := ker_intervalIntegrable (show 0 < b + 1 by linarith) le_rfl hx
  have := integral_eq_sub_of_hasDerivAt_of_le hx c hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    zero_rpow hb.ne', zero_mul, sub_zero] at this
  rw [eq_div_iff hb.ne']
  linarith

lemma integral_ker_expand {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (N : ℕ) :
    (∫ t in (0:ℝ)..x, ker a t) = x ^ a * exp (-x) / a * (∑ n ∈ range N, term a x n)
      + term a x N * (a + N) / (a * x ^ N) * ∫ t in (0:ℝ)..x, ker (a + N) t := by
  induction N with
  | zero => simp [term, ha.ne']
  | succ N ih =>
    have hb : 0 < a + N := by positivity
    have e : a + ((N + 1 : ℕ) : ℝ) = a + N + 1 := by push_cast; ring
    have coeff : term a x (N + 1) * (a + N + 1) / (a * x ^ (N + 1))
        = term a x N / (a * x ^ N) := by
      have h1 : a + (N:ℝ) + 1 ≠ 0 := by positivity
      rw [term, pow_succ]; have := hx.ne'; have := ha.ne'; field_simp
    rw [ih, sum_range_succ, integral_ker_step hb hx.le, rpow_add_natCast hx.ne', e, coeff]
    have := hb.ne'; have := hx.ne'; have := ha.ne'
    field_simp
    ring

/-- `∫₀ˣ t^{a-1} e^{-t} dt = x^a e^{-x} / a · ∑ x^n/(a+1)_n`. -/
theorem integral_ker_series {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (∫ t in (0:ℝ)..x, ker a t) = x ^ a * exp (-x) / a * ∑' n, term a x n := by
  have s := summable_term ha.le hx.le
  set R : ℕ → ℝ := fun N => term a x N * (a + N) / (a * x ^ N) *
    ∫ t in (0:ℝ)..x, ker (a + N) t with hR
  have R0 : Tendsto R atTop (𝓝 0) := by
    have up : Tendsto (fun N => term a x N * (x ^ a / a)) atTop (𝓝 (0 * (x ^ a / a))) :=
      s.tendsto_atTop_zero.mul_const _
    rw [zero_mul] at up
    have bnd : ∀ N : ℕ, 0 ≤ R N ∧ R N ≤ term a x N * (x ^ a / a) := by
      intro N
      have hb : 0 < a + N := by positivity
      have I0 : 0 ≤ ∫ t in (0:ℝ)..x, ker (a + N) t := by
        rw [intervalIntegral.integral_of_le hx.le]
        exact setIntegral_nonneg measurableSet_Ioc (fun t ht => (ker_pos ht.1).le)
      have I1 : (∫ t in (0:ℝ)..x, ker (a + N) t) ≤ x ^ (a + N) / (a + N) := by
        have h1 : (∫ t in (0:ℝ)..x, ker (a + N) t) ≤ ∫ t in (0:ℝ)..x, t ^ (a + N - 1) := by
          refine integral_mono_on_of_le_Ioo hx.le (ker_intervalIntegrable hb le_rfl hx.le)
            (intervalIntegrable_rpow' (by linarith)) (fun t ht => ?_)
          unfold ker
          exact mul_le_of_le_one_right (rpow_nonneg ht.1.le _)
            (exp_le_one_iff.2 (by linarith [ht.1]))
        rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, zero_rpow hb.ne', sub_zero] at h1
        exact h1
      have c0 : 0 ≤ term a x N * (a + N) / (a * x ^ N) :=
        div_nonneg (mul_nonneg (term_nonneg ha.le hx.le N) hb.le)
          (mul_nonneg ha.le (pow_nonneg hx.le _))
      refine ⟨mul_nonneg c0 I0, (mul_le_mul_of_nonneg_left I1 c0).trans (le_of_eq ?_)⟩
      rw [rpow_add_natCast hx.ne']
      have := hb.ne'; have := hx.ne'; have := ha.ne'; field_simp
    exact squeeze_zero (fun N => (bnd N).1) (fun N => (bnd N).2) up
  have lim := (s.hasSum.tendsto_sum_nat.const_mul (x ^ a * exp (-x) / a)).add R0
  rw [add_zero] at lim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (integral_ker_expand ha hx)) lim

/-- DLMF 8.11.4. -/
theorem P_series {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    P a x = x ^ a * exp (-x) / Gamma (1 + a) * ∑' n, term a x n := by
  unfold P
  rw [integral_ker_series ha hx, add_comm 1 a, Gamma_add_one ha.ne']
  have := ha.ne'; have := (Gamma_pos_of_pos ha).ne'
  field_simp

lemma term_tail_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (M : ℕ) :
    ∀ k, term a x (M + k) ≤ term a x M * (x / (a + M + 1)) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := term_tail_le ha hx M k
    rw [← add_assoc, term, pow_succ, ← mul_assoc]
    refine mul_le_mul ih ?_ (div_nonneg hx (by positivity))
      (mul_nonneg (term_nonneg ha hx M) (pow_nonneg (div_nonneg hx (by positivity)) _))
    refine div_le_div_of_nonneg_left hx (by positivity) ?_
    push_cast; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith

lemma tsum_term_bounds {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (M : ℕ) (hr : x < a + M + 1) :
    ∑ n ∈ range M, term a x n ≤ ∑' n, term a x n ∧
    ∑' n, term a x n ≤ ∑ n ∈ range M, term a x n + term a x M / (1 - x / (a + M + 1)) := by
  have s := summable_term ha hx
  have r0 : 0 ≤ x / (a + M + 1) := div_nonneg hx (by positivity)
  have r1 : x / (a + M + 1) < 1 := by rw [div_lt_one (by positivity)]; exact hr
  refine ⟨s.sum_le_tsum _ (fun n _ => term_nonneg ha hx n), ?_⟩
  rw [← s.sum_add_tsum_nat_add M]
  refine add_le_add le_rfl ?_
  have g := (summable_geometric_of_lt_one r0 r1).mul_left (term a x M)
  rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one r0 r1, ← tsum_mul_left]
  refine ((summable_nat_add_iff M).2 s).tsum_le_tsum (fun k => ?_) g
  rw [add_comm]; exact term_tail_le ha hx M k

end LyonGammaMedian
