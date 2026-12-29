import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The zeta function slightly to the left of the line `Re s = 1`

The entire function `(s - 1) ζ(s)` is written as `s + ∑ (term)`, where each term is bounded in two
ways. Interpolating between the two bounds gives `‖(s - 1) ζ(s) - s‖ ≤ K ‖s - 1‖ ‖s‖^θ` for
`Re s ≥ 1 - θ / 2`.
-/

open Filter Topology MeasureTheory

namespace ErdosTuranConjugacyClassOrders

/-- The summands in the expansion of `(s - 1) ζ(s)`. -/
noncomputable def zetaTerm (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * ((n + 2 : ℝ) : ℂ) ^ (-s) + ((n + 2 : ℝ) : ℂ) ^ (1 - s) - ((n + 1 : ℝ) : ℂ) ^ (1 - s)

/-- The function `(s - 1) ζ(s)`, for `Re s > 0`. -/
noncomputable def zetaE (s : ℂ) : ℂ := s + ∑' n : ℕ, zetaTerm n s

lemma zetaTerm_eq (n : ℕ) {s : ℂ} (hs : s ≠ 1) :
    zetaTerm n s = (s - 1) *
      ∫ x in (n + 1 : ℝ)..(n + 2), (((n + 2 : ℝ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (n + 1 : ℝ) (n + 2) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    have := h.1
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have h1 : -s ≠ -1 := fun h => hs (neg_injective h)
  have h2 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  have h3 : -s + 1 ≠ 0 := fun h => h2 (by linear_combination -h)
  rw [intervalIntegral.integral_sub (by simp)
    (intervalIntegral.intervalIntegrable_cpow (Or.inr h0)), integral_cpow (Or.inr ⟨h1, h0⟩),
    intervalIntegral.integral_const, zetaTerm]
  have h4 : (n + 2 : ℝ) - (n + 1) = 1 := by ring
  rw [h4, one_smul, show (1 : ℂ) - s = -s + 1 by ring]
  field_simp
  ring

lemma cpow_diff_le {s : ℂ} (hs : 0 < s.re) {a x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc a (a + 1)) :
    ‖((a + 1 : ℝ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have hd : ∀ t ∈ Set.Icc a (a + 1), HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-s))
      (-s * (t : ℂ) ^ (-s - 1)) (Set.Icc a (a + 1)) t := fun t ht => by
    refine (hasDerivAt_ofReal_cpow_const (ha.trans_le ht.1).ne' fun h => ?_).hasDerivWithinAt
    have := congrArg Complex.re h
    simp at this
    linarith
  have hb : ∀ t ∈ Set.Icc a (a + 1), ‖-s * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) :=
    fun t ht => by
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le ht.1)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      exact Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)
  refine ((convex_Icc a (a + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hx
    ⟨by linarith, le_rfl⟩).trans ?_
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2]

lemma cpow_diff_le' {s : ℂ} (hs : 0 < s.re) {a x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc a (a + 1)) :
    ‖((a + 1 : ℝ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ 2 * a ^ (-s.re) := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
    Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1), Complex.neg_re, two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith))
    (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith))

lemma interp {w A B θ : ℝ} (hw : 0 ≤ w) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hA : w ≤ A) (hB : w ≤ B) :
    w ≤ A ^ (1 - θ) * B ^ θ := by
  rcases hw.eq_or_lt with rfl | hw
  · positivity
  calc w = w ^ (1 - θ) * w ^ θ := by rw [← Real.rpow_add hw]; simp
    _ ≤ _ := by
      have hA' : 0 ≤ A := hw.le.trans hA
      gcongr

lemma zetaTerm_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (n : ℕ) {s : ℂ} (hs : 1 - θ / 2 ≤ s.re) :
    ‖zetaTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ ^ θ * (2 * (n + 1 : ℝ) ^ (-(1 + θ / 2))) := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp [zetaTerm]
  have ha : (0 : ℝ) < n + 1 := by positivity
  have hre : 0 < s.re := by linarith
  rw [zetaTerm_eq n hs1, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have key : ∀ x ∈ Set.uIoc (n + 1 : ℝ) (n + 2),
      ‖((n + 2 : ℝ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤
        ‖s‖ ^ θ * (2 * (n + 1 : ℝ) ^ (-(1 + θ / 2))) := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hx' : x ∈ Set.Icc (n + 1 : ℝ) (n + 1 + 1) := ⟨hx.1.le, by linarith [hx.2]⟩
    have e : (n + 2 : ℝ) = n + 1 + 1 := by ring
    rw [e]
    refine (interp (norm_nonneg _) h0.le h1 (cpow_diff_le' hre ha hx')
      (cpow_diff_le hre ha hx')).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le]
    have h2 : (2 : ℝ) ^ (1 - θ) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one 2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (n + 1 : ℝ) ^ (-s.re * (1 - θ)) * (n + 1 : ℝ) ^ ((-s.re - 1) * θ) ≤
        (n + 1 : ℝ) ^ (-(1 + θ / 2)) := by
      rw [← Real.rpow_add ha]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [n.cast_nonneg (α := ℝ)]) (by nlinarith)
    calc 2 ^ (1 - θ) * (n + 1 : ℝ) ^ (-s.re * (1 - θ)) *
          (‖s‖ ^ θ * (n + 1 : ℝ) ^ ((-s.re - 1) * θ))
        = ‖s‖ ^ θ * (2 ^ (1 - θ) *
          ((n + 1 : ℝ) ^ (-s.re * (1 - θ)) * (n + 1 : ℝ) ^ ((-s.re - 1) * θ))) := by ring
      _ ≤ _ := by gcongr
  refine (intervalIntegral.norm_integral_le_of_norm_le_const key).trans (le_of_eq ?_)
  rw [show (n + 2 : ℝ) - (n + 1) = 1 by ring, abs_one, mul_one]

lemma summable_bound {θ : ℝ} (h0 : 0 < θ) :
    Summable fun n : ℕ => 2 * (n + 1 : ℝ) ^ (-(1 + θ / 2)) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -(1 + θ / 2) < -1))
  exact (by simpa using this : Summable fun n : ℕ => (n + 1 : ℝ) ^ (-(1 + θ / 2))).mul_left 2

lemma zetaTerm_diff (n : ℕ) : Differentiable ℂ (zetaTerm n) := by
  have h1 : ((n + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h2 : ((n + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  intro s
  unfold zetaTerm
  refine DifferentiableAt.sub (DifferentiableAt.add (DifferentiableAt.mul (by fun_prop) ?_) ?_) ?_
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl h2)
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl h2)
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl h1)

lemma zetaE_differentiableAt {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ zetaE s := by
  let U : Set ℂ := {w | 1 / 2 < w.re} ∩ Metric.ball 0 (‖s‖ + 1)
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have h : DifferentiableOn ℂ (fun w => ∑' n, zetaTerm n w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_bound (θ := 1) one_pos).mul_left ((‖s‖ + 1 + 1) * (‖s‖ + 1)))
      (fun n => (zetaTerm_diff n).differentiableOn) hU fun n w hw => ?_
    have h1 : ‖w‖ < ‖s‖ + 1 := mem_ball_zero_iff.1 hw.2
    refine (zetaTerm_le one_pos le_rfl n (by have : 1 / 2 < w.re := hw.1; linarith)).trans ?_
    have h2 : ‖w - 1‖ ≤ ‖s‖ + 1 + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    rw [Real.rpow_one]
    gcongr
  exact differentiableAt_id.add
    (h.differentiableAt (hU.mem_nhds ⟨hs, mem_ball_zero_iff.2 (by linarith)⟩))

/-- Growth of `(s - 1) ζ(s)` slightly to the left of the line `Re s = 1`. -/
lemma zetaE_growth {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) : ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ,
    1 - θ / 2 ≤ s.re → ‖zetaE s - s‖ ≤ K * (‖s - 1‖ * ‖s‖ ^ θ) := by
  have hS := summable_bound h0
  refine ⟨∑' n : ℕ, 2 * (n + 1 : ℝ) ^ (-(1 + θ / 2)),
    hS.tsum_pos (fun n => by positivity) 0 (by positivity), fun s hs => ?_⟩
  rw [zetaE, add_sub_cancel_left, mul_comm]
  exact tsum_of_norm_bounded (hS.hasSum.mul_left _) fun n => zetaTerm_le h0 h1 n hs

lemma tendsto_cpow_zero {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine h.congr fun n => ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

/-- `zetaE s = (s - 1) ζ(s)` for `Re s > 1`. -/
lemma zetaE_eq {s : ℂ} (hs : 1 < s.re) : zetaE s = (s - 1) * riemannZeta s := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsum : Summable fun n : ℕ => 1 / (n + 1 : ℂ) ^ s := by
    have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
    simpa using this
  have h1 : HasSum (fun n : ℕ => ((n + 2 : ℝ) : ℂ) ^ (-s)) (riemannZeta s - 1) := by
    have h2 := hsum.hasSum
    rw [← hz, ← hasSum_nat_add_iff' 1] at h2
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Complex.one_cpow, div_one] at h2
    refine h2.congr_fun ?_
    intro n
    rw [Complex.cpow_neg, one_div]
    rw [show ((n + 2 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
  have h3 : HasSum (fun n : ℕ => ((n + 2 : ℝ) : ℂ) ^ (1 - s) - ((n + 1 : ℝ) : ℂ) ^ (1 - s)) (-1) := by
    have hsm : Summable fun n : ℕ =>
        ((n + 2 : ℝ) : ℂ) ^ (1 - s) - ((n + 1 : ℝ) : ℂ) ^ (1 - s) := by
      have h4 : Summable fun n => zetaTerm n s :=
        Summable.of_norm_bounded ((summable_bound one_pos).mul_left _)
          fun n => zetaTerm_le one_pos le_rfl n (by linarith)
      refine (h4.sub (h1.summable.mul_left (s - 1))).congr fun n => ?_
      rw [zetaTerm]; ring
    rw [hsm.hasSum_iff_tendsto_nat]
    have h5 : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        (((n + 2 : ℝ) : ℂ) ^ (1 - s) - ((n + 1 : ℝ) : ℂ) ^ (1 - s)) =
        ((N + 1 : ℝ) : ℂ) ^ (1 - s) - 1 := fun N => by
      have := Finset.sum_range_sub (fun n : ℕ => ((n + 1 : ℝ) : ℂ) ^ (1 - s)) N
      simp only [Nat.cast_zero, zero_add, Complex.ofReal_one, Complex.one_cpow] at this
      rw [← this]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show (n + 2 : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    simp_rw [h5]
    simpa using (tendsto_cpow_zero hs).sub_const 1
  have h6 := ((h1.mul_left (s - 1)).add h3).tsum_eq
  rw [zetaE, show (fun n => zetaTerm n s) = fun n : ℕ => (s - 1) * ((n + 2 : ℝ) : ℂ) ^ (-s) +
    (((n + 2 : ℝ) : ℂ) ^ (1 - s) - ((n + 1 : ℝ) : ℂ) ^ (1 - s)) from
    funext fun n => by rw [zetaTerm]; ring, h6]
  ring

end ErdosTuranConjugacyClassOrders
