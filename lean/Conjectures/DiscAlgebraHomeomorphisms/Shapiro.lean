import Conjectures.DiscAlgebraHomeomorphisms.Agreement
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Shapiro's function is not in `Ã`

Curves in `Ã` have nonnegative winding numbers.  The function `L` is the complex conjugate of a disc
algebra function `G` on the circle.  The curve `G` has dimension at most `4/3`, so it misses some
value `w` that `G` takes in the disc.  The curve `L` then has a negative winding number about the
conjugate of `w`.
-/

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal NNReal Polynomial

namespace DiscAlgebraHomeomorphisms

/-- The point of the circle with angle `t`, as a complex number. -/
local notation "𝐞" t => Complex.exp ((t : ℝ) * Complex.I)

theorem hasWinding_e : HasWinding (fun t => 𝐞 t) 1 := by
  have := HasWinding.of_angle (ψ := fun t => t) continuous_id (n := 1) (by simp)
  exact this

/-- The winding number of the circle about a point inside. -/
theorem hasWinding_e_sub_of_lt {a : ℂ} (ha : ‖a‖ < 1) : HasWinding (fun t => (𝐞 t) - a) 1 :=
  hasWinding_e.of_norm_sub_lt (by fun_prop) e_add_two_pi (by fun_prop)
    (fun t => by simp only [e_add_two_pi]) fun t => by
      rw [norm_e, sub_sub_cancel_left, norm_neg]; exact ha

/-- The winding number of the circle about a point outside. -/
theorem hasWinding_e_sub_of_gt {a : ℂ} (ha : 1 < ‖a‖) : HasWinding (fun t => (𝐞 t) - a) 0 := by
  have h0 : -a ≠ 0 := neg_ne_zero.2 (norm_pos_iff.1 (by linarith))
  exact (HasWinding.const h0).of_norm_sub_lt continuous_const (fun _ => rfl) (by fun_prop)
    (fun t => by simp only [e_add_two_pi]) fun t => by
      rw [sub_neg_eq_add, sub_add_cancel, norm_e, norm_neg]; exact ha

theorem hasWinding_prod (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ ≠ 1) :
    ∃ n : ℤ, 0 ≤ n ∧ HasWinding (fun t => (s.map fun a => (𝐞 t) - a).prod) n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, (HasWinding.const one_ne_zero).congr fun t => by simp⟩
  | cons a s ih =>
    obtain ⟨n, hn, h⟩ := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have ha := hs a (Multiset.mem_cons_self a s)
    obtain ⟨m, hm, h'⟩ : ∃ m : ℤ, 0 ≤ m ∧ HasWinding (fun t => (𝐞 t) - a) m := by
      rcases lt_or_gt_of_ne ha with h | h
      · exact ⟨1, by norm_num, hasWinding_e_sub_of_lt h⟩
      · exact ⟨0, le_rfl, hasWinding_e_sub_of_gt h⟩
    exact ⟨m + n, by omega, (h'.mul h).congr fun t => by simp⟩

theorem hasWinding_polynomial {P : ℂ[X]} (h : ∀ z : ℂ, ‖z‖ = 1 → P.eval z ≠ 0) :
    ∃ n : ℤ, 0 ≤ n ∧ HasWinding (fun t => P.eval (𝐞 t)) n := by
  have hP : P ≠ 0 := by rintro rfl; exact h 1 (by simp) (by simp)
  obtain ⟨n, hn, hw⟩ := hasWinding_prod P.roots fun a ha h1 =>
    h a h1 (Polynomial.isRoot_of_mem_roots ha)
  refine ⟨0 + n, by omega,
    ((HasWinding.const (Polynomial.leadingCoeff_ne_zero.2 hP)).mul hw).congr fun t => ?_⟩
  exact (IsAlgClosed.splits P).eval_eq_prod_roots _

/-- Polynomials approximate a disc algebra function uniformly on the circle. -/
theorem exists_polynomial_near {f : ℂ → ℂ} (hf : InDiscAlgebra f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z - f z‖ < ε := by
  have hu := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  obtain ⟨ρ, hρ0, hρ1, hρδ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 - ρ < δ := by
    refine ⟨max (1 / 2) (1 - δ / 2), by positivity, max_lt (by norm_num) (by linarith), ?_⟩
    have := le_max_right (1 / 2) (1 - δ / 2); linarith
  obtain ⟨ρ', hρρ', hρ'1⟩ := exists_between hρ1
  lift ρ' to ℝ≥0 using by linarith
  have hps : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 (1 : ℝ≥0)) 0 (1 : ℝ≥0) :=
    DiffContOnCl.hasFPowerSeriesOnBall (R := 1) (by exact hf) one_pos
  have hunif := hps.tendstoUniformlyOn (r' := ρ') (by exact_mod_cast hρ'1)
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.1 hunif) (ε / 2) (half_pos hε)).exists
  refine ⟨∑ k ∈ Finset.range n, Polynomial.monomial k
    ((cauchyPowerSeries f 0 (1 : ℝ≥0)).coeff k * (ρ : ℂ) ^ k), fun z hz => ?_⟩
  have hρz : ‖(ρ : ℂ) * z‖ = ρ := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have h1 := hn (ρ * z) (by rw [mem_ball_zero_iff, hρz]; exact hρρ')
  have h2 := h (ρ * z) (mem_closedBall_zero_iff.2 (by rw [hρz]; exact hρ1.le)) z
    (mem_closedBall_zero_iff.2 hz.le) (by
      rw [dist_eq_norm, ← sub_one_mul, norm_mul, hz, mul_one, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith)
  have he : (∑ k ∈ Finset.range n, Polynomial.monomial k
      ((cauchyPowerSeries f 0 (1 : ℝ≥0)).coeff k * (ρ : ℂ) ^ k)).eval z =
      (cauchyPowerSeries f 0 (1 : ℝ≥0)).partialSum n (ρ * z) := by
    rw [Polynomial.eval_finsetSum, FormalMultilinearSeries.partialSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_monomial, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,
      mul_pow]
    ring
  rw [he, ← dist_eq_norm]
  rw [zero_add, dist_comm] at h1
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- The argument principle, in the form that is needed: a disc algebra function without zeros on the
circle has a nonnegative winding number. -/
theorem InDiscAlgebra.hasWinding {f : ℂ → ℂ} (hf : InDiscAlgebra f)
    (h0 : ∀ z : ℂ, ‖z‖ = 1 → f z ≠ 0) :
    ∃ n : ℤ, 0 ≤ n ∧ HasWinding (fun t => f (𝐞 t)) n := by
  have hfs : ContinuousOn f (sphere 0 1) := hf.continuousOn.mono sphere_subset_closedBall
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩ hfs.norm
  have hpos : 0 < ‖f z₀‖ := norm_pos_iff.2 (h0 z₀ (mem_sphere_zero_iff_norm.1 hz₀))
  have hmin' : ∀ z : ℂ, ‖z‖ = 1 → ‖f z₀‖ ≤ ‖f z‖ := fun z hz =>
    hmin (mem_sphere_zero_iff_norm.2 hz)
  obtain ⟨P, hP⟩ := exists_polynomial_near hf (half_pos hpos)
  have hPn : ∀ z : ℂ, ‖z‖ = 1 → ‖f z - P.eval z‖ < ‖P.eval z‖ := fun z hz => by
    have h1 := hP z hz
    have h2 := hmin' z hz
    have h3 := norm_sub_norm_le (f z) (P.eval z)
    rw [norm_sub_rev] at h1
    linarith
  obtain ⟨n, hn, hw⟩ := hasWinding_polynomial (P := P) fun z hz h => by
    have := hPn z hz
    rw [h, norm_zero] at this
    exact (norm_nonneg _).not_gt this
  refine ⟨n, hn, hw.of_norm_sub_lt (P.continuous.comp (by fun_prop))
    (fun t => by simp only [e_add_two_pi]) ?_ (fun t => by simp only [e_add_two_pi])
    fun t => hPn _ (norm_e t)⟩
  exact hfs.comp_continuous (by fun_prop) fun t => mem_sphere_zero_iff_norm.2 (norm_e t)

/-- If moreover the function has a zero in the disc, the winding number is positive. -/
theorem InDiscAlgebra.hasWinding_pos {f : ℂ → ℂ} (hf : InDiscAlgebra f)
    (h0 : ∀ z : ℂ, ‖z‖ = 1 → f z ≠ 0) {a : ℂ} (ha : ‖a‖ < 1) (hfa : f a = 0) :
    ∃ n : ℤ, 0 < n ∧ HasWinding (fun t => f (𝐞 t)) n := by
  have hab : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 a := isOpen_ball.mem_nhds hab
  have hd : InDiscAlgebra (dslope f a) := inDiscAlgebra_iff.2
    ⟨(Complex.differentiableOn_dslope hball).2 hf.differentiableOn,
      (continuousOn_dslope (mem_of_superset hball ball_subset_closedBall)).2
        ⟨hf.continuousOn, hf.differentiableOn.differentiableAt hball⟩⟩
  have he : ∀ z, f z = (z - a) * dslope f a z := fun z => by
    have := sub_smul_dslope f a z
    rw [hfa, sub_zero, smul_eq_mul] at this; exact this.symm
  obtain ⟨n, hn, hw⟩ := hd.hasWinding fun z hz h => h0 z hz (by rw [he, h, mul_zero])
  exact ⟨1 + n, by omega, ((hasWinding_e_sub_of_lt ha).mul hw).congr fun t => he _⟩

/-! ### The function `G` -/

/-- The disc algebra function `G(z) = ∑_{n ≥ 1} 2^{-n} z^{2^n}`. -/
noncomputable def shapiroG (z : ℂ) : ℂ := ∑' n : ℕ, (2⁻¹ : ℂ) ^ (n + 1) * z ^ 2 ^ (n + 1)

theorem norm_term_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖(2⁻¹ : ℂ) ^ (n + 1) * z ^ 2 ^ (n + 1)‖ ≤ (2⁻¹ : ℝ) ^ (n + 1) := by
  rw [norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_ofNat]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz)

theorem summable_half : Summable fun n : ℕ => (2⁻¹ : ℝ) ^ (n + 1) :=
  (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem shapiroG_inDiscAlgebra : InDiscAlgebra shapiroG := by
  refine inDiscAlgebra_iff.2 ⟨?_, ?_⟩
  · exact Complex.differentiableOn_tsum_of_summable_norm summable_half
      (fun n => by fun_prop) isOpen_ball fun n z hz => norm_term_le (mem_ball_zero_iff.1 hz).le n
  · exact continuousOn_tsum (fun n => by fun_prop) summable_half
      fun n z hz => norm_term_le (mem_closedBall_zero_iff.1 hz) n

theorem shapiroL_eq (z : Circle) : shapiroL z = (starRingEnd ℂ) (shapiroG z) := by
  rw [shapiroL, shapiroG, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [map_mul, map_pow, map_pow, Circle.coe_inv_eq_conj, map_inv₀, Complex.conj_ofNat]

theorem isOpen_image_shapiroG : IsOpen (shapiroG '' ball 0 1) := by
  have hA : AnalyticOnNhd ℂ shapiroG (ball 0 1) :=
    shapiroG_inDiscAlgebra.differentiableOn.analyticOnNhd isOpen_ball
  rcases hA.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    have h0 : shapiroG 0 = 0 := by
      rw [shapiroG]; refine (tsum_congr fun n => ?_).trans tsum_zero
      rw [zero_pow (by positivity), mul_zero]
    have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real]; norm_num
    have h1 : shapiroG ((1 / 2 : ℝ) : ℂ) = 0 := by
      rw [hw _ (mem_ball_zero_iff.2 hhalf), ← hw 0 (by simp), h0]
    have hs : HasSum (fun n : ℕ => (2⁻¹ : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ 2 ^ (n + 1)) 0 := by
      have h2 : Summable fun n : ℕ => (2⁻¹ : ℂ) ^ (n + 1) * ((1 / 2 : ℝ) : ℂ) ^ 2 ^ (n + 1) :=
        summable_half.of_norm_bounded fun n => norm_term_le hhalf.le n
      have h3 := h2.hasSum
      rw [show (∑' n : ℕ, (2⁻¹ : ℂ) ^ (n + 1) * ((1 / 2 : ℝ) : ℂ) ^ 2 ^ (n + 1)) = 0 from h1] at h3
      refine Complex.hasSum_ofReal.1 ?_
      convert! h3 using 1
      funext n; push_cast; ring
    have := le_hasSum hs 0 fun n _ => by positivity
    norm_num at this
  · exact h _ Subset.rfl isOpen_ball

/-- The curve `G` is Hölder continuous with exponent `3/4`. -/
theorem exists_holder : ∃ C : ℝ≥0, HolderWith C (3 / 4) fun t : ℝ => shapiroG (𝐞 t) := by
  set q : ℝ := 2⁻¹ * 2 ^ (3 / 4 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    have : (2 : ℝ) ^ (3 / 4 : ℝ) < 2 ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    rw [Real.rpow_one] at this
    rw [hq]; linarith
  have hsum : Summable fun n : ℕ => 2 * q ^ (n + 1) :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq0.le hq1)).mul_left 2
  refine ⟨⟨∑' n : ℕ, 2 * q ^ (n + 1), tsum_nonneg fun n => by positivity⟩, ?_⟩
  intro s t
  suffices h : dist (shapiroG (𝐞 s)) (shapiroG (𝐞 t)) ≤
      (∑' n : ℕ, 2 * q ^ (n + 1)) * dist s t ^ (3 / 4 : ℝ) by
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_mul (tsum_nonneg fun n => by positivity)]
    refine mul_le_mul' (le_of_eq ?_) (le_of_eq (by norm_num))
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (tsum_nonneg fun n => by positivity)]
    rfl
  have hterm : ∀ n : ℕ, ‖(2⁻¹ : ℂ) ^ (n + 1) * (𝐞 s) ^ 2 ^ (n + 1) -
      (2⁻¹ : ℂ) ^ (n + 1) * (𝐞 t) ^ 2 ^ (n + 1)‖ ≤ 2 * q ^ (n + 1) * dist s t ^ (3 / 4 : ℝ) := by
    intro n
    set y : ℝ := 2 ^ (n + 1) * dist s t with hy
    have hy0 : 0 ≤ y := by positivity
    have h1 : ‖(𝐞 s) ^ 2 ^ (n + 1) - (𝐞 t) ^ 2 ^ (n + 1)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_pow, norm_e, norm_e, one_pow]; norm_num
    have h2 : ‖(𝐞 s) ^ 2 ^ (n + 1) - (𝐞 t) ^ 2 ^ (n + 1)‖ ≤ y := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have e : Complex.exp (((2 ^ (n + 1) : ℕ) : ℂ) * (s * Complex.I)) -
          Complex.exp (((2 ^ (n + 1) : ℕ) : ℂ) * (t * Complex.I)) =
          Complex.exp (((2 ^ (n + 1) * t : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (Complex.I * (2 ^ (n + 1) * (s - t) : ℝ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2 <;> · push_cast; ring
      rw [e, norm_mul, norm_e, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), hy, Real.dist_eq]
    have h3 : ‖(𝐞 s) ^ 2 ^ (n + 1) - (𝐞 t) ^ 2 ^ (n + 1)‖ ≤ 2 * y ^ (3 / 4 : ℝ) := by
      rcases le_or_gt 1 y with h | h
      · have := Real.one_le_rpow h (by norm_num : (0 : ℝ) ≤ 3 / 4); linarith
      · have h4 : y ≤ y ^ (3 / 4 : ℝ) := by
          rcases hy0.eq_or_lt with h5 | h5
          · rw [← h5]; positivity
          · conv_lhs => rw [← Real.rpow_one y]
            exact Real.rpow_le_rpow_of_exponent_ge h5 h.le (by norm_num)
        have : 0 ≤ y ^ (3 / 4 : ℝ) := by positivity
        linarith
    have h4 : y ^ (3 / 4 : ℝ) = (2 ^ (3 / 4 : ℝ)) ^ (n + 1) * dist s t ^ (3 / 4 : ℝ) := by
      rw [hy, Real.mul_rpow (by positivity) dist_nonneg, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        mul_comm (3 / 4 : ℝ)]
    rw [← mul_sub, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
    calc _ ≤ (2⁻¹ : ℝ) ^ (n + 1) * (2 * y ^ (3 / 4 : ℝ)) := by gcongr
      _ = _ := by rw [h4, hq, mul_pow]; ring
  have hs1 : ∀ t : ℝ, Summable fun n : ℕ => (2⁻¹ : ℂ) ^ (n + 1) * (𝐞 t) ^ 2 ^ (n + 1) := fun t =>
    summable_half.of_norm_bounded fun n => norm_term_le (norm_e t).le n
  have hs2 : Summable fun n : ℕ => 2 * q ^ (n + 1) * dist s t ^ (3 / 4 : ℝ) := hsum.mul_right _
  rw [dist_eq_norm, shapiroG, shapiroG, ← (hs1 s).tsum_sub (hs1 t)]
  refine (tsum_of_norm_bounded hs2.hasSum hterm).trans (le_of_eq ?_)
  rw [tsum_mul_right]

/-- `G` takes a value in the disc that it does not take on the circle. -/
theorem exists_value_off_curve :
    ∃ a : ℂ, ‖a‖ < 1 ∧ ∀ z : ℂ, ‖z‖ = 1 → shapiroG z ≠ shapiroG a := by
  obtain ⟨C, hC⟩ := exists_holder
  have hdim : dimH (range fun t : ℝ => shapiroG (𝐞 t)) < Module.finrank ℝ ℂ := by
    refine (hC.dimH_range_le (by norm_num)).trans_lt ?_
    rw [Real.dimH_univ, Complex.finrank_real_complex]
    refine ENNReal.div_lt_of_lt_mul ?_
    have : (1 : ℝ≥0) < 2 * (3 / 4) := by
      rw [← NNReal.coe_lt_coe]; norm_num
    exact_mod_cast this
  obtain ⟨w, ⟨a, ha, rfl⟩, hw⟩ := (dense_compl_of_dimH_lt_finrank hdim).inter_open_nonempty _
    isOpen_image_shapiroG ⟨_, 0, by simp, rfl⟩
  refine ⟨a, mem_ball_zero_iff.1 ha, fun z hz h => hw ⟨z.arg, ?_⟩⟩
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at this
  simp only [this, h]

/-- **Proposition.** Shapiro's function `L` does not belong to `Ã`. -/
theorem shapiroL_notMem : shapiroL ∉ ReparametrizedDiscAlgebra := by
  rintro ⟨f, hf, φ, ⟨ψ, hψc, hψm, hψ⟩, hL⟩
  obtain ⟨a, ha, haG⟩ := exists_value_off_curve
  set w := shapiroG a with hw
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ∃ x : Circle, (x : ℂ) = z := fun z hz =>
    ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  have hG' : InDiscAlgebra fun z => shapiroG z - w := inDiscAlgebra_iff.2
    ⟨shapiroG_inDiscAlgebra.differentiableOn.sub_const _,
      shapiroG_inDiscAlgebra.continuousOn.sub continuousOn_const⟩
  have hf' : InDiscAlgebra fun z => f z - (starRingEnd ℂ) w := inDiscAlgebra_iff.2
    ⟨hf.differentiableOn.sub_const _, hf.continuousOn.sub continuousOn_const⟩
  obtain ⟨m, hm, hmw⟩ := hG'.hasWinding_pos (fun z hz => sub_ne_zero.2 (haG z hz)) ha
    (sub_self _)
  obtain ⟨n, hn, hnw⟩ := hf'.hasWinding fun z hz h => by
    obtain ⟨x, rfl⟩ := hcirc z hz
    have h1 := hL (φ.symm x)
    rw [φ.apply_symm_apply, sub_eq_zero.1 h, shapiroL_eq] at h1
    exact haG _ (Circle.norm_coe _) ((starRingEnd ℂ).injective h1)
  have hprod := hmw.mul (hnw.comp hψc (lift_add_two_pi φ hψc hψm hψ))
  have heq : ∀ t : ℝ, f (𝐞 (ψ t)) = (starRingEnd ℂ) (shapiroG (𝐞 t)) := fun t => by
    have h1 := hL (Circle.exp t)
    rw [hψ, shapiroL_eq, Circle.coe_exp, Circle.coe_exp] at h1
    exact h1.symm
  have hcG : Continuous fun t : ℝ => shapiroG (𝐞 t) :=
    shapiroG_inDiscAlgebra.continuousOn.comp_continuous (by fun_prop)
      fun t => mem_closedBall_zero_iff.2 (norm_e t).le
  have h0 : HasWinding (fun t => (shapiroG (𝐞 t) - w) * (f (𝐞 (ψ t)) - (starRingEnd ℂ) w)) 0 := by
    have hform : ∀ t : ℝ, (shapiroG (𝐞 t) - w) * (f (𝐞 (ψ t)) - (starRingEnd ℂ) w) =
        ((‖shapiroG (𝐞 t) - w‖ ^ 2 : ℝ) : ℂ) := fun t => by
      rw [heq, ← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    refine HasWinding.congr (HasWinding.of_slitPlane
      (γ := fun t => ((‖shapiroG (𝐞 t) - w‖ ^ 2 : ℝ) : ℂ)) ?_ ?_ ?_) hform
    · exact Complex.continuous_ofReal.comp ((hcG.sub continuous_const).norm.pow 2)
    · intro t; simp only [e_add_two_pi]
    · intro t
      rw [Complex.ofReal_mem_slitPlane]
      exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (haG _ (norm_e t)))) 2
  have := hprod.unique h0
  omega

theorem ReparametrizedDiscAlgebra.continuous {g : Circle → ℂ}
    (hg : g ∈ ReparametrizedDiscAlgebra) : Continuous g := by
  obtain ⟨f, hf, φ, -, h⟩ := hg
  have : g = fun z => f (φ z) := funext h
  rw [this]
  exact hf.continuousOn.comp_continuous (continuous_subtype_val.comp φ.continuous)
    fun z => circle_mem_closedBall _

theorem continuous_shapiroL : Continuous shapiroL := by
  have : shapiroL = fun z : Circle => (starRingEnd ℂ) (shapiroG z) := funext shapiroL_eq
  rw [this]
  exact Complex.continuous_conj.comp (shapiroG_inDiscAlgebra.continuousOn.comp_continuous
    continuous_subtype_val fun z => circle_mem_closedBall _)

instance : arcLength.IsOpenPosMeasure := ⟨fun U hU hne h0 => by
  rw [arcLength_apply hU.measurableSet] at h0
  obtain ⟨z, hz⟩ := hne
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hπ := Real.two_pi_pos
  have hper : Function.Periodic Circle.exp (2 * π) := circle_exp_add_two_pi
  obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico₀ hπ t
  rw [hst] at hz
  have hcl : s ∈ closure (Ioo 0 (2 * π)) := by
    rw [closure_Ioo hπ.ne]; exact Ico_subset_Icc_self hs
  have hO : IsOpen (Circle.exp ⁻¹' U) := hU.preimage Circle.exp.continuous
  obtain ⟨x, hx⟩ := mem_closure_iff.1 hcl _ hO hz
  exact ((hO.inter isOpen_Ioo).measure_pos volume ⟨x, hx⟩).ne'
    (measure_mono_null (inter_subset_inter_right _ Ioo_subset_Ioc_self) h0)⟩

/-- No function in `Ã` equals `L` almost everywhere. -/
theorem not_ae_eq_shapiroL {g : Circle → ℂ} (hg : g ∈ ReparametrizedDiscAlgebra) :
    ¬ g =ᵐ[arcLength] shapiroL := fun h => by
  have := (Continuous.ae_eq_iff_eq arcLength (ReparametrizedDiscAlgebra.continuous hg)
    continuous_shapiroL).1 h
  exact shapiroL_notMem (this ▸ hg)

end DiscAlgebraHomeomorphisms
