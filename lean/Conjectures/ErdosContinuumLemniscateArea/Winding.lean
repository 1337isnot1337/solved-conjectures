import Conjectures.ErdosContinuumLemniscateArea.Blaschke
import Conjectures.ErdosContinuumLemniscateArea.Products
import Mathlib.Analysis.Complex.MeanValue

/-!
# The argument of a holomorphic function on circles

For a function `f` without zeros on `|w| = t`, the derivative of a continuous argument along the
circle is the real part of `w f' / f`. We bound the variation of the argument on the part where
`Re f > 0` from below by its net increase, and we write the increase as a sum over the zeros.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- `w f'(w) / f(w)`. -/
def lw (f : ℂ → ℂ) (w : ℂ) : ℂ := w * deriv f w / f w

/-- The net increase of the argument of `f` along an arc of the circle `|w| = t`. -/
def rise (f : ℂ → ℂ) (t α β : ℝ) : ℝ := ∫ θ in α..β, (lw f (circleMap 0 t θ)).re

/-- A weight on the circle that is at most `|w f' / f|` where `Re f > 0`, and is zero elsewhere. -/
def pv (f : ℂ → ℂ) (t θ : ℝ) : ℝ :=
  max 0 ((f (circleMap 0 t θ)).re / ‖f (circleMap 0 t θ)‖) * ‖lw f (circleMap 0 t θ)‖

/-- The function `f` is holomorphic on the disc of radius `R₀` and has no zero on the circle. -/
structure Clean (f : ℂ → ℂ) (R₀ t : ℝ) : Prop where
  hol : DifferentiableOn ℂ f (ball 0 R₀)
  pos : 0 < t
  lt : t < R₀
  ne : ∀ w : ℂ, ‖w‖ = t → f w ≠ 0

variable {f : ℂ → ℂ} {R₀ t : ℝ}

lemma norm_circle (ht : 0 < t) (θ : ℝ) : ‖circleMap 0 t θ‖ = t := by
  rw [norm_circleMap_zero, abs_of_pos ht]

lemma Clean.mem (h : Clean f R₀ t) (θ : ℝ) : circleMap 0 t θ ∈ ball (0 : ℂ) R₀ := by
  rw [mem_ball_zero_iff, norm_circle h.pos]; exact h.lt

lemma Clean.ne' (h : Clean f R₀ t) (θ : ℝ) : f (circleMap 0 t θ) ≠ 0 := h.ne _ (norm_circle h.pos θ)

lemma Clean.continuous (h : Clean f R₀ t) : Continuous fun θ => f (circleMap 0 t θ) :=
  h.hol.continuousOn.comp_continuous (continuous_circleMap 0 t) h.mem

lemma Clean.continuous_lw (h : Clean f R₀ t) : Continuous fun θ => lw f (circleMap 0 t θ) :=
  ((continuous_circleMap 0 t).mul ((h.hol.deriv isOpen_ball).continuousOn.comp_continuous
    (continuous_circleMap 0 t) h.mem)).div h.continuous h.ne'

lemma Clean.continuous_pv (h : Clean f R₀ t) : Continuous (pv f t) :=
  (continuous_const.max ((Complex.continuous_re.comp h.continuous).div h.continuous.norm
    fun θ => norm_ne_zero_iff.2 (h.ne' θ))).mul h.continuous_lw.norm

lemma pv_nonneg (f : ℂ → ℂ) (t θ : ℝ) : 0 ≤ pv f t θ :=
  mul_nonneg (le_max_left _ _) (norm_nonneg _)

lemma pv_periodic (f : ℂ → ℂ) (t : ℝ) : Function.Periodic (pv f t) (2 * Real.pi) := fun θ => by
  rw [pv, pv, periodic_circleMap 0 t θ]

/-- A continuous argument along the circle. -/
lemma Clean.exists_arg (h : Clean f R₀ t) : ∃ A : ℝ → ℝ,
    (∀ θ, HasDerivAt A (lw f (circleMap 0 t θ)).re θ) ∧
    ∀ θ, f (circleMap 0 t θ) = ‖f (circleMap 0 t θ)‖ * Complex.exp (A θ * Complex.I) := by
  set γ := circleMap 0 t with hγ
  set E : ℝ → ℂ := fun θ => ∫ s in (0 : ℝ)..θ, lw f (γ s) with hE
  have hEd : ∀ θ, HasDerivAt E (lw f (γ θ)) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (h.continuous_lw.intervalIntegrable _ _)
      h.continuous_lw.stronglyMeasurable.stronglyMeasurableAtFilter h.continuous_lw.continuousAt
  have hfd : ∀ θ, HasDerivAt (fun θ => f (γ θ)) (f (γ θ) * (lw f (γ θ) * Complex.I)) θ := fun θ => by
    have h1 := ((h.hol.differentiableAt (isOpen_ball.mem_nhds (h.mem θ))).hasDerivAt).comp θ
      (hasDerivAt_circleMap 0 t θ)
    refine h1.congr_deriv ?_
    have : f (γ θ) ≠ 0 := h.ne' θ
    change deriv f (γ θ) * (γ θ * Complex.I) = _
    rw [lw]; field_simp
  have hconst : ∀ θ, f (γ θ) * Complex.exp (-(E θ * Complex.I)) = f (γ 0) := by
    have hd : ∀ θ, HasDerivAt (fun θ => f (γ θ) * Complex.exp (-(E θ * Complex.I))) 0 θ := fun θ => by
      refine ((hfd θ).mul ((hEd θ).mul_const Complex.I).neg.cexp).congr_deriv ?_
      ring
    intro θ
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) θ 0
    simpa [hE] using this
  have hf : ∀ θ, f (γ θ) = f (γ 0) * Complex.exp (E θ * Complex.I) := fun θ => by
    rw [← hconst θ, mul_assoc, ← Complex.exp_add]; simp
  refine ⟨fun θ => Complex.arg (f (γ 0)) + (E θ).re, fun θ => ?_, fun θ => ?_⟩
  · have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hEd θ)).const_add
      (Complex.arg (f (γ 0)))
    exact h1
  · have h1 : Complex.exp (E θ * Complex.I) =
        Real.exp (-(E θ).im) * Complex.exp ((E θ).re * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      nth_rewrite 1 [← Complex.re_add_im (E θ)]
      push_cast
      linear_combination ((E θ).im : ℂ) * Complex.I_sq
    have h2 : ‖f (γ θ)‖ = ‖f (γ 0)‖ * Real.exp (-(E θ).im) := by
      rw [hf θ, norm_mul, h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h2]
    conv_lhs => rw [hf θ, h1, ← Complex.norm_mul_exp_arg_mul_I (f (γ 0))]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring

/-- The integral of the positive part of the cosine over an interval of length at least `2 π`. -/
lemma integral_cosPos_ge {x N : ℝ} (hN : 2 * Real.pi ≤ N) :
    N / (2 * Real.pi) ≤ ∫ s in x..x + N, max 0 (Real.cos s) := by
  have hπ := Real.pi_pos
  have hc : Continuous fun s => max 0 (Real.cos s) := continuous_const.max Real.continuous_cos
  have hper : Function.Periodic (fun s => max 0 (Real.cos s)) (2 * Real.pi) := fun s => by simp
  have hone : ∀ y : ℝ, 2 ≤ ∫ s in y..y + 2 * Real.pi, max 0 (Real.cos s) := by
    intro y
    rw [hper.intervalIntegral_add_eq y (-(Real.pi / 2))]
    have h1 : ∫ s in -(Real.pi / 2)..Real.pi / 2, Real.cos s = 2 := by
      rw [integral_cos, Real.sin_neg, Real.sin_pi_div_two]; norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h2 : 0 ≤ ∫ s in Real.pi / 2..-(Real.pi / 2) + 2 * Real.pi, max 0 (Real.cos s) :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun _ _ => le_max_left _ _
    have h3 := intervalIntegral.integral_mono_on (μ := volume) (a := -(Real.pi / 2))
      (b := Real.pi / 2)
      (by linarith) (Real.continuous_cos.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      fun s _ => le_max_right 0 (Real.cos s)
    linarith
  have hmany : ∀ k : ℕ, 2 * (k : ℝ) ≤ ∫ s in x..x + k * (2 * Real.pi), max 0 (Real.cos s) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hone (x + k * (2 * Real.pi))
      rw [show x + k * (2 * Real.pi) + 2 * Real.pi = x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring] at h1
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := x + k * (2 * Real.pi))
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
      push_cast at h1 ⊢
      linarith
  set k := ⌊N / (2 * Real.pi)⌋₊ with hk
  have h1 : (1 : ℝ) ≤ N / (2 * Real.pi) := by rwa [le_div_iff₀ (by positivity), one_mul]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_floor_iff _).2 h1
  have hk2 := Nat.lt_floor_add_one (N / (2 * Real.pi))
  have hk3 := Nat.floor_le (show 0 ≤ N / (2 * Real.pi) by linarith)
  rw [← hk] at hk2 hk3
  have h2 : (k : ℝ) * (2 * Real.pi) ≤ N := by rwa [le_div_iff₀ (by positivity)] at hk3
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x + k * (2 * Real.pi))
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h3 : 0 ≤ ∫ s in x + k * (2 * Real.pi)..x + N, max 0 (Real.cos s) :=
    intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun _ _ => le_max_left _ _
  linarith [hmany k]

/-- **Variation on the positive part.** -/
theorem Clean.pos_variation (h : Clean f R₀ t) {α β : ℝ} (hαβ : α ≤ β) (hβ : β ≤ α + 2 * Real.pi)
    (hN : 2 * Real.pi ≤ rise f t α β) :
    rise f t α β / (2 * Real.pi) ≤ ∫ θ in -Real.pi..Real.pi, pv f t θ := by
  obtain ⟨A, hA, hfA⟩ := h.exists_arg
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun θ => (hA θ).continuousAt
  have hc : Continuous fun s => max 0 (Real.cos s) := continuous_const.max Real.continuous_cos
  have hre : Continuous fun θ => (lw f (circleMap 0 t θ)).re :=
    Complex.continuous_re.comp h.continuous_lw
  have h1 : rise f t α β = A β - A α :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hA θ) (hre.intervalIntegrable _ _)
  have h2 := integral_cosPos_ge (x := A α) hN
  rw [show A α + rise f t α β = A β by rw [h1]; ring] at h2
  have h3 : ∫ θ in α..β, max 0 (Real.cos (A θ)) * (lw f (circleMap 0 t θ)).re =
      ∫ s in A α..A β, max 0 (Real.cos s) :=
    intervalIntegral.integral_comp_mul_deriv (fun θ _ => hA θ) hre.continuousOn hc
  have hcos : ∀ θ, (f (circleMap 0 t θ)).re / ‖f (circleMap 0 t θ)‖ = Real.cos (A θ) := fun θ => by
    have hn : ‖f (circleMap 0 t θ)‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne' θ)
    have h4 := congrArg Complex.re (hfA θ)
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h4
    rw [h4, mul_div_cancel_left₀ _ hn]
  have h5 : ∫ θ in α..β, max 0 (Real.cos (A θ)) * (lw f (circleMap 0 t θ)).re ≤
      ∫ θ in α..β, pv f t θ := by
    refine intervalIntegral.integral_mono_on hαβ
      (((hc.comp hAc).mul hre).intervalIntegrable _ _) (h.continuous_pv.intervalIntegrable _ _)
      fun θ _ => ?_
    rw [pv, hcos]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (le_max_left _ _)
  have h6 : ∫ θ in α..β, pv f t θ ≤ ∫ θ in α..α + 2 * Real.pi, pv f t θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := β) (c := α + 2 * Real.pi)
      (h.continuous_pv.intervalIntegrable _ _) (h.continuous_pv.intervalIntegrable _ _)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hβ fun θ _ => pv_nonneg f t θ]
  rw [(pv_periodic f t).intervalIntegral_add_eq α (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at h6
  linarith

/-! ### The increase as a sum over the zeros -/

/-- The data of the factorization of `f` on the closed disc of radius `t`. -/
structure Factored (f : ℂ → ℂ) (R₀ t : ℝ) (p : ℕ) (ζ : Fin p → ℂ) (g : ℂ → ℂ) : Prop where
  small : ∀ i, ‖ζ i‖ < t
  hol : DifferentiableOn ℂ g (ball 0 R₀)
  ne : ∀ w, ‖w‖ ≤ t → g w ≠ 0
  eq : ∀ w, f w = (∏ i, (w - ζ i)) * g w

lemma Clean.factor (h : Clean f R₀ t) : ∃ p ζ g, Factored f R₀ t p ζ g := by
  obtain ⟨p, ζ, g, h1, h2, h3, h4⟩ := exists_factorization h.pos h.lt h.hol
    (w₀ := circleMap 0 t 0) (norm_circle h.pos 0).le (h.ne' 0)
  refine ⟨p, ζ, g, fun i => lt_of_le_of_ne (h1 i) fun h5 => h.ne _ h5 ?_, h2, h3, h4⟩
  rw [h4, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), zero_mul]

variable {p : ℕ} {ζ : Fin p → ℂ} {g : ℂ → ℂ}

lemma Factored.deriv_div (hF : Factored f R₀ t p ζ g) (ht : t < R₀) {w : ℂ} (hw : ‖w‖ ≤ t)
    (h0 : f w ≠ 0) : deriv f w / f w = ∑ i, 1 / (w - ζ i) + deriv g w / g w := by
  have hwb : w ∈ ball (0 : ℂ) R₀ := by rw [mem_ball_zero_iff]; linarith
  have he : f = fun w => prodFun 1 ζ w * g w := funext fun w => by rw [hF.eq w, prodFun, one_mul]
  have hP : prodFun 1 ζ w ≠ 0 := fun h => h0 (by rw [he]; simp only; rw [h, zero_mul])
  have hne : ∀ i, w ≠ ζ i := fun i hi =>
    hP ((prodFun_eq_zero_iff one_ne_zero).2 ⟨i, hi⟩)
  have hd := ((differentiable_prodFun 1 ζ) w).hasDerivAt.mul
    (hF.hol.differentiableAt (isOpen_ball.mem_nhds hwb)).hasDerivAt
  have hd' : deriv f w = deriv (prodFun 1 ζ) w * g w + prodFun 1 ζ w * deriv g w := by
    rw [he]; exact hd.deriv
  have hg := hF.ne w hw
  rw [← deriv_prodFun one_ne_zero hne, hd']
  conv_lhs => rw [he]
  field_simp

lemma re_factor_nonneg {w a : ℂ} (ha : ‖a‖ < ‖w‖) : 0 ≤ (w / (w - a)).re := by
  have h1 : ‖a‖ ^ 2 < ‖w‖ ^ 2 := pow_lt_pow_left₀ ha (norm_nonneg _) two_ne_zero
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply] at h1
  rw [Complex.div_re, ← add_div]
  refine div_nonneg ?_ (Complex.normSq_nonneg _)
  simp only [Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (w.re - a.re), sq_nonneg (w.im - a.im)]

lemma continuous_factor {a : ℂ} (ht : 0 < t) (ha : ‖a‖ < t) :
    Continuous fun θ => circleMap 0 t θ / (circleMap 0 t θ - a) :=
  (continuous_circleMap 0 t).div ((continuous_circleMap 0 t).sub continuous_const) fun θ h => by
    have := norm_circle ht θ
    rw [sub_eq_zero.1 h] at this; linarith

lemma integral_factor {a : ℂ} (ht : 0 < t) (ha : ‖a‖ < t) :
    ∫ θ in 0..2 * Real.pi, (circleMap 0 t θ / (circleMap 0 t θ - a)).re = 2 * Real.pi := by
  have h1 := DiffContOnCl.circleAverage_smul_div (f := fun _ : ℂ => (1 : ℂ)) (c := 0) (R := t)
    (w := a) diffContOnCl_const (by rwa [abs_of_pos ht, mem_ball_zero_iff])
  simp only [sub_zero, smul_eq_mul, mul_one, Real.circleAverage] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.smul_re, smul_eq_mul, Complex.one_re, inv_mul_eq_iff_eq_mul₀ (by positivity),
    mul_one] at h2
  refine Eq.trans ?_ h2
  exact Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    ((continuous_factor ht ha).intervalIntegrable _ _)

lemma Factored.clean (hF : Factored f R₀ t p ζ g) (ht : 0 < t) (htR : t < R₀) : Clean g R₀ t :=
  ⟨hF.hol, ht, htR, fun w hw => hF.ne w hw.le⟩

lemma Factored.rise_eq (hF : Factored f R₀ t p ζ g) (h : Clean f R₀ t) (α β : ℝ) :
    rise f t α β = ∑ i, (∫ θ in α..β, (circleMap 0 t θ / (circleMap 0 t θ - ζ i)).re) +
      rise g t α β := by
  have hg := hF.clean h.pos h.lt
  have hi : ∀ i, IntervalIntegrable (fun θ => (circleMap 0 t θ / (circleMap 0 t θ - ζ i)).re)
      volume α β := fun i =>
    (Complex.continuous_re.comp (continuous_factor h.pos (hF.small i))).intervalIntegrable _ _
  have h0 : IntervalIntegrable (fun θ => (lw g (circleMap 0 t θ)).re) volume α β :=
    (Complex.continuous_re.comp hg.continuous_lw).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun θ => ∑ i, (circleMap 0 t θ / (circleMap 0 t θ - ζ i)).re)
      volume α β := (continuous_finsetSum _ fun i _ => Complex.continuous_re.comp
        (continuous_factor h.pos (hF.small i))).intervalIntegrable _ _
  rw [rise, rise, ← intervalIntegral.integral_finsetSum fun i _ => hi i,
    ← intervalIntegral.integral_add hs h0]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h1 := hF.deriv_div h.lt (norm_circle h.pos θ).le (h.ne' θ)
  rw [lw, mul_div_assoc, h1, mul_add, Finset.mul_sum, Complex.add_re, Complex.re_sum, lw,
    mul_div_assoc]
  simp only [mul_one_div]

/-- A function without zeros in the closed disc has no net increase over the whole circle. -/
lemma rise_full_zero (hg : DifferentiableOn ℂ g (ball 0 R₀)) (ht : 0 < t) (htR : t < R₀)
    (hne : ∀ w, ‖w‖ ≤ t → g w ≠ 0) : rise g t 0 (2 * Real.pi) = 0 := by
  have hc : Clean g R₀ t := ⟨hg, ht, htR, fun w hw => hne w hw.le⟩
  have hcl : closure (ball (0 : ℂ) t) ⊆ ball 0 R₀ := by
    rw [closure_ball _ ht.ne']; exact closedBall_subset_ball htR
  have hd : DiffContOnCl ℂ (lw g) (ball 0 |t|) := by
    rw [abs_of_pos ht]
    refine DifferentiableOn.diffContOnCl (DifferentiableOn.div (differentiableOn_id.mul
      ((hg.deriv isOpen_ball).mono hcl)) (hg.mono hcl) fun w hw => hne w ?_)
    rwa [closure_ball _ ht.ne', mem_closedBall_zero_iff] at hw
  have h1 := DiffContOnCl.circleAverage_smul_div (c := 0) (w := 0) hd
    (by rw [abs_of_pos ht]; exact mem_ball_self ht)
  rw [Real.circleAverage] at h1
  have h2 : ∫ θ in 0..2 * Real.pi, lw g (circleMap 0 t θ) = 0 := by
    have h3 : (2 * Real.pi)⁻¹ • ∫ θ in 0..2 * Real.pi, lw g (circleMap 0 t θ) = 0 := by
      refine Eq.trans ?_ (h1.trans (by simp [lw]))
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have h0 : circleMap 0 t θ ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_circle ht]; exact ht.ne')
      simp only [sub_zero, div_self h0, one_smul]
    exact (smul_eq_zero.1 h3).resolve_left (by positivity)
  have h4 := Complex.reCLM.intervalIntegral_comp_comm
    (hc.continuous_lw.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  rw [h2, map_zero] at h4
  exact h4

lemma Factored.rise_full (hF : Factored f R₀ t p ζ g) (h : Clean f R₀ t) :
    rise f t 0 (2 * Real.pi) = p * (2 * Real.pi) := by
  rw [hF.rise_eq h, rise_full_zero hF.hol h.pos h.lt hF.ne, add_zero,
    Finset.sum_congr rfl fun i _ => integral_factor h.pos (hF.small i)]
  simp

end

end ErdosContinuumLemniscateArea
