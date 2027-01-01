import Conjectures.SphericalCapDiscrepancy.Estimate
import Conjectures.SphericalCapDiscrepancy.Monomials
import Conjectures.SphericalCapDiscrepancy.Phases
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Tools for the comparison with the minimum

`H_p`, sums over shells against a decaying weight, and the small change of radius used
to compare a polynomial with the one obtained by removing a band of its coefficients:
estimates (15) and, on a single interval, (16).
-/

namespace SphericalCapDiscrepancy

open Real Polynomial Set MeasureTheory intervalIntegral

variable {n : ℕ}

/-- `H_p(t)`, the mean of `-log |p_*|` over the latitude circle. -/
noncomputable def Hp (n : ℕ) (p : ℂ[X]) (t : ℝ) : ℝ := -Jt n p t

lemma Hp_nonneg {p : ℂ[X]} (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ Hp n p t :=
  neg_nonneg.2 (Jt_nonpos (hp t ht))

lemma intervalIntegrable_Hp {p : ℂ[X]} (h0 : p ≠ 0) (hdeg : p.natDegree ≤ n) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (Hp n p) volume a b :=
  (intervalIntegrable_Jt h0 hdeg ha hb).neg

/-! ### Zeros on a latitude circle -/

lemma ae_ws_ne {p : ℂ[X]} (h0 : p ≠ 0) (hdeg : p.natDegree ≤ n) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : ∀ᵐ φ : ℝ, ws n p t φ ≠ 0 := by
  have t1 : 0 < 1 - t := by linarith [ht.2]
  set r : ℂ := ((√t / √(1 - t) : ℝ) : ℂ) with hr
  have r0 : r ≠ 0 := Complex.ofReal_ne_zero.2 (div_pos (sqrt_pos.2 ht.1) (sqrt_pos.2 t1)).ne'
  have c : {φ : ℝ | ws n p t φ = 0}.Countable := by
    have : {φ : ℝ | ws n p t φ = 0} ⊆ ⋃ a ∈ p.roots.toFinset,
        {φ : ℝ | Complex.exp (φ * Complex.I) = a / r} := by
      intro φ hφ
      have h : ws n p t φ = 0 := hφ
      rw [ws_eq_eval hdeg ht.2, mul_eq_zero] at h
      have h' : p.eval (r * Complex.exp (φ * Complex.I)) = 0 := h.resolve_left
        (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (sqrt_pos.2 t1).ne'))
      refine mem_biUnion (x := r * Complex.exp (φ * Complex.I))
        (Multiset.mem_toFinset.2 ((mem_roots h0).2 h')) ?_
      show Complex.exp (φ * Complex.I) = _
      rw [mul_div_cancel_left₀ _ r0]
    exact (Set.Countable.biUnion (Finset.countable_toSet _) fun a _ =>
      countable_exp_eq _).mono this
  filter_upwards [c.ae_notMem volume] with φ hφ using hφ

lemma intervalIntegrable_log_ws {p : ℂ[X]} (h0 : p ≠ 0) (hdeg : p.natDegree ≤ n) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun φ => log ‖ws n p t φ‖) volume 0 (2 * π) := by
  have t1 : 0 < 1 - t := by linarith [ht.2]
  set r : ℝ := √t / √(1 - t) with hr
  have h : MeromorphicOn (fun z => p.eval z) (Metric.sphere 0 |r|) := fun z _ =>
    (AnalyticOnNhd.eval_polynomial p z (mem_univ _)).meromorphicAt
  have i := h.circleIntegrable_log_norm
  unfold CircleIntegrable at i
  have i' := (intervalIntegrable_const (c := log (√(1 - t) ^ n))).add i
  refine i'.congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_ws_ne h0 hdeg ht] with φ hφ
  have e : ws n p t φ = (√(1 - t) : ℂ) ^ n * p.eval (circleMap 0 r φ) := by
    rw [ws_eq_eval hdeg ht.2]
    simp [circleMap, hr]
  rw [e] at hφ
  rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
    log_mul (pow_ne_zero _ (sqrt_pos.2 t1).ne')
      (norm_ne_zero_iff.2 (right_ne_zero_of_mul hφ))]

/-! ### The limit of the regularised integrals -/

lemma le_Jt_of_le_Leps {Z : ℂ[X]} (h0 : Z ≠ 0) (hdeg : Z.natDegree ≤ n)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, ‖ws n Z t φ‖ ≤ 1) {A : ℝ}
    (hA : ∀ k : ℕ, A ≤ Leps n (1 / (k + 1)) Z) :
    A ≤ 2 * π * ∫ t in (0 : ℝ)..1, Jt n Z t := by
  set ε : ℕ → ℝ := fun k => 1 / (k + 1) with hε
  have ε0 : ∀ k, 0 < ε k := fun k => by simp only [hε]; positivity
  have ε1 : ∀ k, ε k ≤ 1 := fun k => by
    simp only [hε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have εt : Filter.Tendsto ε Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set F : ℕ → ℝ → ℝ := fun k t => ∫ φ in (0 : ℝ)..2 * π, log (‖ws n Z t φ‖ ^ 2 + ε k) / 2 with hF
  have cont : ∀ k, Continuous fun q : ℝ × ℝ => log (‖ws n Z q.1 q.2‖ ^ 2 + ε k) / 2 := by
    intro k
    refine Continuous.div_const (Continuous.log ?_ fun q => ne_of_gt ?_) 2
    · exact ((continuous_ws n Z).norm.pow 2).add continuous_const
    · have := ε0 k; positivity
  have cF : ∀ k, Continuous (F k) := fun k =>
    continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t φ => log (‖ws n Z t φ‖ ^ 2 + ε k) / 2) (cont k) _ _
  have two : ∀ k t, t ∈ Icc (0 : ℝ) 1 → ∀ φ, log (‖ws n Z t φ‖ ^ 2 + ε k) / 2 ≤ 1 / 2 := by
    intro k t ht φ
    have a : ‖ws n Z t φ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (h1 t ht φ)
    have := log_le_sub_one_of_pos (show 0 < ‖ws n Z t φ‖ ^ 2 + ε k by
      have := ε0 k; positivity)
    have := ε1 k
    linarith
  have low : ∀ k (w : ℂ), w ≠ 0 → log ‖w‖ ≤ log (‖w‖ ^ 2 + ε k) / 2 := by
    intro k w hw
    have h : 0 < ‖w‖ := norm_pos_iff.2 hw
    have := log_le_log (pow_pos h 2) (show ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 + ε k by linarith [ε0 k])
    rw [log_pow] at this
    push_cast at this
    linarith
  have inner : ∀ t ∈ Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun k => F k t) Filter.atTop (nhds (2 * π * Jt n Z t)) ∧
      ∀ k, |F k t| ≤ π + 2 * π * |Jt n Z t| := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have il := intervalIntegrable_log_ws h0 hdeg ht
    have eJ : ∫ φ in (0 : ℝ)..2 * π, log ‖ws n Z t φ‖ = 2 * π * Jt n Z t := by
      unfold Jt
      field_simp
    constructor
    · rw [← eJ]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun φ => |log ‖ws n Z t φ‖| + 1 / 2) ?_ ?_ (il.abs.add intervalIntegrable_const) ?_
      · refine Filter.Eventually.of_forall fun k => ?_
        exact ((cont k).comp (Continuous.prodMk_right t)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun k => ?_
        filter_upwards [ae_ws_ne h0 hdeg ht] with φ hφ _
        rw [Real.norm_eq_abs, abs_le]
        have a := low k _ hφ
        have b := two k t htI φ
        constructor <;> linarith [neg_abs_le (log ‖ws n Z t φ‖), abs_nonneg (log ‖ws n Z t φ‖)]
      · filter_upwards [ae_ws_ne h0 hdeg ht] with φ hφ _
        have h : 0 < ‖ws n Z t φ‖ := norm_pos_iff.2 hφ
        have a : Filter.Tendsto (fun k => ‖ws n Z t φ‖ ^ 2 + ε k) Filter.atTop
            (nhds (‖ws n Z t φ‖ ^ 2)) := by
          simpa using εt.const_add (‖ws n Z t φ‖ ^ 2)
        have b := (a.log (pow_pos h 2).ne').div_const 2
        rw [log_pow] at b
        simpa using b
    · intro k
      have upper : F k t ≤ π := by
        have := integral_mono_on (μ := volume) (a := 0) (b := 2 * π)
          (f := fun φ => log (‖ws n Z t φ‖ ^ 2 + ε k) / 2) (g := fun _ => 1 / 2)
          (by positivity) (((cont k).comp (Continuous.prodMk_right t)).intervalIntegrable _ _)
          intervalIntegrable_const fun φ _ => two k t htI φ
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
        simp only [hF]
        linarith
      have lower : 2 * π * Jt n Z t ≤ F k t := by
        rw [← eJ]
        refine integral_mono_ae (by positivity) il
          (((cont k).comp (Continuous.prodMk_right t)).intervalIntegrable _ _) ?_
        filter_upwards [ae_ws_ne h0 hdeg ht] with φ hφ using low k _ hφ
      rw [abs_le]
      have := mul_le_mul_of_nonneg_left (neg_abs_le (Jt n Z t)) (show 0 ≤ 2 * π by positivity)
      have := mul_nonneg (show 0 ≤ 2 * π by positivity) (abs_nonneg (Jt n Z t))
      constructor <;> linarith [pi_pos]
  have ae1 : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with t t1 h
    rw [uIoc_of_le zero_le_one] at h
    exact ⟨h.1, lt_of_le_of_ne h.2 t1⟩
  have lim : Filter.Tendsto (fun k => ∫ t in (0 : ℝ)..1, F k t) Filter.atTop
      (nhds (∫ t in (0 : ℝ)..1, 2 * π * Jt n Z t)) := by
    have ij := intervalIntegrable_Jt h0 hdeg (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => π + 2 * π * |Jt n Z t|) ?_ ?_
      (intervalIntegrable_const.add (ij.abs.const_mul _)) ?_
    · exact Filter.Eventually.of_forall fun k => (cF k).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun k => ?_
      filter_upwards [ae1] with t ht hm using (inner t (ht hm)).2 k
    · filter_upwards [ae1] with t ht hm using (inner t (ht hm)).1
  rw [intervalIntegral.integral_const_mul] at lim
  exact ge_of_tendsto' lim hA

/-! ### Sums over shells -/

lemma sum_inv_sq_le (N : ℕ) : ∑ m ∈ Finset.range N, (1 / (1 + (m : ℝ)) ^ 2) ≤ 2 := by
  have h : ∀ N : ℕ, 1 ≤ N → ∑ m ∈ Finset.range N, (1 / (1 + (m : ℝ)) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ N hN ih =>
      rw [Finset.sum_range_succ]
      have N0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have : 1 / (1 + (N : ℝ)) ^ 2 ≤ 1 / N - 1 / (N + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · simp [h0]
  have := h N h0
  have : (0 : ℝ) ≤ 1 / N := by positivity
  linarith

/-- A function with bounded integrals over short intervals, against a weight decaying
like the inverse square of the number of intervals from the start. -/
lemma shell_right {H W : ℝ → ℝ} (hW : Continuous W)
    (hH : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, IntervalIntegrable H volume a b)
    (H0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ H y) {δ S : ℝ} (δ0 : 0 < δ)
    (hS : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a ≤ δ → ∫ y in a..b, H y ≤ S)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (dec : ∀ m : ℕ, ∀ y ∈ Icc a 1, a + m * δ ≤ y → W y ≤ 3 / (1 + (m : ℝ)) ^ 2) :
    ∫ y in a..1, H y * W y ≤ 6 * S := by
  have S0 : 0 ≤ S := by
    have := hS a ha a ha le_rfl (by linarith)
    rwa [integral_same] at this
  set P : ℕ → ℝ := fun m => min 1 (a + m * δ) with hP
  have PI : ∀ m, P m ∈ Icc (0 : ℝ) 1 := fun m => by
    refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) δ0.le
    linarith [ha.1]
  have Pa : ∀ m, a ≤ P m := fun m => le_min ha.2 (by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) δ0.le
    linarith)
  have P0 : P 0 = a := by simp [hP, ha.2]
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / δ)
  have PN : P N = 1 := by
    refine min_eq_left ?_
    rw [div_le_iff₀ δ0] at hN
    linarith [ha.1]
  have mono : ∀ m, P m ≤ P (m + 1) := fun m => by
    simp only [hP]
    refine min_le_min_left _ ?_
    push_cast
    linarith
  have int : ∀ m, IntervalIntegrable (fun y => H y * W y) volume (P m) (P (m + 1)) := fun m =>
    (hH _ (PI m) _ (PI (m + 1))).mul_continuousOn hW.continuousOn
  have split := sum_integral_adjacent_intervals (n := N) (a := P) (μ := volume)
    (f := fun y => H y * W y) fun m _ => int m
  rw [P0, PN] at split
  rw [← split]
  have each : ∀ m ∈ Finset.range N,
      ∫ y in P m..P (m + 1), H y * W y ≤ 3 * S * (1 / (1 + (m : ℝ)) ^ 2) := by
    intro m _
    have h1 : ∫ y in P m..P (m + 1), H y * W y
        ≤ ∫ y in P m..P (m + 1), H y * (3 / (1 + (m : ℝ)) ^ 2) := by
      refine integral_mono_on_of_le_Ioo (mono m) (int m)
        ((hH _ (PI m) _ (PI (m + 1))).mul_const _) fun y hy => ?_
      have hy1 : y ≤ 1 := hy.2.le.trans (PI (m + 1)).2
      have lt1 : a + m * δ < 1 := by
        by_contra h
        rw [not_lt] at h
        have : P m = 1 := min_eq_left h
        linarith [hy.1]
      have ey : P m = a + m * δ := min_eq_right lt1.le
      have low : a + m * δ ≤ y := ey ▸ hy.1.le
      refine mul_le_mul_of_nonneg_left (dec m y ⟨(Pa m).trans hy.1.le, hy1⟩ low)
        (H0 y ⟨(PI m).1.trans hy.1.le, hy1⟩)
    have len : P (m + 1) - P m ≤ δ := by
      simp only [hP]
      push_cast
      rcases le_total 1 (a + m * δ) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
        linarith
      · rw [min_eq_right h]
        linarith [min_le_right 1 (a + (m + 1) * δ)]
    have h2 := hS _ (PI m) _ (PI (m + 1)) (mono m) len
    rw [intervalIntegral.integral_mul_const] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_)
    ring
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_sq_le N) (by linarith)).trans_eq ?_
  ring

lemma shell_left {H W : ℝ → ℝ} (hW : Continuous W)
    (hH : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, IntervalIntegrable H volume a b)
    (H0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ H y) {δ S : ℝ} (δ0 : 0 < δ)
    (hS : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a ≤ δ → ∫ y in a..b, H y ≤ S)
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (dec : ∀ m : ℕ, ∀ y ∈ Icc 0 b, y ≤ b - m * δ → W y ≤ 3 / (1 + (m : ℝ)) ^ 2) :
    ∫ y in (0 : ℝ)..b, H y * W y ≤ 6 * S := by
  have flip : ∀ x ∈ Icc (0 : ℝ) 1, 1 - x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := shell_right (H := fun y => H (1 - y)) (W := fun y => W (1 - y)) (by fun_prop)
    (fun a ha c hc => by
      have i := (hH _ (flip a ha) _ (flip c hc)).comp_sub_left 1
      simpa using i)
    (fun y hy => H0 _ (flip y hy)) (δ := δ) (S := S) δ0
    (fun a ha c hc hac hl => by
      rw [integral_comp_sub_left H 1]
      exact hS _ (flip c hc) _ (flip a ha) (by linarith) (by linarith))
    (a := 1 - b) (flip b hb)
    (fun m y hy h => dec m (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (by linarith))
  rw [integral_comp_sub_left (fun y => H y * W y) 1] at h
  simpa using h

/-! ### The change of radius -/

/-- `u = a'(j) / a(j)` at `j = n t`. -/
noncomputable def ufun {w : ℝ} (M : Mult w) (n : ℕ) (t : ℝ) : ℝ :=
  -M.ρ₁ (n * t) / (1 - M.ρ (n * t))

/-- The changed radius `T(t)`. -/
noncomputable def Tfun {w : ℝ} (M : Mult w) (n : ℕ) (t : ℝ) : ℝ := Tt t (ufun M n t)

/-- The derivative of `u`. -/
noncomputable def ufun' {w : ℝ} (M : Mult w) (n : ℕ) (t : ℝ) : ℝ :=
  n * (-M.ρ₂ (n * t) * (1 - M.ρ (n * t)) - M.ρ₁ (n * t) ^ 2) / (1 - M.ρ (n * t)) ^ 2

/-- The derivative of `T`. -/
noncomputable def Tfun' {w : ℝ} (M : Mult w) (n : ℕ) (t : ℝ) : ℝ :=
  exp (2 * ufun M n t) * (1 + 2 * t * (1 - t) * ufun' M n t)
    / (1 - t + t * exp (2 * ufun M n t)) ^ 2

lemma abs_Tt_sub_le {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : 24 * |u| ≤ 1) {N : ℕ} :
    |N * Tt t u - N * t| ≤ 3 * N * |u| := by
  have D0 : 0 < 1 - t + t * exp (2 * u) := Tt_den_pos ht.1 ht.2 u
  have num : |exp (2 * u) - 1| ≤ 4 * |u| := by
    have x1 : |2 * u| ≤ 1 := by
      rw [abs_mul, abs_two]; linarith only [hu, abs_nonneg u]
    have a := abs_exp_sub_one_le x1
    rw [abs_mul, abs_two] at a
    linarith only [a]
  have diff : |Tt t u - t| ≤ 3 * |u| := by
    set D := 1 - t + t * exp (2 * u) with hD
    have e : Tt t u - t = t * (1 - t) * (exp (2 * u) - 1) / D := by
      rw [Tt, ← hD, eq_div_iff D0.ne', sub_mul, div_mul_cancel₀ _ D0.ne', hD]
      ring
    have t4 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    have t4' : t * (1 - t) ≤ 1 / 4 := by nlinarith only [sq_nonneg (t - 1 / 2)]
    have Dh : 1 / 2 ≤ D := by
      have a : exp (-(2 * |u|)) ≤ exp (2 * u) :=
        exp_le_exp.2 (by linarith only [neg_abs_le u])
      have b : exp (-(2 * |u|)) ≤ 1 := exp_le_one_iff.2 (by linarith only [abs_nonneg u])
      have c := mul_le_mul_of_nonneg_left a ht.1
      have d := mul_le_mul_of_nonneg_left b (sub_nonneg.2 ht.2)
      have := add_one_le_exp (-(2 * |u|))
      rw [hD]; linarith only [c, d, this, hu]
    rw [e, abs_div, abs_of_pos D0, div_le_iff₀ D0, abs_mul, abs_of_nonneg t4]
    refine (mul_le_mul t4' num (abs_nonneg _) (by norm_num)).trans ?_
    have := mul_le_mul_of_nonneg_left Dh (show 0 ≤ 3 * |u| by positivity)
    linarith only [this, abs_nonneg u]
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg N)).trans_eq ?_
  ring

lemma change_of_radius {w : ℝ} (M : Mult w) (hn : 1 ≤ n) (hw : 100 * √n ≤ w) (hwn : w ≤ n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hμ : M.ρ (n * t) ≤ 1 / 2) :
    HasDerivAt (Tfun M n) (Tfun' M n t) t ∧
      |Tfun' M n t - 1| ≤ 100 * (n / w ^ 2) * M.ρ (n * t) ∧
      |Tfun' M n t - 1| ≤ 1 / 2 ∧
      |n * Tfun M n t - n * t| ≤ w ∧ Tfun M n t ∈ Icc (0 : ℝ) 1 ∧
      |Tfun' M n t - 1| ≤ 12 * |ufun M n t| + 52 * (n / w ^ 2) * M.ρ (n * t) ^ 2 := by
  have hs := sqrt_n_pos hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have s1 : 1 ≤ √(n : ℝ) := one_le_sqrt.2 hn'
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have w100 : 100 ≤ w := le_trans (by linarith) hw
  have nw : (10000 : ℝ) * n ≤ w ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hw 2
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)] at this
    linarith
  set μ := M.ρ (n * t) with hμd
  have μ0 : 0 < μ := M.pos _
  have a0 : 0 < 1 - μ := by linarith
  have h1 : |M.ρ₁ (n * t)| ≤ 2 * μ / w := M.bound1 _
  have h2 : |M.ρ₂ (n * t)| ≤ 18 * μ ^ 2 / w ^ 2 := M.bound2 _
  set u := ufun M n t with hu
  set u' := ufun' M n t with hu'
  have half : 1 / 2 ≤ 1 - μ := by linarith
  have ub : |u| ≤ 4 * μ / w := by
    rw [hu, ufun, ← hμd, abs_div, abs_neg, abs_of_pos a0, div_le_iff₀ a0]
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left half (show 0 ≤ 4 * μ / w by positivity)
    have e : 4 * μ / w * (1 / 2) = 2 * μ / w := by ring
    linarith
  have ub' : |u'| ≤ 52 * n * μ ^ 2 / w ^ 2 := by
    have q : (1 : ℝ) / 4 ≤ (1 - μ) ^ 2 := by nlinarith
    rw [hu', ufun', ← hμd, abs_div, abs_of_pos (pow_pos a0 2), div_le_iff₀ (pow_pos a0 2),
      abs_mul, Nat.abs_cast]
    have a : |-M.ρ₂ (n * t) * (1 - μ) - M.ρ₁ (n * t) ^ 2|
        ≤ |M.ρ₂ (n * t)| * (1 - μ) + |M.ρ₁ (n * t)| ^ 2 := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_neg, abs_of_pos a0, abs_pow]
    have b : |M.ρ₂ (n * t)| * (1 - μ) ≤ 36 * μ ^ 2 / w ^ 2 * (1 - μ) ^ 2 := by
      have c := mul_le_mul_of_nonneg_right h2 a0.le
      have d := mul_le_mul_of_nonneg_left half (show 0 ≤ 36 * μ ^ 2 / w ^ 2 * (1 - μ) by
        positivity)
      have e1 : 36 * μ ^ 2 / w ^ 2 * (1 - μ) * (1 / 2) = 18 * μ ^ 2 / w ^ 2 * (1 - μ) := by ring
      have e2 : 36 * μ ^ 2 / w ^ 2 * (1 - μ) * (1 - μ) = 36 * μ ^ 2 / w ^ 2 * (1 - μ) ^ 2 := by
        ring
      linarith
    have c : |M.ρ₁ (n * t)| ^ 2 ≤ 16 * μ ^ 2 / w ^ 2 * (1 - μ) ^ 2 := by
      have d := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have e := mul_le_mul_of_nonneg_left q (show 0 ≤ 16 * μ ^ 2 / w ^ 2 by positivity)
      have e1 : (2 * μ / w) ^ 2 = 16 * μ ^ 2 / w ^ 2 * (1 / 4) := by ring
      linarith
    have := mul_le_mul_of_nonneg_left (a.trans (add_le_add b c)) (Nat.cast_nonneg (α := ℝ) n)
    refine this.trans_eq ?_
    ring
  -- derivatives
  have inner : HasDerivAt (fun t : ℝ => (n : ℝ) * t) n t := by
    simpa using (hasDerivAt_id t).const_mul (n : ℝ)
  have du : HasDerivAt (ufun M n) u' t := by
    have a := ((M.der2 _).comp t inner).neg
    have b := ((M.der1 _).comp t inner).const_sub 1
    refine (a.div b (by rw [Function.comp, ← hμd]; exact a0.ne')).congr_deriv ?_
    rw [hu', ufun']
    simp only [Pi.neg_apply, Function.comp]
    congr 1
    ring
  have D0 : 0 < 1 - t + t * exp (2 * u) := Tt_den_pos ht.1 ht.2 u
  have dT : HasDerivAt (Tfun M n) (Tfun' M n t) t := by
    have e : HasDerivAt (fun t => exp (2 * ufun M n t)) (exp (2 * u) * (2 * u')) t :=
      (du.const_mul 2).exp
    have a := (hasDerivAt_id t).mul e
    have b := (((hasDerivAt_id t).const_sub 1).add a)
    refine (a.div b D0.ne').congr_deriv ?_
    rw [Tfun', ← hu, ← hu']
    simp only [Pi.add_apply, Pi.mul_apply, id_eq, ← hu]
    congr 1
    ring
  -- sizes
  have u1 : |u| ≤ 4 / w := ub.trans (by
    refine div_le_div_of_nonneg_right ?_ hw0.le
    linarith)
  have u24 : 24 * |u| ≤ 1 := by
    have : 4 / w ≤ 4 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) w100
    linarith
  set D := 1 - t + t * exp (2 * u) with hD
  have Dlo : exp (-(2 * |u|)) ≤ D := by
    have a : exp (-(2 * |u|)) ≤ exp (2 * u) := exp_le_exp.2 (by linarith [neg_abs_le u])
    have b : exp (-(2 * |u|)) ≤ 1 := exp_le_one_iff.2 (by linarith [abs_nonneg u])
    have c := mul_le_mul_of_nonneg_left a ht.1
    have d := mul_le_mul_of_nonneg_left b (sub_nonneg.2 ht.2)
    rw [hD]; linarith
  have Dhi : D ≤ exp (2 * |u|) := by
    have a : exp (2 * u) ≤ exp (2 * |u|) := exp_le_exp.2 (by linarith [le_abs_self u])
    have b : 1 ≤ exp (2 * |u|) := one_le_exp (by positivity)
    have c := mul_le_mul_of_nonneg_left a ht.1
    have d := mul_le_mul_of_nonneg_left b (sub_nonneg.2 ht.2)
    rw [hD]; linarith
  set A := exp (2 * u) / D ^ 2 with hA
  have A0 : 0 < A := div_pos (exp_pos _) (pow_pos D0 2)
  have Ahi : A ≤ exp (6 * |u|) := by
    rw [hA, div_le_iff₀ (pow_pos D0 2)]
    have a := pow_le_pow_left₀ (exp_pos _).le Dlo 2
    have b := mul_le_mul_of_nonneg_left a (exp_pos (6 * |u|)).le
    refine le_trans ?_ b
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    linarith [le_abs_self u]
  have Alo : exp (-(6 * |u|)) ≤ A := by
    rw [hA, le_div_iff₀ (pow_pos D0 2)]
    have a := pow_le_pow_left₀ D0.le Dhi 2
    have b := mul_le_mul_of_nonneg_left a (exp_pos (-(6 * |u|))).le
    refine b.trans ?_
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    linarith [neg_abs_le u]
  have A1 : |A - 1| ≤ 12 * |u| := by
    have x1 : abs (6 * |u|) ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg u]
    have a := abs_exp_sub_one_le x1
    have b := abs_exp_sub_one_le (x := -(6 * |u|)) (by rwa [abs_neg])
    rw [abs_neg] at b
    rw [abs_of_nonneg (by positivity : 0 ≤ 6 * |u|)] at a b
    rw [abs_le]
    constructor <;> linarith [(abs_le.1 a).2, (abs_le.1 b).1]
  have A48 : |A - 1| ≤ 48 * μ / w := by
    refine A1.trans ?_
    have e : 48 * μ / w = 12 * (4 * μ / w) := by ring
    linarith
  have A2 : A ≤ 2 := by
    have := (abs_le.1 A1).2
    linarith [abs_nonneg u]
  have tt : 0 ≤ 2 * t * (1 - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  have tt' : 2 * t * (1 - t) ≤ 1 / 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have eT : Tfun' M n t - 1 = (A - 1) + A * (2 * t * (1 - t) * u') := by
    rw [Tfun', ← hu, ← hu', ← hD, hA]; ring
  have v : |2 * t * (1 - t) * u'| ≤ 26 * n * μ ^ 2 / w ^ 2 := by
    rw [abs_mul, abs_of_nonneg tt]
    refine (mul_le_mul tt' ub' (abs_nonneg _) (by norm_num)).trans_eq ?_
    ring
  have sharp : |Tfun' M n t - 1| ≤ 12 * |u| + 52 * (n / w ^ 2) * μ ^ 2 := by
    rw [eT]
    refine (abs_add_le _ _).trans (add_le_add A1 ?_)
    rw [abs_mul, abs_of_pos A0]
    refine (mul_le_mul A2 v (abs_nonneg _) (by norm_num)).trans_eq ?_
    ring
  have bound : |Tfun' M n t - 1| ≤ 100 * (n / w ^ 2) * μ := by
    have p : |A * (2 * t * (1 - t) * u')| ≤ 52 * (n / w ^ 2) * μ := by
      rw [abs_mul, abs_of_pos A0]
      refine (mul_le_mul A2 v (abs_nonneg _) (by norm_num)).trans ?_
      have μ2 : μ ^ 2 ≤ μ := by nlinarith
      have := mul_le_mul_of_nonneg_left μ2 (show (0 : ℝ) ≤ 52 * (n / w ^ 2) by positivity)
      have e : 2 * (26 * n * μ ^ 2 / w ^ 2) = 52 * (n / w ^ 2) * μ ^ 2 := by ring
      linarith
    have q : 48 * μ / w ≤ 48 * (n / w ^ 2) * μ := by
      have a : 1 / w ≤ n / w ^ 2 := by
        rw [div_le_div_iff₀ hw0 (pow_pos hw0 2), one_mul, sq]
        exact mul_le_mul_of_nonneg_right hwn hw0.le
      have := mul_le_mul_of_nonneg_left a (show 0 ≤ 48 * μ by positivity)
      have e1 : 48 * μ * (1 / w) = 48 * μ / w := by ring
      have e2 : 48 * μ * (n / w ^ 2) = 48 * (n / w ^ 2) * μ := by ring
      linarith
    rw [eT]
    refine (abs_add_le _ _).trans ?_
    linarith
  have nw' : (n : ℝ) / w ^ 2 ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ (pow_pos hw0 2) (by norm_num)]
    linarith
  refine ⟨dT, bound, ?_, ?_, Tt_mem ht.1 ht.2 _, sharp⟩
  · refine bound.trans ?_
    have μ1 : μ ≤ 1 := M.le_one _
    have := mul_le_mul nw' μ1 μ0.le (by norm_num)
    linarith
  · refine (abs_Tt_sub_le ht u24).trans ?_
    have μ1 : μ ≤ 1 := M.le_one _
    have := mul_le_mul_of_nonneg_left (ub.trans (show 4 * μ / w ≤ 4 / w from
      div_le_div_of_nonneg_right (by linarith only [μ1]) hw0.le))
      (show (0 : ℝ) ≤ 3 * n by positivity)
    have e : (3 : ℝ) * n * (4 / w) = 12 * n / w := by ring
    have f : (12 : ℝ) * n / w ≤ w := by
      rw [div_le_iff₀ hw0, ← sq]
      linarith only [nw, hn']
    linarith only [this, e, f]

/-- The inverse change of radius on an interval where the multiplier is small,
estimate (16) before summation. -/
lemma integral_comp_Tfun_le {w : ℝ} (M : Mult w) (hn : 1 ≤ n) (hw : 100 * √n ≤ w)
    (hwn : w ≤ n) {p : ℂ[X]} (h0 : p ≠ 0) (hdeg : p.natDegree ≤ n)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1) {a b : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hμ : ∀ t ∈ Icc a b, M.ρ (n * t) ≤ 1 / 2) :
    IntervalIntegrable (fun t => Hp n p (Tfun M n t)) volume a b ∧
      Tfun M n a ≤ Tfun M n b ∧
      ∫ t in a..b, Hp n p (Tfun M n t)
        ≤ (∫ y in Tfun M n a..Tfun M n b, Hp n p y)
          + 2400 * (n / w ^ 2) * ∫ y in Tfun M n a..Tfun M n b, Hp n p y * M.ρ (n * y) := by
  have sub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have cr := fun t (ht : t ∈ Icc a b) => change_of_radius M hn hw hwn (sub ht) (hμ t ht)
  have hw0 : 0 < w := lt_of_lt_of_le (by have := sqrt_n_pos hn; positivity) hw
  have cont : ContinuousOn (Tfun M n) (Icc a b) := fun t ht =>
    (cr t ht).1.continuousAt.continuousWithinAt
  have d2 : ∀ t ∈ Icc a b, 1 / 2 ≤ Tfun' M n t ∧ Tfun' M n t ≤ 3 / 2 := fun t ht => by
    have := abs_le.1 (cr t ht).2.2.1
    constructor <;> linarith [this.1, this.2]
  have mono : StrictMonoOn (Tfun M n) (Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) cont
      (fun t ht => (cr t (interior_subset ht)).1.hasDerivWithinAt) fun t ht => ?_
    have := (d2 t (interior_subset ht)).1
    linarith
  have Tab : Tfun M n a ≤ Tfun M n b := mono.monotoneOn (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab) hab
  have img : Tfun M n '' Icc a b = Icc (Tfun M n a) (Tfun M n b) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hab cont)
    rintro y ⟨t, ht, rfl⟩
    exact ⟨mono.monotoneOn (left_mem_Icc.2 hab) ht ht.1,
      mono.monotoneOn ht (right_mem_Icc.2 hab) ht.2⟩
  have Ta : Tfun M n a ∈ Icc (0 : ℝ) 1 := (cr a (left_mem_Icc.2 hab)).2.2.2.2.1
  have Tb : Tfun M n b ∈ Icc (0 : ℝ) 1 := (cr b (right_mem_Icc.2 hab)).2.2.2.2.1
  have der : ∀ t ∈ Icc a b, HasDerivWithinAt (Tfun M n) (Tfun' M n t) (Icc a b) t :=
    fun t ht => (cr t ht).1.hasDerivWithinAt
  set H := Hp n p with hH
  set W : ℝ → ℝ := fun y => M.ρ (n * y) with hW
  have Wc : Continuous W := continuous_iff_continuousAt.2 fun y =>
    ((M.der1 _).continuousAt).comp (f := fun y : ℝ => (n : ℝ) * y) (by fun_prop)
  have iH : IntegrableOn H (Icc (Tfun M n a) (Tfun M n b)) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le Tab]
    exact intervalIntegrable_Hp h0 hdeg Ta Tb
  have iHW : IntegrableOn (fun y => H y * W y) (Icc (Tfun M n a) (Tfun M n b)) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le Tab]
    exact (intervalIntegrable_Hp h0 hdeg Ta Tb).mul_continuousOn Wc.continuousOn
  have pull : ∀ g : ℝ → ℝ, IntegrableOn g (Icc (Tfun M n a) (Tfun M n b)) →
      IntegrableOn (fun t => |Tfun' M n t| * g (Tfun M n t)) (Icc a b) ∧
      ∫ t in Icc a b, |Tfun' M n t| * g (Tfun M n t)
        = ∫ y in Icc (Tfun M n a) (Tfun M n b), g y := by
    intro g hg
    rw [← img] at hg ⊢
    exact ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc der
      mono.injOn g).1 hg,
      (integral_image_eq_integral_abs_deriv_smul measurableSet_Icc der mono.injOn g).symm⟩
  obtain ⟨i1, e1⟩ := pull H iH
  obtain ⟨i2, e2⟩ := pull _ iHW
  have meas : Measurable (Tfun' M n) := by
    have m1 : Measurable M.ρ := (continuous_iff_continuousAt.2 fun z =>
      (M.der1 z).continuousAt).measurable
    have m2 : Measurable M.ρ₁ := (continuous_iff_continuousAt.2 fun z =>
      (M.der2 z).continuousAt).measurable
    have m3 : Measurable M.ρ₂ := M.cont2.measurable
    unfold Tfun' ufun' ufun
    fun_prop
  have iT : IntegrableOn (fun t => H (Tfun M n t)) (Icc a b) := by
    have := i1.bdd_mul (c := 2) (f := fun t => |Tfun' M n t|⁻¹)
      (meas.norm.inv.aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall fun t ht => by
          have := (d2 t ht).1
          rw [norm_inv, Real.norm_eq_abs, abs_abs, abs_of_pos (by linarith),
            inv_le_comm₀ (by linarith) two_pos]
          linarith))
    refine IntegrableOn.congr_fun (this : IntegrableOn _ _ _) (fun t ht => ?_) measurableSet_Icc
    have := (d2 t ht).1
    have : |Tfun' M n t| ≠ 0 := (abs_pos.2 (by linarith : Tfun' M n t ≠ 0)).ne'
    exact inv_mul_cancel_left₀ this _
  have iv : IntervalIntegrable (fun t => H (Tfun M n t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 iT
  refine ⟨iv, Tab, ?_⟩
  have point : ∀ t ∈ Icc a b, H (Tfun M n t) ≤ |Tfun' M n t| * H (Tfun M n t)
      + 2400 * (n / w ^ 2) * (|Tfun' M n t| * (H (Tfun M n t) * W (Tfun M n t))) := by
    intro t ht
    have h := cr t ht
    have Hn : 0 ≤ H (Tfun M n t) := Hp_nonneg hp h.2.2.2.2.1
    have d := d2 t ht
    have pos : 0 < Tfun' M n t := by linarith [d.1]
    rw [abs_of_pos pos]
    have g : M.ρ (n * t) ≤ 12 * W (Tfun M n t) := by
      have gr := M.growth (n * t) (n * Tfun M n t)
      have q : |n * t - n * Tfun M n t| / w ≤ 1 := by
        rw [abs_sub_comm, div_le_one hw0]
        exact h.2.2.2.1
      have := pow_le_pow_left₀ (by positivity)
        (show 1 + |n * t - n * Tfun M n t| / w ≤ 2 by linarith) 2
      refine (gr.trans (mul_le_mul_of_nonneg_left this
        (mul_nonneg (by norm_num) (M.pos _).le))).trans_eq ?_
      simp only [hW]; ring
    have W0 : 0 ≤ W (Tfun M n t) := (M.pos _).le
    have k : 1 - Tfun' M n t ≤ 100 * (n / w ^ 2) * (12 * W (Tfun M n t)) := by
      have := (abs_le.1 h.2.1).1
      have := mul_le_mul_of_nonneg_left g (show (0 : ℝ) ≤ 100 * (n / w ^ 2) by positivity)
      linarith
    have k1 := mul_le_mul_of_nonneg_right k Hn
    have k2 := mul_le_mul_of_nonneg_left d.1
      (show (0 : ℝ) ≤ 2400 * (n / w ^ 2) * (H (Tfun M n t) * W (Tfun M n t)) by positivity)
    nlinarith
  rw [integral_of_le hab, integral_of_le Tab, integral_of_le Tab, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  have s := setIntegral_mono_on (μ := volume) iT (i1.add (i2.const_mul (2400 * (n / w ^ 2))))
    measurableSet_Icc fun t ht => point t ht
  refine s.trans_eq ?_
  rw [integral_add' i1 (i2.const_mul _), MeasureTheory.integral_const_mul, e1, e2]

end SphericalCapDiscrepancy
