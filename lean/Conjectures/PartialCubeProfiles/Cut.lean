import Conjectures.PartialCubeProfiles.OccTest
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Logarithmic cutoffs

Cutoffs whose gradients are spread over many scales cost little against a density of quadratic
growth. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ}

lemma gsq_nonneg (φ : Eu d → ℝ) (x : Eu d) : 0 ≤ gsq φ x := Finset.sum_nonneg fun _ _ => by positivity

lemma gsq_cont {φ : Eu d → ℝ} (h : Smooth φ) : Continuous (gsq φ) := by
  have h1 : ∀ i, Continuous (pd i φ) := fun i => (pd_smooth h i).continuous
  unfold gsq; fun_prop

lemma gsq_zero {φ : Eu d → ℝ} {x : Eu d} (h : x ∉ tsupport φ) : gsq φ x = 0 := by
  have h1 : ∀ i, pd i φ x = 0 := fun i => image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_pd φ i h')
  simp [gsq, h1]

lemma gsq_supp {φ : Eu d → ℝ} (h : HasCompactSupport φ) : HasCompactSupport (gsq φ) :=
  h.mono' fun x hx => by
    by_contra h'; exact hx (gsq_zero h')

lemma Smooth.diff {φ : Eu d → ℝ} (h : Smooth φ) (x : Eu d) : DifferentiableAt ℝ φ x :=
  h.differentiable (by simp) x

lemma pd_mul {φ ψ : Eu d → ℝ} {x : Eu d} (h : DifferentiableAt ℝ φ x) (h' : DifferentiableAt ℝ ψ x)
    (i : Fin d) : pd i (fun y => φ y * ψ y) x = φ x * pd i ψ x + ψ x * pd i φ x := by
  simp only [pd]; rw [fderiv_fun_mul h h']; simp

lemma pd_comp {φ : Eu d → ℝ} {g : ℝ → ℝ} {g' : ℝ} {x : Eu d} (h : DifferentiableAt ℝ φ x)
    (hg : HasDerivAt g g' (φ x)) (i : Fin d) : pd i (fun y => g (φ y)) x = g' * pd i φ x := by
  have := (hg.comp_hasFDerivAt x h.hasFDerivAt).fderiv
  simp only [pd]; rw [show (fun y => g (φ y)) = g ∘ φ from rfl, this]; simp

lemma pd_sum {ι : Type*} (S : Finset ι) {φ : ι → Eu d → ℝ} {x : Eu d}
    (h : ∀ j ∈ S, DifferentiableAt ℝ (φ j) x) (i : Fin d) :
    pd i (fun y => ∑ j ∈ S, φ j y) x = ∑ j ∈ S, pd i (φ j) x := by
  simp only [pd]; rw [fderiv_fun_sum h]; simp

lemma pd_scale {φ : Eu d → ℝ} (h : Smooth φ) (a : ℝ) (i : Fin d) (x : Eu d) :
    pd i (fun y => φ (a • y)) x = a * pd i φ (a • x) := by
  have h1 : HasFDerivAt (fun y : Eu d => a • y) (a • ContinuousLinearMap.id ℝ (Eu d)) x :=
    (hasFDerivAt_id x).const_smul a
  have := ((h.diff (a • x)).hasFDerivAt.comp x h1).fderiv
  simp only [pd]; rw [show (fun y => φ (a • y)) = φ ∘ fun y => a • y from rfl, this]; simp

lemma sq_sum_disj {ι : Type*} [DecidableEq ι] (S : Finset ι) {a : ι → ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i * a j = 0) : (∑ i ∈ S, a i) ^ 2 = ∑ i ∈ S, a i ^ 2 := by
  rw [pow_two, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i (fun j hj hij => h i hi j hj (Ne.symm hij)) (fun h' => absurd hi h')]; ring

/-- A smooth function equal to one on the unit ball and to zero outside the ball of radius two. -/
noncomputable def chi (d : ℕ) : Eu d → ℝ := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : Eu d))

lemma chi_smooth : Smooth (chi d) := ContDiffBump.contDiff _
lemma chi_nonneg (x : Eu d) : 0 ≤ chi d x := ContDiffBump.nonneg' _ x
lemma chi_le_one (x : Eu d) : chi d x ≤ 1 := ContDiffBump.le_one _
lemma chi_one {x : Eu d} (h : ‖x‖ ≤ 1) : chi d x = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by simpa using h)
lemma chi_tsupp : tsupport (chi d) = Metric.closedBall 0 2 := ContDiffBump.tsupport_eq _
lemma chi_zero {x : Eu d} (h : 2 ≤ ‖x‖) : chi d x = 0 := ContDiffBump.zero_of_le_dist _ (by simpa using h)

lemma gsq_chi {x : Eu d} (h : ‖x‖ < 1 ∨ 2 < ‖x‖) (i : Fin d) : pd i (chi d) x = 0 := by
  rcases h with h | h
  · have : chi d =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0 : Eu d) 1 by simpa using h)] with y hy
      exact chi_one (by simpa using (Metric.mem_ball.1 hy).le)
    simp only [pd]; rw [this.fderiv_eq]; simp
  · refine image_eq_zero_of_notMem_tsupport fun h' => ?_
    have := tsupport_pd _ _ h'
    rw [chi_tsupp] at this
    exact absurd (by simpa using this) (not_le.2 h)

/-- The cutoff at scale `L`. -/
noncomputable def chiL (L : ℝ) (x : Eu d) : ℝ := chi d (L⁻¹ • x)

lemma chiL_smooth (L : ℝ) : Smooth (chiL (d := d) L) := chi_smooth.comp (contDiff_const_smul _)

lemma norm_inv_smul {L : ℝ} (hL : 0 < L) (x : Eu d) : ‖L⁻¹ • x‖ = ‖x‖ / L := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring

lemma chiL_one {L : ℝ} (hL : 0 < L) {x : Eu d} (h : ‖x‖ ≤ L) : chiL L x = 1 :=
  chi_one (by rw [norm_inv_smul hL]; exact (div_le_one hL).2 h)

lemma chiL_zero {L : ℝ} (hL : 0 < L) {x : Eu d} (h : 2 * L ≤ ‖x‖) : chiL L x = 0 :=
  chi_zero (by rw [norm_inv_smul hL]; exact (le_div_iff₀ hL).2 h)

lemma chiL_supp {L : ℝ} (hL : 0 < L) : HasCompactSupport (chiL (d := d) L) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (2 * L)) fun x hx =>
    chiL_zero hL (by simpa using (not_le.1 fun h => hx (by simpa using h)).le)

lemma pd_chiL {L : ℝ} (i : Fin d) (x : Eu d) : pd i (chiL L) x = L⁻¹ * pd i (chi d) (L⁻¹ • x) :=
  pd_scale chi_smooth _ i x

/-- The logarithmic cutoff. -/
noncomputable def lc (T : ℕ) (x : Eu d) : ℝ := ∑ j ∈ Finset.range T, (T : ℝ)⁻¹ * chiL (4 ^ j) x

lemma lc_smooth (T : ℕ) : Smooth (lc (d := d) T) :=
  ContDiff.sum fun _ _ => contDiff_const.mul (chiL_smooth _)

lemma lc_nonneg (T : ℕ) (x : Eu d) : 0 ≤ lc T x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (chi_nonneg _)

lemma lc_le_one (T : ℕ) (x : Eu d) : lc T x ≤ 1 := by
  rcases Nat.eq_zero_or_pos T with h | h
  · simp [h, lc]
  · refine (Finset.sum_le_sum (g := fun _ => (T : ℝ)⁻¹) fun j _ =>
      mul_le_of_le_one_right (by positivity) (chi_le_one _)).trans ?_
    have : (T : ℝ) ≠ 0 := by positivity
    simp [this]

lemma lc_supp (T : ℕ) : HasCompactSupport (lc (d := d) T) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (2 * 4 ^ T)) fun x hx => by
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 : 2 * 4 ^ T ≤ ‖x‖ := by simpa using (not_le.1 fun h => hx (by simpa using h)).le
    have h2 : (4 : ℝ) ^ j ≤ 4 ^ T := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hj).le
    rw [chiL_zero (by positivity) (by linarith), mul_zero]

lemma lc_tendsto (x : Eu d) : Tendsto (fun T => lc T x) atTop (𝓝 1) := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 4)
  have h1 : Tendsto (fun T : ℕ => 1 - (J : ℝ) * (T : ℝ)⁻¹) atTop (𝓝 (1 - J * 0)) :=
    (tendsto_inv_atTop_nhds_zero_nat.const_mul _).const_sub _
  rw [mul_zero, sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun T => lc_le_one T x)
  filter_upwards [eventually_gt_atTop J] with T hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_le J).trans_lt hT
  have h2 : ∑ j ∈ Finset.range T, (if J ≤ j then (T : ℝ)⁻¹ else 0) ≤ lc T x := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · rw [chiL_one (by positivity) (hJ.le.trans (pow_le_pow_right₀ (by norm_num) h)), mul_one]
    · exact mul_nonneg (by positivity) (chi_nonneg _)
  refine le_trans (le_of_eq ?_) h2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : ((Finset.range T).filter fun j => J ≤ j).card = T - J := by
    rw [show (Finset.range T).filter (fun j => J ≤ j) = Finset.Ico J T by ext; simp [and_comm]]; simp
  rw [this, Nat.cast_sub hT.le]; field_simp

/-- A bound for the gradient of the basic cutoff. -/
lemma exists_chi_bound (d : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Eu d, gsq (chi d) x ≤ M := by
  obtain ⟨M, h0, h⟩ := bdd_of_supp (gsq_cont (chi_smooth (d := d)))
    (gsq_supp (HasCompactSupport.intro (isCompact_closedBall 0 2) fun x hx =>
      chi_zero (by simpa using (not_le.1 fun h => hx (by simpa using h)).le)))
  exact ⟨M, h0, fun x => (le_abs_self _).trans (h x)⟩

/-- The gradient bound of the basic cutoff. -/
noncomputable def chiM (d : ℕ) : ℝ := (exists_chi_bound d).choose
lemma chiM_nonneg : 0 ≤ chiM d := (exists_chi_bound d).choose_spec.1
lemma gsq_chi_le (x : Eu d) : gsq (chi d) x ≤ chiM d := (exists_chi_bound d).choose_spec.2 x

lemma gsq_lc (T : ℕ) (x : Eu d) : gsq (lc T) x ≤
    ∑ j ∈ Finset.range T, (T : ℝ)⁻¹ ^ 2 * (chiM d * ((4 : ℝ) ^ j)⁻¹ ^ 2 *
      indicator (Metric.ball 0 (3 * 4 ^ j)) 1 x) := by
  have h1 : ∀ i, pd i (lc T) x = ∑ j ∈ Finset.range T, (T : ℝ)⁻¹ * (((4 : ℝ) ^ j)⁻¹ * pd i (chi d) (((4 : ℝ) ^ j)⁻¹ • x)) := by
    intro i
    unfold lc
    rw [pd_sum (φ := fun j y => (T : ℝ)⁻¹ * chiL (4 ^ j) y) _ fun j _ => (differentiableAt_const _).mul ((chiL_smooth _).diff x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_mul (differentiableAt_const _) ((chiL_smooth _).diff x), pd_chiL]
    simp [pd]
  have h2 : ∀ i, pd i (lc T) x ^ 2 = ∑ j ∈ Finset.range T, (T : ℝ)⁻¹ ^ 2 * (((4 : ℝ) ^ j)⁻¹ ^ 2 *
      pd i (chi d) (((4 : ℝ) ^ j)⁻¹ • x) ^ 2) := fun i => by
    rw [h1, sq_sum_disj]
    · exact Finset.sum_congr rfl fun j _ => by ring
    · intro j _ l _ hjl
      wlog hlt : j < l generalizing j l
      · rw [mul_comm]; exact this l ‹_› j ‹_› hjl.symm (lt_of_le_of_ne (not_lt.1 hlt) hjl.symm)
      by_cases h : ‖x‖ < 4 ^ l
      · rw [gsq_chi (x := ((4 : ℝ) ^ l)⁻¹ • x) (Or.inl (by
          rw [norm_inv_smul (by positivity)]; exact (div_lt_one (by positivity)).2 h)) i]; ring
      · rw [gsq_chi (x := ((4 : ℝ) ^ j)⁻¹ • x) (Or.inr (by
          rw [norm_inv_smul (by positivity), lt_div_iff₀ (by positivity)]
          have : (4 : ℝ) ^ (j + 1) ≤ 4 ^ l := pow_le_pow_right₀ (by norm_num) hlt
          rw [pow_succ] at this
          have : (0 : ℝ) < 4 ^ j := by positivity
          linarith [not_lt.1 h])) i]; ring
  unfold gsq
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h : x ∈ Metric.ball (0 : Eu d) (3 * 4 ^ j)
  · rw [indicator_of_mem h, Pi.one_apply, mul_one, mul_comm (chiM d)]
    exact mul_le_mul_of_nonneg_left (gsq_chi_le _) (by positivity)
  · rw [indicator_of_notMem h, mul_zero]
    have h3 : 3 * 4 ^ j ≤ ‖x‖ := by simpa using h
    have h4 : 2 < ‖((4 : ℝ) ^ j)⁻¹ • x‖ := by
      have : (0 : ℝ) < 4 ^ j := by positivity
      rw [norm_inv_smul this, lt_div_iff₀ this]; linarith
    rw [Finset.sum_eq_zero fun i _ => by rw [gsq_chi (Or.inr h4) i]; ring, mul_zero]

/-- Quadratic growth of a nonnegative density. -/
structure Grow (μ : Measure (Eu d)) (f : Eu d → ℝ) (A : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  int : ∀ R, IntegrableOn f (Metric.ball 0 R) μ
  le : ∀ R, 1 ≤ R → ∫ x in Metric.ball 0 R, f x ∂μ ≤ A * R ^ 2

lemma Grow.integrable_mul {μ : Measure (Eu d)} {f : Eu d → ℝ} {A : ℝ} (h : Grow μ f A) {φ : Eu d → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) : Integrable (fun x => φ x * f x) μ := by
  obtain ⟨M, _, hM⟩ := bdd_of_supp hφ hc
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
  have h1 : Integrable (fun x => φ x * f x) (μ.restrict (Metric.ball 0 R)) :=
    (h.int R).bdd_mul (c := M) hφ.aestronglyMeasurable (ae_of_all _ hM)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => hR ?_).1 h1
  exact subset_tsupport _ fun h' => hx (by simp [h'])

/-- The cost of the logarithmic cutoff. -/
theorem Grow.lc_cost {μ : Measure (Eu d)} {f : Eu d → ℝ} {A : ℝ} (h : Grow μ f A) {T : ℕ} (hT : 0 < T) :
    ∫ x, gsq (lc T) x * f x ∂μ ≤ 9 * chiM d * A / T := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 : ∀ R, Integrable (fun x => indicator (Metric.ball (0 : Eu d) R) 1 x * f x) μ := fun R => by
    have := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (h.int R)
    refine this.congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Eu d) R
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  have h2 : ∀ R, ∫ x, indicator (Metric.ball (0 : Eu d) R) 1 x * f x ∂μ = ∫ x in Metric.ball 0 R, f x ∂μ := by
    intro R
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Eu d) R
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  calc _ ≤ ∫ x, ∑ j ∈ Finset.range T, (T : ℝ)⁻¹ ^ 2 * (chiM d * ((4 : ℝ) ^ j)⁻¹ ^ 2) *
        (indicator (Metric.ball 0 (3 * 4 ^ j)) 1 x * f x) ∂μ := by
        refine integral_mono (h.integrable_mul (gsq_cont (lc_smooth T)) (gsq_supp (lc_supp T)))
          (integrable_finsetSum _ fun j _ => (h1 _).const_mul _) fun x => ?_
        refine (mul_le_mul_of_nonneg_right (gsq_lc T x) (h.nonneg x)).trans (le_of_eq ?_)
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ Finset.range T, (T : ℝ)⁻¹ ^ 2 * (chiM d * ((4 : ℝ) ^ j)⁻¹ ^ 2) *
        ∫ x in Metric.ball 0 (3 * 4 ^ j), f x ∂μ := by
        rw [integral_finsetSum _ fun j _ => (h1 _).const_mul _]
        exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, h2]
    _ ≤ ∑ j ∈ Finset.range T, (T : ℝ)⁻¹ ^ 2 * (chiM d * ((4 : ℝ) ^ j)⁻¹ ^ 2) * (A * (3 * 4 ^ j) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h.le _ ?_)
          (mul_nonneg (by positivity) (mul_nonneg chiM_nonneg (by positivity)))
        have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
        linarith
    _ = ∑ j ∈ Finset.range T, (T : ℝ)⁻¹ ^ 2 * (9 * chiM d * A) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (4 : ℝ) ^ j ≠ 0 := by positivity
        field_simp; ring
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

end PartialCubeProfiles
