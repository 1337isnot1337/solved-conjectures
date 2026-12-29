import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Entire functions with a holomorphic parameter

The parameter `z` runs through an open set `D` of a finite dimensional complex space. The file has
limits of locally uniformly convergent sequences, the facts about zeros that are usually taken from
the theorems of Hurwitz and Rouché, and the infinite product of Section 4 of the written proof.
-/

open Set Metric Filter Topology

namespace VolterraValues

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Cauchy's estimate for the derivative in a normed space. -/
lemma norm_fderiv_le_of_bound {g : E → G} {x : E} {r M : ℝ} (hr : 0 < r)
    (hg : ∀ y ∈ closedBall x r, DifferentiableAt ℂ g y) (hM : ∀ y ∈ closedBall x r, ‖g y‖ ≤ M) :
    ‖fderiv ℂ g x‖ ≤ M / r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : ∀ t ∈ closedBall (0 : ℂ) (r / ‖v‖), x + t • v ∈ closedBall x r := fun t ht => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (le_div_iff₀ hvn).1 (mem_closedBall_zero_iff.1 ht)
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hd : HasDerivAt (fun t : ℂ => g (x + t • v)) (fderiv ℂ g x v) 0 := by
    have h1 : HasFDerivAt g (fderiv ℂ g x) (x + (0 : ℂ) • v) := by
      rw [zero_smul, add_zero]; exact (hg x hx).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    exact h1.comp_hasDerivAt 0 h2
  have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun t : ℂ => g (x + t • v))
    (c := 0) (R := r / ‖v‖) (C := M) (by positivity) (DifferentiableOn.diffContOnCl fun t ht =>
      ((hg _ (hmem t (closure_ball_subset_closedBall ht))).comp t
        (by fun_prop)).differentiableWithinAt) fun t ht => hM _ (hmem t (sphere_subset_closedBall ht))
  rw [hd.deriv] at h3
  refine h3.trans (le_of_eq ?_)
  field_simp

/-- A series of holomorphic functions with locally uniform summable bounds is holomorphic. -/
lemma differentiableOn_tsum_of_bound [CompleteSpace G] {Ω : Set E} (hΩ : IsOpen Ω)
    {g : ℕ → E → G}
    (hg : ∀ n, DifferentiableOn ℂ (g n) Ω) {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ n₀, ∀ n ≥ n₀, ∀ y ∈ U, ‖g n y‖ ≤ u n) :
    DifferentiableOn ℂ (fun x => ∑' n, g n x) Ω ∧ ∀ x ∈ Ω, Summable fun n => g n x := by
  have hsum : ∀ x ∈ Ω, Summable fun n => g n x := by
    intro x hx
    obtain ⟨U, hU, n₀, h⟩ := hb x hx
    refine (summable_nat_add_iff n₀).1 ?_
    exact Summable.of_norm_bounded ((summable_nat_add_iff n₀).2 hu)
      fun n => h _ (Nat.le_add_left _ _) x (mem_of_mem_nhds hU)
  refine ⟨fun x hx => ?_, hsum⟩
  obtain ⟨U, hU, n₀, h⟩ := hb x hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hΩ.mem_nhds hx))
  have hsub : ∀ y ∈ ball x (r / 2), closedBall y (r / 4) ⊆ U ∩ Ω := fun y hy w hw => hball (by
    rw [mem_ball] at hy ⊢
    rw [mem_closedBall] at hw
    linarith [dist_triangle w y x])
  have hdiff : ∀ n, ∀ y ∈ U ∩ Ω, y ∈ Ω → DifferentiableAt ℂ (g n) y := fun n y _ hy =>
    (hg n y hy).differentiableAt (hΩ.mem_nhds hy)
  have h1 := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (f := fun n => g (n + n₀))
    (f' := fun n y => fderiv ℂ (g (n + n₀)) y) (u := fun n => u (n + n₀) / (r / 4))
    (((summable_nat_add_iff n₀).2 hu).div_const _) (isOpen_ball (x := x) (ε := r / 2))
    (convex_ball x (r / 2)).isPreconnected
    (fun n y hy => (hdiff _ y (hsub y hy (mem_closedBall_self (by positivity)))
      (hsub y hy (mem_closedBall_self (by positivity))).2).hasFDerivAt)
    (fun n y hy => norm_fderiv_le_of_bound (by positivity)
      (fun w hw => hdiff _ w (hsub y hy hw) (hsub y hy hw).2)
      fun w hw => h _ (Nat.le_add_left _ _) w (hsub y hy hw).1)
    (mem_ball_self (by positivity)) ((summable_nat_add_iff n₀).2 (hsum x hx))
    (mem_ball_self (by positivity))
  have h2 : DifferentiableAt ℂ (fun y => ∑ n ∈ Finset.range n₀, g n y + ∑' n, g (n + n₀) y) x :=
    (DifferentiableAt.fun_sum fun n _ => (hg n x hx).differentiableAt (hΩ.mem_nhds hx)).add
      h1.differentiableAt
  refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact ((hsum y hy).sum_add_tsum_nat_add n₀).symm

/-- A limit of holomorphic functions with a locally uniform geometric rate is holomorphic. -/
lemma differentiableOn_of_rate {Ω : Set E} (hΩ : IsOpen Ω) {f : ℕ → E → ℂ} {F : E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) Ω)
    (hb : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ n, ∀ y ∈ U, ‖f n y - F y‖ ≤ M * (1 / 2) ^ n) :
    DifferentiableOn ℂ F Ω := by
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 := differentiableOn_tsum_of_bound hΩ (g := fun n x => f (n + 1) x - f n x)
    (fun n => (hf _).sub (hf _))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num) : Summable fun n : ℕ => (3 / 4 : ℝ) ^ n)
    fun x hx => by
      obtain ⟨U, hU, M, hM⟩ := hb x hx
      have h2 : Tendsto (fun n : ℕ => 2 * |M| * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
          (by norm_num)).const_mul (2 * |M|)
        rwa [mul_zero] at h
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h2.eventually_le_const one_pos)
      refine ⟨U, hU, n₀, fun n hn y hy => ?_⟩
      have h3 : ∀ k, ‖f k y - F y‖ ≤ |M| * (1 / 2) ^ k := fun k =>
        (hM k y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))
      calc _ ≤ ‖f (n + 1) y - F y‖ + ‖f n y - F y‖ := by
            rw [← sub_sub_sub_cancel_right _ _ (F y)]; exact norm_sub_le _ _
        _ ≤ |M| * (1 / 2) ^ (n + 1) + |M| * (1 / 2) ^ n := add_le_add (h3 _) (h3 _)
        _ ≤ 2 * |M| * (1 / 2) ^ n := by
            rw [pow_succ]
            nlinarith [mul_nonneg (abs_nonneg M) (by positivity : (0 : ℝ) ≤ (1 / 2) ^ n)]
        _ = 2 * |M| * (2 / 3) ^ n * (3 / 4) ^ n := by rw [mul_assoc _ ((2 / 3 : ℝ) ^ n), ← mul_pow]; norm_num
        _ ≤ 1 * (3 / 4) ^ n := mul_le_mul_of_nonneg_right (hn₀ n hn) (by positivity)
        _ = _ := one_mul _
  refine ((hf 0).add h1.1).congr fun x hx => ?_
  obtain ⟨U, hU, M, hM⟩ := hb x hx
  have h2 : Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hM n x (mem_of_mem_nhds hU)) ?_
    have h := hlim.const_mul M
    rwa [mul_zero] at h
  have h3 := ((h1.2 x hx).hasSum.tendsto_sum_nat).const_add (f 0 x)
  refine tendsto_nhds_unique h2 (h3.congr fun n => ?_)
  rw [Finset.sum_range_sub (fun k => f k x)]; ring

/-- The limit of a sequence of holomorphic functions. -/
lemma exists_limit {Ω : Set E} (hΩ : IsOpen Ω) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) Ω) {A : ℕ → Set E} (hA : Monotone A)
    (hcov : ∀ x ∈ Ω, ∃ n, A n ∈ 𝓝 x) {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ n, ∀ x ∈ A n, ‖f (n + 1) x - f n x‖ ≤ u n) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F Ω ∧
      ∀ n, ∀ x ∈ A n, ‖F x - f n x‖ ≤ ∑' k, u (k + n) := by
  have h1 := differentiableOn_tsum_of_bound hΩ (g := fun n x => f (n + 1) x - f n x)
    (fun n => (hf _).sub (hf _)) hu fun x hx => by
      obtain ⟨n, hn⟩ := hcov x hx
      exact ⟨A n, hn, n, fun k hk y hy => hb k y (hA hk hy)⟩
  refine ⟨fun x => f 0 x + ∑' n, (f (n + 1) x - f n x), (hf 0).add h1.1, fun n x hx => ?_⟩
  have hs : Summable fun k => f (k + n + 1) x - f (k + n) x :=
    Summable.of_norm_bounded ((summable_nat_add_iff n).2 hu)
      fun k => hb _ x (hA (Nat.le_add_left _ _) hx)
  have hs' : Summable fun k => f (k + 1) x - f k x := (summable_nat_add_iff n).1 hs
  have h2 : f 0 x + ∑' k, (f (k + 1) x - f k x) - f n x = ∑' k, (f (k + n + 1) x - f (k + n) x) := by
    rw [← hs'.sum_add_tsum_nat_add n, Finset.sum_range_sub (fun k => f k x)]
    ring
  rw [h2]
  exact tsum_of_norm_bounded ((summable_nat_add_iff n).2 hu).hasSum
    fun k => hb _ x (hA (Nat.le_add_left _ _) hx)

/-- Compact sets that exhaust an open set. -/
def exh (Ω : Set E) (n : ℕ) : Set E := {x | ‖x‖ ≤ n ∧ ball x (1 / ((n : ℝ) + 1)) ⊆ Ω}

omit [NormedSpace ℂ E] in
lemma exh_subset (Ω : Set E) (n : ℕ) : exh Ω n ⊆ Ω := fun _ hx =>
  hx.2 (mem_ball_self (by positivity))

omit [NormedSpace ℂ E] in
lemma exh_mono (Ω : Set E) : Monotone (exh Ω) := by
  intro m n hmn x hx
  have h : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact ⟨hx.1.trans h, (ball_subset_ball (one_div_le_one_div_of_le (by positivity)
    (by linarith))).trans hx.2⟩

lemma isCompact_exh [FiniteDimensional ℂ E] (Ω : Set E) (n : ℕ) : IsCompact (exh Ω n) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (isBounded_closedBall.subset fun x hx => mem_closedBall_zero_iff.2 hx.1)
  refine isClosed_of_closure_subset fun x hx => ⟨?_, fun y hy => ?_⟩
  · exact closure_minimal (fun x hx => hx.1) (isClosed_le continuous_norm continuous_const) hx
  · obtain ⟨w, hw, hwx⟩ := Metric.mem_closure_iff.1 hx (1 / ((n : ℝ) + 1) - dist y x)
      (sub_pos.2 hy)
    refine hw.2 ?_
    rw [mem_ball]
    linarith [dist_triangle y x w]

omit [NormedSpace ℂ E] in
lemma exists_exh_mem_nhds {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    ∃ n, exh Ω n ∈ 𝓝 x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (‖x‖ + r)
  obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (by positivity : 0 < r / 2)
  refine ⟨n₁ + n₂, mem_of_superset (ball_mem_nhds x (by positivity : 0 < r / 2)) fun y hy => ?_⟩
  have hy' : dist y x < r / 2 := hy
  refine ⟨?_, fun w hw => hball ?_⟩
  · have h1 : ‖y‖ ≤ ‖x‖ + dist y x := by
      rw [dist_eq_norm]; linarith [norm_sub_norm_le y x]
    push_cast
    linarith [(Nat.cast_nonneg n₂ : (0 : ℝ) ≤ n₂)]
  · have h2 : 1 / (((n₁ + n₂ : ℕ) : ℝ) + 1) ≤ 1 / ((n₂ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith
        [(Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)])
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle w y x]

end Limits

/-! ### Zeros in one variable -/

/-- If `|g|` is at least `m` on a circle and smaller than `m` at the centre, then `g` has a zero in
the disc. -/
lemma exists_zero_of_small {g : ℂ → ℂ} {u₀ : ℂ} {r m : ℝ} (hr : 0 < r) (hg : Differentiable ℂ g)
    (hm : ∀ u ∈ sphere u₀ r, m ≤ ‖g u‖) (h : ‖g u₀‖ < m) : ∃ u ∈ closedBall u₀ r, g u = 0 := by
  by_contra hcon
  push Not at hcon
  have hm0 : 0 < m := (norm_nonneg _).trans_lt h
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball u₀ r) isBounded_ball
    (f := fun u => (g u)⁻¹) (C := m⁻¹) (DifferentiableOn.diffContOnCl fun u hu =>
      ((hg u).fun_inv (hcon u (closure_ball_subset_closedBall hu))).differentiableWithinAt)
    (fun u hu => by
      rw [frontier_ball _ hr.ne'] at hu
      rw [norm_inv]; exact inv_anti₀ hm0 (hm u hu)) (subset_closure (mem_ball_self hr))
  have h2 : 0 < ‖g u₀‖ := norm_pos_iff.2 (hcon u₀ (mem_closedBall_self hr.le))
  rw [norm_inv, inv_le_inv₀ h2 hm0] at h1
  linarith

/-- A zero of an entire function that is not identically zero is surrounded by circles on which the
function has a positive minimum. -/
lemma exists_circle {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h0 : ∃ u, g u ≠ 0) (u₀ : ℂ) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ ∃ m > 0, ∀ u ∈ sphere u₀ r, m ≤ ‖g u‖ := by
  have han : AnalyticOnNhd ℂ g univ := fun u _ => hg.analyticAt u
  rcases (hg.analyticAt u₀).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨u, hu⟩ := h0
    exact absurd (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ u₀) h (mem_univ u)) hu
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ, h1⟩ := h
    set r := min (δ / 2) 1 with hr
    have hr0 : 0 < r := by positivity
    have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨w, hw, hle⟩ := (isCompact_sphere u₀ r).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hr0.le) hg.continuous.norm.continuousOn
    refine ⟨r, hr0, min_le_right _ _, ‖g w‖, norm_pos_iff.2 (h1 (by rw [mem_sphere.1 hw]; exact hrδ)
      fun h => ?_), fun u hu => hle hu⟩
    rw [mem_singleton_iff.1 h, mem_sphere, dist_self] at hw
    exact hr0.ne hw

section Parameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set E}

/-- `F` is holomorphic on `D × ℂ` and `F (z, 0) = 1`. -/
def EntFam (D : Set E) (F : E × ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (D ×ˢ univ) ∧ ∀ z ∈ D, F (z, 0) = 1

lemma slice_differentiable {F : E × ℂ → ℂ} (hD : IsOpen D) (hF : DifferentiableOn ℂ F (D ×ˢ univ))
    {z : E} (hz : z ∈ D) : Differentiable ℂ fun u => F (z, u) := fun u =>
  ((hF (z, u) ⟨hz, trivial⟩).differentiableAt
    ((hD.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)).comp u (by fun_prop)

/-- Zeros persist for nearby parameters. -/
lemma zero_nearby {F : E × ℂ → ℂ} (hD : IsOpen D) (hF : EntFam D F) {z₀ : E} (hz₀ : z₀ ∈ D)
    {u₀ : ℂ} (h0 : F (z₀, u₀) = 0) : ∀ᶠ z in 𝓝 z₀, ∃ u, F (z, u) = 0 := by
  have hg := slice_differentiable hD hF.1 hz₀
  obtain ⟨r, hr, -, m, hm, hmin⟩ := exists_circle hg ⟨0, by rw [hF.2 z₀ hz₀]; exact one_ne_zero⟩ u₀
  have hopen : IsOpen (D ×ˢ (univ : Set ℂ)) := hD.prod isOpen_univ
  have hc : ContinuousOn F (D ×ˢ univ) := hF.1.continuousOn
  -- uniformly on the closed disc
  have hunif : ∀ᶠ z in 𝓝 z₀, ∀ u ∈ closedBall u₀ r, ‖F (z, u) - F (z₀, u)‖ < m / 2 := by
    refine (isCompact_closedBall u₀ r).eventually_forall_of_forall_eventually fun u hu => ?_
    have h1 : ContinuousAt F (z₀, u) := hc.continuousAt (hopen.mem_nhds ⟨hz₀, trivial⟩)
    have h2 : ContinuousAt (fun p : E × ℂ => ‖F (p.1, p.2) - F (z₀, p.2)‖) (z₀, u) := by
      refine (ContinuousAt.sub h1 ?_).norm
      exact ContinuousAt.comp (f := fun p : E × ℂ => (z₀, p.2)) (x := (z₀, u)) h1 (by fun_prop)
    have h3 := h2.eventually_lt_const (u := m / 2) (by simpa using by positivity)
    exact h3
  filter_upwards [hunif, hD.mem_nhds hz₀] with z hz hzD
  obtain ⟨u, -, hu⟩ := exists_zero_of_small hr (slice_differentiable hD hF.1 hzD) (m := m / 2)
    (fun u hu => by
      have h1 := hz u (sphere_subset_closedBall hu)
      have h2 := hmin u hu
      have h3 := norm_sub_norm_le (F (z₀, u)) (F (z, u))
      rw [norm_sub_rev] at h3
      linarith) (by
      have h1 := hz u₀ (mem_closedBall_self hr.le)
      rwa [h0, sub_zero] at h1)
  exact ⟨u, hu⟩

/-- **Section 4 of the written proof.** If for every point outside `P` there is a function with a
zero there and no zeros over `P`, then one function has no zeros over `P` and infinitely many over
every point outside `P`. -/
theorem exists_product [FiniteDimensional ℂ E] (hD : IsOpen D) {P : Set E} (hP : IsOpen (D \ P))
    (h5 : ∀ z₀ ∈ D \ P, ∃ F, EntFam D F ∧ (∀ z ∈ P, ∀ u, F (z, u) ≠ 0) ∧ ∃ u, F (z₀, u) = 0)
    (hPD : P ⊆ D) :
    ∃ F, EntFam D F ∧ (∀ z ∈ P, ∀ u, F (z, u) ≠ 0) ∧
      ∀ z ∈ D \ P, {u | F (z, u) = 0}.Infinite := by
  -- one function for a compact set
  have hcomp : ∀ L ⊆ D \ P, IsCompact L → ∃ G, EntFam D G ∧ (∀ z ∈ P, ∀ u, G (z, u) ≠ 0) ∧
      ∀ z ∈ L, ∃ u, G (z, u) = 0 := by
    intro L hL hLc
    refine hLc.induction_on (p := fun L => ∃ G, EntFam D G ∧ (∀ z ∈ P, ∀ u, G (z, u) ≠ 0) ∧
      ∀ z ∈ L, ∃ u, G (z, u) = 0) ?_ ?_ ?_ ?_
    · exact ⟨fun _ => 1, ⟨differentiableOn_const _, fun _ _ => rfl⟩, fun _ _ _ => one_ne_zero,
        fun z hz => absurd hz (by simp)⟩
    · rintro s t hst ⟨G, h1, h2, h3⟩
      exact ⟨G, h1, h2, fun z hz => h3 z (hst hz)⟩
    · rintro s t ⟨G, h1, h2, h3⟩ ⟨G', h1', h2', h3'⟩
      refine ⟨fun p => G p * G' p, ⟨h1.1.mul h1'.1, fun z hz => by
        beta_reduce; rw [h1.2 z hz, h1'.2 z hz, one_mul]⟩, fun z hz u => mul_ne_zero (h2 z hz u) (h2' z hz u), ?_⟩
      rintro z (hz | hz)
      · obtain ⟨u, hu⟩ := h3 z hz; exact ⟨u, by simp [hu]⟩
      · obtain ⟨u, hu⟩ := h3' z hz; exact ⟨u, by simp [hu]⟩
    · intro z hz
      obtain ⟨F, hF, hFP, u, hu⟩ := h5 z (hL hz)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (zero_nearby hD hF (hL hz).1 hu), F, hF, hFP,
        fun w hw => hw⟩
  choose G hG hGP hGz using fun n => hcomp (exh (D \ P) n) (exh_subset _ n) (isCompact_exh _ n)
  -- rescaling
  have hscale : ∀ n, ∃ t : ℝ, 0 < t ∧ ∀ z ∈ exh D n, ∀ u : ℂ, ‖u‖ ≤ n →
      ‖G n (z, t • u) - 1‖ ≤ (1 / 2) ^ (n + 1) := by
    intro n
    have hopen : IsOpen (D ×ˢ (univ : Set ℂ)) := hD.prod isOpen_univ
    have hev : ∀ᶠ v in 𝓝 (0 : ℂ), ∀ z ∈ exh D n, ‖G n (z, v) - 1‖ < (1 / 2) ^ (n + 1) := by
      refine (isCompact_exh D n).eventually_forall_of_forall_eventually fun z hz => ?_
      have h1 : ContinuousAt (G n) (z, 0) :=
        (hG n).1.continuousOn.continuousAt (hopen.mem_nhds ⟨exh_subset D n hz, trivial⟩)
      have h2 : ContinuousAt (fun p : ℂ × E => ‖G n (p.2, p.1) - 1‖) (0, z) := by
        refine (ContinuousAt.sub ?_ continuousAt_const).norm
        exact ContinuousAt.comp (f := fun p : ℂ × E => (p.2, p.1)) (x := ((0 : ℂ), z)) h1
          (by fun_prop)
      exact h2.eventually_lt_const (by simp [(hG n).2 z (exh_subset D n hz)])
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ / (n + 1), by positivity, fun z hz u hu => (h ?_ z hz).le⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) hδ
  choose t ht htG using hscale
  set g : ℕ → E × ℂ → ℂ := fun n p => G n (p.1, t n • p.2) with hg
  have hgd : ∀ n, DifferentiableOn ℂ (g n) (D ×ˢ univ) := fun n =>
    (hG n).1.comp (by fun_prop) fun p hp => ⟨hp.1, trivial⟩
  set A : ℕ → Set (E × ℂ) := fun n => exh D n ×ˢ closedBall 0 n with hA
  have hAmono : Monotone A := fun m n hmn => Set.prod_mono (exh_mono D hmn)
    (closedBall_subset_closedBall (by exact_mod_cast hmn))
  have hAcov : ∀ x ∈ D ×ˢ (univ : Set ℂ), ∃ n, A n ∈ 𝓝 x := by
    rintro ⟨z, u⟩ ⟨hz, -⟩
    obtain ⟨n₁, h1⟩ := exists_exh_mem_nhds hD hz
    obtain ⟨n₂, h2⟩ := exists_nat_gt ‖u‖
    refine ⟨n₁ + n₂, prod_mem_nhds (mem_of_superset h1 (exh_mono D (Nat.le_add_right _ _))) ?_⟩
    refine mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2)) ?_
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
    exact_mod_cast Nat.le_add_left _ _
  have hgb : ∀ n, ∀ x ∈ A n, ‖g n x - 1‖ ≤ (1 / 2) ^ (n + 1) := fun n x hx =>
    htG n x.1 hx.1 x.2 (mem_closedBall_zero_iff.1 hx.2)
  -- the partial products
  set f : ℕ → E × ℂ → ℂ := fun n x => ∏ k ∈ Finset.range n, g k x with hf
  have hhalf : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsucc : ∀ n x, f (n + 1) x - f n x = f n x * (g n x - 1) := fun n x => by
    simp only [hf, Finset.prod_range_succ]; ring
  have hfd : ∀ n, DifferentiableOn ℂ (f n) (D ×ˢ univ) := fun n => by
    induction n with
    | zero => simp only [hf, Finset.range_zero, Finset.prod_empty]; exact differentiableOn_const _
    | succ n ih => simp only [hf, Finset.prod_range_succ]; exact ih.mul (hgd n)
  have hAD : ∀ n, A n ⊆ D ×ˢ univ := fun n x hx => ⟨exh_subset D n hx.1, trivial⟩
  have hser := differentiableOn_tsum_of_bound (hD.prod isOpen_univ)
    (g := fun n x => f (n + 1) x - f n x) (fun n => (hfd _).sub (hfd _))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num) : Summable fun n : ℕ => (3 / 4 : ℝ) ^ n)
    fun x hx => by
      obtain ⟨m, hm⟩ := hAcov x hx
      have hAc : IsCompact (A m) := by
        have : ProperSpace E := FiniteDimensional.proper ℂ E
        exact (isCompact_exh D m).prod (isCompact_closedBall _ _)
      obtain ⟨C', hC'⟩ := hAc.exists_bound_of_continuousOn ((hfd m).continuousOn.mono (hAD m))
      set C := |C'| with hC
      have hb1 : ∀ j, ∀ y ∈ A m, ‖f (m + j) y‖ ≤
          C * Real.exp (∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (i + 1)) := by
        intro j y hy
        induction j with
        | zero => simpa using (hC' y hy).trans (le_abs_self _)
        | succ j ih =>
          have h1 : f (m + (j + 1)) y = f (m + j) y * g (m + j) y := by
            rw [← add_assoc]; simp only [hf, Finset.prod_range_succ]
          have h2 := hgb (m + j) y (hAmono (Nat.le_add_right _ _) hy)
          have h3 : (1 / 2 : ℝ) ^ (m + j + 1) ≤ (1 / 2) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have h4 : ‖g (m + j) y‖ ≤ 1 + (1 / 2 : ℝ) ^ (j + 1) := by
            have h5 := norm_add_le (g (m + j) y - 1) 1
            rw [sub_add_cancel, norm_one] at h5
            linarith
          have h6 := Real.add_one_le_exp ((1 / 2 : ℝ) ^ (j + 1))
          rw [h1, norm_mul, Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
          exact mul_le_mul ih (by linarith) (norm_nonneg _) (by positivity)
      have hb2 : ∀ j, ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := fun j => by
        refine (hhalf.sum_le_tsum _ fun i _ => by positivity).trans (le_of_eq ?_)
        simp only [pow_succ]
        rw [tsum_mul_right, tsum_geometric_two]; norm_num
      -- the constant is absorbed for large `n`
      have hlim : Tendsto (fun n : ℕ => C * Real.exp 1 * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
          (by norm_num)).const_mul (C * Real.exp 1)
      obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hlim.eventually_le_const one_pos)
      refine ⟨A m, hm, m + n₁, fun n hn y hy => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ n)
      rw [hsucc, norm_mul]
      have h1 := hgb (m + j) y (hAmono (Nat.le_add_right _ _) hy)
      have h2 : ‖f (m + j) y‖ ≤ C * Real.exp 1 := (hb1 j y hy).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hb2 j)) (abs_nonneg _))
      have h3 := hn₁ (m + j) (by omega)
      calc _ ≤ C * Real.exp 1 * (1 / 2) ^ (m + j + 1) :=
            mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
        _ ≤ C * Real.exp 1 * (1 / 2) ^ (m + j) := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)) (by positivity)
        _ = C * Real.exp 1 * (2 / 3) ^ (m + j) * (3 / 4) ^ (m + j) := by
            rw [mul_assoc _ ((2 / 3 : ℝ) ^ (m + j)), ← mul_pow]; norm_num
        _ ≤ 1 * (3 / 4) ^ (m + j) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := one_mul _
  set F : E × ℂ → ℂ := fun x => 1 + ∑' n, (f (n + 1) x - f n x) with hF
  have hlimF : ∀ x ∈ D ×ˢ (univ : Set ℂ), Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
    intro x hx
    have h1 := ((hser.2 x hx).hasSum.tendsto_sum_nat).const_add 1
    refine h1.congr fun n => ?_
    rw [Finset.sum_range_sub (fun k => f k x)]
    simp [hf]
  refine ⟨F, ⟨(differentiableOn_const _).add hser.1, fun z hz => ?_⟩, fun z hz u => ?_,
    fun z hz => ?_⟩
  · refine tendsto_nhds_unique (hlimF (z, 0) ⟨hz, trivial⟩) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    simp [hf, hg, (hG _).2 z hz]
  · have hx : (z, u) ∈ D ×ˢ (univ : Set ℂ) := ⟨hPD hz, trivial⟩
    have hs : Summable fun n => ‖g n (z, u) - 1‖ := by
      obtain ⟨m, hm⟩ := hAcov _ hx
      refine (summable_nat_add_iff m).1 (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => hgb _ _ (hAmono (Nat.le_add_left _ _) (mem_of_mem_nhds hm)))
        ((summable_nat_add_iff m).2 hhalf))
    have h1 := tprod_one_add_ne_zero_of_summable (f := fun n => g n (z, u) - 1)
      (fun n => by rw [add_sub_cancel]; exact hGP n z hz _) hs
    have h2 := (multipliable_one_add_of_summable hs).hasProd.tendsto_prod_nat
    have h3 : F (z, u) = ∏' n, (1 + (g n (z, u) - 1)) := by
      refine tendsto_nhds_unique (hlimF _ hx) (h2.congr fun n => ?_)
      simp only [hf]
      exact Finset.prod_congr rfl fun k _ => add_sub_cancel _ _
    rw [h3]; exact h1
  · intro hfin
    obtain ⟨B, hB⟩ := hfin.isBounded.exists_norm_le
    obtain ⟨n₁, h1⟩ := exists_exh_mem_nhds hD hz.1
    obtain ⟨n₂, h2⟩ := exists_exh_mem_nhds hP hz
    obtain ⟨n₃, h3⟩ := exists_nat_ge B
    set n := n₁ + n₂ + n₃ with hn
    have hz1 : z ∈ exh D n := exh_mono D (by omega) (mem_of_mem_nhds h1)
    have hz2 : z ∈ exh (D \ P) n := exh_mono _ (by omega) (mem_of_mem_nhds h2)
    obtain ⟨v, hv⟩ := hGz n z hz2
    have hgv : g n (z, (t n)⁻¹ • v) = 0 := by
      simp only [hg]
      rw [smul_smul, mul_inv_cancel₀ (ht n).ne', one_smul, hv]
    have hFv : F (z, (t n)⁻¹ • v) = 0 := by
      refine tendsto_nhds_unique (hlimF _ ⟨hz.1, trivial⟩) (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop n] with k hk
      exact (Finset.prod_eq_zero (Finset.mem_range.2 hk) hgv).symm
    have h4 : ‖(t n)⁻¹ • v‖ ≤ n := (hB _ hFv).trans (h3.trans (by
      exact_mod_cast (by omega : n₃ ≤ n)))
    have h5 := hgb n (z, (t n)⁻¹ • v) ⟨hz1, mem_closedBall_zero_iff.2 h4⟩
    rw [hgv, zero_sub, norm_neg, norm_one] at h5
    have h6 : (1 / 2 : ℝ) ^ (n + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith

end Parameter

end VolterraValues
