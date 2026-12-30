import Conjectures.FinelyOpenFinitePaths.Debut
import Conjectures.FinelyOpenFinitePaths.Potential

/-!
# Hitting times of the complement of a finely open set
-/

open MeasureTheory Set Filter Metric Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace FinelyOpenFinitePaths

variable {n : ℕ} {c x : Eu n} {r : ℝ} {S : Type*} {W : ℝ≥0 → S → Eu n} {A A' : Set (Eu n)} {ω : S}

/-! ### One path -/

lemma hittingTime_le {s : ℝ≥0} (hs : 0 < s) (h : W s ω ∈ A) : hittingTime W A ω ≤ s :=
  iInf₂_le s ⟨hs, h⟩

lemma hittingTime_anti (h : A ⊆ A') : hittingTime W A' ω ≤ hittingTime W A ω :=
  le_iInf₂ fun _ hs => hittingTime_le hs.1 (h hs.2)

lemma notMem_of_lt {s : ℝ≥0} (hs : 0 < s) (h : (s : ℝ≥0∞) < hittingTime W A ω) : W s ω ∉ A :=
  fun h' => (hittingTime_le hs h').not_gt h

/-- A closed set is reached at its hitting time. -/
lemma hittingPoint_mem_of_isClosed (hc : Continuous fun t => W t ω) (hA : IsClosed A)
    (h : hittingTime W A ω < ∞) : hittingPoint W A ω ∈ A := by
  lift hittingTime W A ω to ℝ≥0 using h.ne with T hT
  rw [hittingPoint, ← hT, ENNReal.toNNReal_coe]
  refine hA.closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)
  have h1 : ∀ᶠ t in 𝓝 T, W t ω ∈ U := hc.continuousAt hU
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Ico_subset (a := T)).1
    (mem_nhdsWithin_of_mem_nhds h1)
  have h2 : hittingTime W A ω < (b : ℝ≥0∞) := by rw [← hT]; exact_mod_cast hb
  obtain ⟨s, hs, hsA, hsb⟩ := hittingTime_lt_iff.1 h2
  have h3 := hittingTime_le hs hsA
  rw [← hT] at h3
  exact ⟨W s ω, hb' ⟨by exact_mod_cast h3, by exact_mod_cast hsb⟩, hsA⟩

/-- Before the hitting time of the complement of `ball c r` the path is in the ball. -/
lemma mem_ball_of_lt (h0 : W 0 ω ∈ ball c r) {s : ℝ≥0}
    (h : (s : ℝ≥0∞) < hittingTime W (ball c r)ᶜ ω) : W s ω ∈ ball c r := by
  rcases eq_zero_or_pos s with rfl | hs
  · exact h0
  · exact not_not.1 (notMem_of_lt hs h)

/-- If `V` lies in the ball of radius `r`, then the path is in the closed ball at the hitting time
of the complement of `V`. -/
lemma hittingPoint_mem_closedBall (hc : Continuous fun t => W t ω) (h0 : W 0 ω ∈ ball c r)
    {V : Set (Eu n)} (hV : V ⊆ ball c r) (h : hittingTime W Vᶜ ω < ∞) :
    hittingPoint W Vᶜ ω ∈ closedBall c r := by
  lift hittingTime W Vᶜ ω to ℝ≥0 using h.ne with T hT
  rw [hittingPoint, ← hT, ENNReal.toNNReal_coe]
  have h1 : ∀ s < T, W s ω ∈ closedBall c r := fun s hs => by
    refine ball_subset_closedBall ?_
    rcases eq_zero_or_pos s with rfl | hs0
    · exact h0
    · exact hV (not_not.1 (notMem_of_lt hs0 (by rw [← hT]; exact_mod_cast hs)))
  rcases eq_zero_or_pos T with h2 | h2
  · rw [h2]; exact ball_subset_closedBall h0
  · have h3 : (𝓝[Iio T] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h2⟩
    exact isClosed_closedBall.mem_of_tendsto (b := 𝓝[Iio T] T) (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with s hs using h1 s hs)

/-- The path crosses the shell between two spheres before it leaves the larger ball. -/
lemma hittingTime_compl_lt (hc : Continuous fun t => W t ω) {R : ℝ} (hR : 0 < R)
    (h0 : W 0 ω ∈ ball c R) {V : Set (Eu n)} (hV : V ⊆ ball c R)
    (h : hittingTime W (ball c (2 * R))ᶜ ω < ∞) :
    hittingTime W Vᶜ ω < hittingTime W (ball c (2 * R))ᶜ ω := by
  have h1 := hittingPoint_mem_of_isClosed hc isOpen_ball.isClosed_compl h
  rw [hittingPoint] at h1
  set T := (hittingTime W (ball c (2 * R))ᶜ ω).toNNReal with hT
  have hT' : hittingTime W (ball c (2 * R))ᶜ ω = T := (ENNReal.coe_toNNReal h.ne).symm
  rw [mem_compl_iff, mem_ball, not_lt] at h1
  rw [mem_ball] at h0
  have hd : Continuous fun t => dist (W t ω) c := hc.dist continuous_const
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (zero_le (a := T)) hd.continuousOn
    (show 3 / 2 * R ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  simp only at hs'
  have h2 : s ≠ 0 := fun h => by rw [h] at hs'; linarith
  have h3 : s ≠ T := fun h => by rw [h] at hs'; linarith
  have h4 : W s ω ∈ Vᶜ := fun h4 => by
    have := mem_ball.1 (hV h4)
    linarith
  refine (hittingTime_le (pos_iff_ne_zero.2 h2) h4).trans_lt ?_
  rw [hT']; exact_mod_cast lt_of_le_of_ne hs.2 h3

/-! ### Almost all paths -/

variable [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Brownian motion leaves every ball. -/
lemma IsBrownianFrom.ae_exit (hW : IsBrownianFrom x W P) (hn : 1 ≤ n) (c : Eu n) (r : ℝ) :
    ∀ᵐ ω ∂P, hittingTime W (ball c r)ᶜ ω < ∞ := by
  set i : Fin n := ⟨0, hn⟩
  set C : ℝ := r + dist c x with hC
  have hB := (hW.coord i).toIsPreBrownianReal
  have h1 : ∀ t : ℝ≥0, 0 < t → P {ω | ¬ hittingTime W (ball c r)ᶜ ω < ∞} ≤
      gaussianReal 0 t (Icc (-C) C) := by
    intro t ht
    rw [← (hB.hasLaw_eval t).map_eq, Measure.map_apply_of_aemeasurable (hB.aemeasurable t)
      measurableSet_Icc]
    refine measure_mono fun ω hω => ?_
    have h2 : W t ω ∈ ball c r := not_not.1 (notMem_of_lt ht
      (by rw [not_lt_top_iff.1 hω]; exact ENNReal.coe_lt_top))
    have h3 : |W t ω i - x i| ≤ ‖W t ω - x‖ := by
      simpa using PiLp.norm_apply_le (W t ω - x) i
    have h4 : ‖W t ω - x‖ ≤ C := by
      rw [← dist_eq_norm, hC]
      linarith [dist_triangle (W t ω) c x, mem_ball.1 h2]
    exact abs_le.1 (h3.trans h4)
  have h2 : ∀ t : ℝ≥0, 0 < t → gaussianReal 0 t (Icc (-C) C) ≤
      ENNReal.ofReal ((√(2 * Real.pi * t))⁻¹) * ENNReal.ofReal (C - -C) := by
    intro t ht
    rw [gaussianReal_apply 0 ht.ne', ← Real.volume_Icc, ← setLIntegral_const]
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    rw [neg_div]
    exact neg_nonpos.2 (by positivity)
  have h3 : Tendsto (fun t : ℝ≥0 => ENNReal.ofReal ((√(2 * Real.pi * t))⁻¹) *
      ENNReal.ofReal (C - -C)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun t : ℝ≥0 => (√(2 * Real.pi * t))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi)
        (NNReal.tendsto_coe_atTop.2 tendsto_id))).inv_tendsto_atTop
    have h5 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h4)
      (Or.inr (ENNReal.ofReal_ne_top (r := C - -C)))
    simpa using h5
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto h3 ?_) zero_le
  filter_upwards [eventually_gt_atTop 0] with t ht using (h1 t ht).trans (h2 t ht)

/-- Brownian motion does not meet a polar set before it leaves a ball. -/
lemma IsBrownianFrom.ae_polar.{u} (hn : 2 ≤ n) (hH : HuntSweeping.{u} n) {S : Type u}
    [MeasurableSpace S] {W : ℝ≥0 → S → Eu n} {P : Measure S} [IsProbabilityMeasure P]
    (hW : IsBrownianFrom x W P) (hr : 0 < r) (hx : x ∈ ball c r) {Z : Set (Eu n)}
    (hZ : IsPolar Z) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s →
      (s : ℝ≥0∞) < hittingTime W (ball c r)ᶜ ω → W s ω ∉ Z := by
  obtain ⟨u, hu, hZu⟩ := hZ
  set A : Set (Eu n) := {z | u z = ⊤} ∩ ball c r with hA
  have hAm : MeasurableSet A :=
    ((lowerSemicontinuousOn_univ_iff.1 hu.lsc).measurable (measurableSet_singleton ⊤)).inter
      measurableSet_ball
  have hcB : c ∈ ball c r := mem_ball_self hr
  have h1 := hH _ _ isOpen_ball (isGreenFunction_green hn hr) A inter_subset_right hAm x hx S P W
    hW c hcB
  rw [swept_polar (by omega) (Z := {z | u z = ⊤}) ⟨u, hu, fun _ h => h⟩ inter_subset_left c hcB]
    at h1
  have hTA := aemeasurable_hittingTime (P := P) hW.measurable hW.continuous hAm
  have hTB := aemeasurable_hittingTime (P := P) hW.measurable hW.continuous
    (measurableSet_ball (x := c) (ε := r)).compl
  have hms : NullMeasurableSet {ω | hittingTime W A ω < hittingTime W (ball c r)ᶜ ω} P :=
    nullMeasurableSet_lt hTA hTB
  have hGm : AEMeasurable (fun ω => green c r (hittingPoint W A ω) c) P :=
    ((measurable_green c r).comp measurable_prodMk_right).comp_aemeasurable
      (aemeasurable_hittingPoint hW.measurable hW.continuous hAm)
  have h2 := (lintegral_eq_zero_iff' hGm.restrict).1 h1
  rw [Filter.EventuallyEq, ae_restrict_iff'₀ hms] at h2
  filter_upwards [h2] with ω h3 s hs hsB hsZ
  have h4 : W s ω ∈ ball c r := mem_ball_of_lt (by rw [hW.start]; exact hx) hsB
  have h5 : hittingTime W A ω < hittingTime W (ball c r)ᶜ ω :=
    (hittingTime_le (A := A) hs ⟨hZu _ hsZ, h4⟩).trans_lt hsB
  refine (green_pos hn hr ?_ hcB).ne' (h3 h5)
  refine mem_ball_of_lt (by rw [hW.start]; exact hx) ?_
  rwa [ENNReal.coe_toNNReal h5.ne_top]

/-- The complement of `V` is reached at the same time as the part of its base in the ball. -/
lemma IsBrownianFrom.ae_eq.{u} (hn : 2 ≤ n) (hH : HuntSweeping.{u} n) (hB : BaseTheorem n)
    {S : Type u} [MeasurableSpace S] {W : ℝ≥0 → S → Eu n} {P : Measure S} [IsProbabilityMeasure P]
    (hW : IsBrownianFrom x W P) {R : ℝ} (hR : 0 < R) {V : Set (Eu n)} (hVo : FinelyOpen V)
    (hV : V ⊆ ball c R) (hx : x ∈ V) :
    ∀ᵐ ω ∂P, hittingTime W Vᶜ ω = hittingTime W (base Vᶜ ∩ ball c (2 * R)) ω ∧
      hittingTime W Vᶜ ω < hittingTime W (ball c (2 * R))ᶜ ω := by
  have hxB : x ∈ ball c (2 * R) := ball_subset_ball (by linarith) (hV hx)
  filter_upwards [hW.ae_exit (by omega) c (2 * R),
    hW.ae_polar hn hH (by positivity) hxB (hB Vᶜ).2] with ω h1 h2
  have h3 := hittingTime_compl_lt (hW.continuous ω) hR (by rw [hW.start]; exact hV hx) hV h1
  refine ⟨le_antisymm (hittingTime_anti (inter_subset_left.trans (base_subset_compl hVo))) ?_, h3⟩
  refine le_of_forall_gt fun a ha => ?_
  obtain ⟨s, hs, hsV, hsa⟩ := hittingTime_lt_iff.1 (lt_min ha h3)
  have h4 := hsa.trans_le (min_le_right _ _)
  have h5 : W s ω ∈ base Vᶜ := by
    by_contra h5
    exact h2 s hs h4 ⟨hsV, h5⟩
  exact (hittingTime_le (A := base Vᶜ ∩ ball c (2 * R)) hs
    ⟨h5, mem_ball_of_lt (by rw [hW.start]; exact hxB) h4⟩).trans_lt (hsa.trans_le (min_le_left _ _))

end FinelyOpenFinitePaths
