import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Two basic facts about holomorphic functions

* An injective holomorphic function on an open set is open, has a nonvanishing derivative, and its
  inverse is holomorphic.
* A continuous function that is holomorphic off the real line is holomorphic.
-/

open Set Filter Topology Metric

namespace ConstantinescuSewing

section Injective

variable {f g : ℂ → ℂ} {U : Set ℂ}

lemma nhds_le_map_of_injOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U)
    {a : ℂ} (ha : a ∈ U) : 𝓝 (f a) ≤ map f (𝓝 a) := by
  rcases (hf.analyticAt (hU.mem_nhds ha)).eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h2 : ∀ᶠ z in 𝓝[≠] a, False := by
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hU.mem_nhds ha)] with z h1 h2 h3
      exact h2 (hi h3 ha h1)
    exact (NormedField.nhdsNE_neBot a).ne (by simpa using h2)
  · exact h

lemma isOpen_image_of_injOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  exact nhds_le_map_of_injOn hU hf hi ha (image_mem_map (hU.mem_nhds ha))

lemma continuousAt_leftInv (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hg : ∀ z ∈ U, g (f z) = z) {a : ℂ} (ha : a ∈ U) : ContinuousAt g (f a) := by
  have hi : InjOn f U := fun x hx y hy h => by rw [← hg x hx, ← hg y hy, h]
  have h1 : map g (map f (𝓝 a)) = 𝓝 a := by
    rw [map_map]
    have : g ∘ f =ᶠ[𝓝 a] id := by
      filter_upwards [hU.mem_nhds ha] with z hz using hg z hz
    rw [map_congr this, map_id]
  rw [ContinuousAt, hg a ha, Tendsto]
  exact (map_mono (nhds_le_map_of_injOn hU hf hi ha)).trans h1.le

/-- The inverse of an injective holomorphic function is holomorphic, and the derivative does not
vanish. -/
theorem differentiableAt_leftInv (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hg : ∀ z ∈ U, g (f z) = z) {a : ℂ} (ha : a ∈ U) :
    DifferentiableAt ℂ g (f a) ∧ deriv f a ≠ 0 := by
  have hi : InjOn f U := fun x hx y hy h => by rw [← hg x hx, ← hg y hy, h]
  have hgen : ∀ b ∈ U, deriv f b ≠ 0 → DifferentiableAt ℂ g (f b) := by
    intro b hb h0
    have hc := continuousAt_leftInv hU hf hg hb
    have hd : HasDerivAt f (deriv f b) (g (f b)) := by
      rw [hg b hb]; exact (hf.differentiableAt (hU.mem_nhds hb)).hasDerivAt
    refine (hd.of_local_left_inverse hc h0 ?_).differentiableAt
    have := nhds_le_map_of_injOn hU hf hi hb (image_mem_map (hU.mem_nhds hb))
    filter_upwards [this]
    rintro _ ⟨z, hz, rfl⟩
    rw [hg z hz]
  have hA := hf.analyticAt (hU.mem_nhds ha)
  have hdA : AnalyticAt ℂ (deriv f) a := hA.deriv
  have key : DifferentiableAt ℂ g (f a) := by
    rcases hdA.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨r, hr, hr2⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hU.mem_nhds ha))
      have hconst : ∀ z ∈ ball a r, f z = f a := by
        intro z hz
        refine (convex_ball a r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
          (fun w hw => (hf w (hr2 w hw).2).mono (fun u hu => (hr2 u hu).2)) ?_ hz
          (mem_ball_self hr)
        intro w hw
        rw [fderivWithin_of_isOpen isOpen_ball hw]
        ext
        simpa using (hr2 w hw).1
      have h2 : ∀ᶠ z in 𝓝[≠] a, False := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (ball_mem_nhds a hr)]
          with z h2 h3
        exact h2 (hi (hr2 z h3).2 ha (hconst z h3))
      exact (NormedField.nhdsNE_neBot a).ne (by simpa using h2)
    · have h1 : ∀ᶠ z in 𝓝 a, z ∈ U ∧ (z ≠ a → deriv f z ≠ 0) :=
        Filter.Eventually.and (hU.mem_nhds ha) (eventually_nhdsWithin_iff.1 h)
      have h2 := nhds_le_map_of_injOn hU hf hi ha (image_mem_map h1)
      refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (continuousAt_leftInv hU hf hg ha)).differentiableAt
      rw [eventually_nhdsWithin_iff]
      filter_upwards [h2]
      rintro _ ⟨z, ⟨hz, hz2⟩, rfl⟩ hne
      exact hgen z hz (hz2 (fun h => hne (by rw [h]; rfl)))
  refine ⟨key, fun h0 => ?_⟩
  have h1 : HasDerivAt (g ∘ f) (deriv g (f a) * deriv f a) a :=
    key.hasDerivAt.comp a hA.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (g ∘ f) 1 a := by
    refine (hasDerivAt_id a).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds ha] with z hz using hg z hz
  have := h1.unique h2
  rw [h0, mul_zero] at this
  exact zero_ne_one this

lemma deriv_ne_zero_of_injOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U)
    {a : ℂ} (ha : a ∈ U) : deriv f a ≠ 0 :=
  (differentiableAt_leftInv (g := Function.invFunOn f U) hU hf
    (fun _ hz => hi.leftInvOn_invFunOn hz) ha).2

end Injective

section Line

open Complex intervalIntegral
open scoped Interval

private lemma rect_subset {U : Set ℂ} {a b c d : ℝ}
    (h : [[a, b]] ×ℂ [[c, d]] ⊆ U) {c' d' : ℝ} (hc : c' ∈ [[c, d]]) (hd : d' ∈ [[c, d]]) :
    [[a, b]] ×ℂ [[c', d']] ⊆ U := fun _ hz =>
  h ⟨hz.1, (uIcc_subset_uIcc hc hd) hz.2⟩

/-- A continuous function on an open set that is holomorphic off the real line is holomorphic. -/
theorem differentiableOn_of_off_real {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  rw [← isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU]
  refine ⟨fun z w hzw => ?_, hc⟩
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  have hzw' : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U := hzw
  -- the boundary integral
  let R : ℝ → ℝ → ℂ := fun c d =>
    (∫ x : ℝ in z.re..w.re, f (x + c * I)) - (∫ x : ℝ in z.re..w.re, f (x + d * I)) +
      I • (∫ y : ℝ in c..d, f (w.re + y * I)) - I • (∫ y : ℝ in c..d, f (z.re + y * I))
  have good : ∀ c d : ℝ, [[z.re, w.re]] ×ℂ [[c, d]] ⊆ U → (0 : ℝ) ∉ Ioo (min c d) (max c d) →
      R c d = 0 := by
    intro c d hs h0
    have := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
      (⟨z.re, c⟩ : ℂ) ⟨w.re, d⟩ (hc.mono hs) ?_
    · exact this
    · intro x hx
      refine (hd x (hs ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩) ?_).differentiableWithinAt
      intro h
      exact h0 (h ▸ hx.2)
  by_cases h0 : (0 : ℝ) ∈ [[z.im, w.im]]
  · have h1 := good z.im 0 (rect_subset hzw' left_mem_uIcc h0) (by
      rcases le_total z.im 0 with h | h <;> simp [h])
    have h2 := good 0 w.im (rect_subset hzw' h0 right_mem_uIcc) (by
      rcases le_total w.im 0 with h | h <;> simp [h])
    have int : ∀ a ∈ [[z.re, w.re]], ∀ c ∈ [[z.im, w.im]], ∀ d ∈ [[z.im, w.im]],
        IntervalIntegrable (fun y : ℝ => f (a + y * I)) MeasureTheory.volume c d := by
      intro a ha c hc' d hd'
      refine ContinuousOn.intervalIntegrable ?_
      refine hc.comp (by fun_prop) ?_
      intro y hy
      refine hzw' ⟨?_, ?_⟩
      · simpa using ha
      · simpa using (uIcc_subset_uIcc hc' hd') hy
    have e1 := integral_add_adjacent_intervals
      (int w.re right_mem_uIcc z.im left_mem_uIcc 0 h0) (int w.re right_mem_uIcc 0 h0 w.im right_mem_uIcc)
    have e2 := integral_add_adjacent_intervals
      (int z.re left_mem_uIcc z.im left_mem_uIcc 0 h0) (int z.re left_mem_uIcc 0 h0 w.im right_mem_uIcc)
    rw [← e1, ← e2]
    simp only [R, smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 + h2
  · refine good z.im w.im hzw' fun h => h0 ?_
    exact Ioo_subset_Icc_self h

end Line

end ConstantinescuSewing
