import Conjectures.ConstantinescuSewing.HalfStrip
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maps of the half-strip that realize a sewing

`Weld c a g β` says that `g` maps the half-strip into the strip `Om c`, continuously up to the
boundary, that `g (β x + i) = g x + 2 π i`, and that `exp ∘ g` is a bijection of the half-strip with
its lower side onto the annulus. We prove that `β` is then a homeomorphism.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

local notation "π" => Real.pi

/-- The half-strip with the lower side `(0, ∞)` and the part `i + (a, ∞)` of the upper side. -/
def Hb (a : ℝ) : Set ℂ :=
  Hs ∪ ({z | z.im = 0 ∧ 0 < z.re} ∪ {z | z.im = 1 ∧ a < z.re})

/-- The half-strip with its lower side. -/
def Hl : Set ℂ := Hs ∪ {z | z.im = 0 ∧ 0 < z.re}

lemma Hl_sub {a : ℝ} : Hl ⊆ Hb a := union_subset_union_right _ subset_union_left

lemma Hb_sub {a : ℝ} (ha : 0 ≤ a) : Hb a ⊆ Hc := by
  rintro z (hz | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Hs_sub hz
  · exact ⟨h2.le, h1.ge, by rw [h1]; exact zero_le_one⟩
  · exact ⟨(ha.trans_lt h2).le, by rw [h1]; exact zero_le_one, h1.le⟩

lemma lower_mem {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ Hl := Or.inr ⟨by simp, by simpa⟩

lemma upper_mem {a y : ℝ} (hy : a < y) : (y + I : ℂ) ∈ Hb a := Or.inr (Or.inr ⟨by simp, by simpa⟩)

/-- The map `g` of the half-strip realizes the sewing function `β`. -/
structure Weld (c a : ℝ) (g : ℂ → ℂ) (β : ℝ → ℝ) : Prop where
  ha : 0 ≤ a
  cont : ContinuousOn g Hc
  diff : DifferentiableOn ℂ g Hs
  strip : ∀ z ∈ Hb a, g z ∈ Om c
  edge : ∀ z ∈ Hc, z ∉ Hb a → (g z).re = 0
  inf : ∀ s, c * s < 1 → ∃ R, ∀ z ∈ Hc, R < z.re → s < (g z).re
  val : ∀ x, 0 < x → a < β x
  surj : ∀ y, a < y → ∃ x, 0 < x ∧ β x = y
  glue : ∀ x : ℝ, 0 < x → g (β x + I) = g x + 2 * π * I
  inj : ∀ z ∈ Hl, ∀ z' ∈ Hl, exp (g z) = exp (g z') → z = z'
  onto : ∀ w : ℂ, 1 < ‖w‖ → c * Real.log ‖w‖ < 1 → ∃ z ∈ Hl, exp (g z) = w

namespace Weld

variable {c a : ℝ} {g : ℂ → ℂ} {β : ℝ → ℝ}

lemma isCompact (h : Weld c a g β) {s₁ s₂ : ℝ} (h2 : c * s₂ < 1) :
    IsCompact {z | z ∈ Hc ∧ (g z).re ∈ Icc s₁ s₂} := by
  obtain ⟨R, hR⟩ := h.inf s₂ h2
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (continuous_re.comp_continuousOn h.cont).preimage_isClosed_of_isClosed isClosed_Hc
      isClosed_Icc
  · refine (isBounded_iff_forall_norm_le).2 ⟨R + 1, fun z hz => ?_⟩
    have h1 : z.re ≤ R := by
      by_contra hc
      exact absurd (hR z hz.1 (not_le.1 hc)) (not_lt.2 hz.2.2)
    have h2 := norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz.1.1, abs_of_nonneg hz.1.2.1] at h2
    linarith [hz.1.2.2]

lemma mem_Hb (h : Weld c a g β) {z : ℂ} (hz : z ∈ Hc) (h1 : 0 < (g z).re) : z ∈ Hb a := by
  by_contra hn
  exact h1.ne' (h.edge z hz hn)

lemma injOn (h : Weld c a g β) : InjOn β (Ioi 0) := by
  intro x hx x' hx' e
  have h1 := h.glue x hx
  rw [e, h.glue x' hx'] at h1
  have := h.inj _ (lower_mem hx) _ (lower_mem hx') (by rw [add_right_cancel h1])
  exact_mod_cast this

lemma continuousAt (h : Weld c a g β) {x₀ : ℝ} (hx₀ : 0 < x₀) : ContinuousAt β x₀ := by
  have hm := Hb_sub h.ha
  have hg : ContinuousAt (fun x : ℝ => g x) x₀ := by
    have h1 : ContinuousWithinAt g Hc x₀ := h.cont _ (hm (Hl_sub (lower_mem hx₀)))
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨continuous_ofReal.continuousAt, ?_⟩)
    filter_upwards [lt_mem_nhds hx₀] with x hx using hm (Hl_sub (lower_mem hx))
  have h0 := h.strip _ (Hl_sub (lower_mem hx₀))
  obtain ⟨s₁, hs1, hs1'⟩ := exists_between h0.1
  obtain ⟨s₂, hs2, hs2'⟩ : ∃ s₂, (g x₀).re < s₂ ∧ c * s₂ < 1 := by
    have h1 : ∀ᶠ s in 𝓝 (g x₀).re, c * s < 1 :=
      (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const h0.2
    have h1' : ∀ᶠ s in 𝓝[>] (g x₀).re, c * s < 1 := nhdsWithin_le_nhds h1
    obtain ⟨s, h2, h3⟩ := (h1'.and self_mem_nhdsWithin).exists
    exact ⟨s, h3, h2⟩
  set K := {z | z ∈ Hc ∧ (g z).re ∈ Icc s₁ s₂}
  have hK : IsCompact K := h.isCompact hs2'
  have ev : ∀ᶠ x : ℝ in 𝓝 x₀, (β x + I : ℂ) ∈ K := by
    filter_upwards [lt_mem_nhds hx₀,
      (continuous_re.continuousAt.comp hg).eventually_mem (Icc_mem_nhds hs1' hs2)] with x hx h1
    refine ⟨hm (upper_mem (h.val x hx)), ?_⟩
    rw [h.glue x hx]; simpa using h1
  have h1 : Tendsto (fun x : ℝ => (β x + I : ℂ)) (𝓝 x₀) (𝓝 (β x₀ + I)) := by
    refine hK.tendsto_nhds_of_unique_mapClusterPt ev fun z hz hcl => ?_
    obtain ⟨U, hU, hU'⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    have t1 : Tendsto (fun x : ℝ => g (β x + I)) U (𝓝 (g z)) :=
      (h.cont z hz.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hU', hU (ev.mono fun _ h => h.1)⟩)
    have t2 : Tendsto (fun x : ℝ => g (β x + I)) U (𝓝 (g x₀ + 2 * π * I)) := by
      refine Tendsto.congr' ?_ ((hg.tendsto.mono_left hU).add_const _)
      filter_upwards [hU (lt_mem_nhds hx₀)] with x hx using (h.glue x hx).symm
    have e := tendsto_nhds_unique t1 t2
    have him : z.im = 1 := by
      have t3 := (continuous_im.tendsto z).comp hU'
      refine tendsto_nhds_unique t3 (tendsto_const_nhds.congr fun x => ?_)
      simp
    have hz' : z ∈ Hb a := h.mem_Hb hz.1 (hs1.trans_le hz.2.1)
    have hre : a < z.re := by
      rcases hz' with h2 | h2 | h2
      · exact absurd him h2.2.2.ne
      · rw [h2.1] at him; exact absurd him zero_ne_one
      · exact h2.2
    obtain ⟨x₁, hx₁, e1⟩ := h.surj _ hre
    have e2 : z = β x₁ + I := by rw [e1]; apply Complex.ext <;> simp [him]
    rw [e2, h.glue x₁ hx₁] at e
    have := h.inj _ (lower_mem hx₁) _ (lower_mem hx₀) (by rw [add_right_cancel e])
    rw [e2, ofReal_injective this]
  have h2 := (continuous_re.tendsto _).comp h1
  simpa [Function.comp_def, ContinuousAt] using h2

lemma strictMonoOn (h : Weld c a g β) {x₁ x₂ : ℝ} (h0 : 0 < x₁) (h1 : x₁ < x₂)
    (h2 : β x₁ < β x₂) : StrictMonoOn β (Ioi 0) := by
  have hc : ContinuousOn β (Ioi 0) := fun x hx => (h.continuousAt hx).continuousWithinAt
  intro x hx y hy hxy
  have hs : Icc (min x x₁) (max y x₂) ⊆ Ioi 0 := fun z hz => (lt_min hx h0).trans_le hz.1
  have hlt : min x x₁ ≤ max y x₂ := (min_le_left _ _).trans (hxy.le.trans (le_max_left _ _))
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hlt (hc.mono hs) (h.injOn.mono hs) with h3 | h3
  · exact h3 ⟨min_le_left _ _, hxy.le.trans (le_max_left _ _)⟩
      ⟨(min_le_left _ _).trans hxy.le, le_max_left _ _⟩ hxy
  · exact absurd (h3 ⟨min_le_right _ _, h1.le.trans (le_max_right _ _)⟩
      ⟨(min_le_right _ _).trans h1.le, le_max_right _ _⟩ h1) (not_lt.2 h2.le)

end Weld

end ConstantinescuSewing
