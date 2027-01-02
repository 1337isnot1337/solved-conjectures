import Conjectures.AckelsbergRichterStability.Classes
import Conjectures.AckelsbergRichterStability.Limits
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Limits of phase sets

`clus W T θ` is the limit of the finite phase sets `{t • θ w | t ∈ T w}` along an ultrafilter: the
set of the points near which these phase sets eventually have an element.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology MeasureTheory

local notation "𝕋" => UnitAddCircle

variable {ι : Type*}

/-- The limit of the phase sets. -/
def clus (W : Filter ι) (T : ι → Finset ℕ) (θ : ι → 𝕋) : Set 𝕋 :=
  {φ | ∀ ε > 0, ∀ᶠ w in W, ∃ t ∈ T w, ‖t • θ w - φ‖ < ε}

theorem isClosed_clus (W : Filter ι) (T : ι → Finset ℕ) (θ : ι → 𝕋) : IsClosed (clus W T θ) := by
  refine isClosed_of_closure_subset fun φ hφ ε hε => ?_
  obtain ⟨ψ, hψ, hd⟩ := Metric.mem_closure_iff.1 hφ (ε / 2) (half_pos hε)
  filter_upwards [hψ (ε / 2) (half_pos hε)] with w ⟨t, ht, h⟩
  refine ⟨t, ht, ?_⟩
  rw [dist_comm, dist_eq_norm] at hd
  rw [← sub_add_sub_cancel _ ψ]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Eventually all phases lie in a given neighborhood of the limit. -/
theorem clus_cover (W : Ultrafilter ι) (T : ι → Finset ℕ) (θ : ι → 𝕋) {G : Set 𝕋} (hG : IsOpen G)
    (h : clus W T θ ⊆ G) : ∀ᶠ w in (W : Filter ι), ∀ t ∈ T w, t • θ w ∈ G := by
  refine eventually_forall_of_choice W (S := fun w => (T w : Set ℕ))
    (p := fun w t => t • θ w ∈ G) fun t ht => ?_
  obtain ⟨φ, hφ⟩ := exists_lim W fun w => t w • θ w
  refine hφ (hG.mem_nhds (h fun ε hε => ?_))
  filter_upwards [ht, Metric.tendsto_nhds.1 hφ ε hε] with w h1 h2
  exact ⟨t w, h1, by rwa [← dist_eq_norm]⟩

/-- A closed set has a closed neighborhood of almost the same length. -/
theorem exists_cthickening {D : Set 𝕋} (hD : IsClosed D) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, len (Metric.cthickening η D) < len D + ε := by
  have h1 := tendsto_measure_cthickening_of_isClosed (μ := (volume : Measure 𝕋))
    ⟨1, one_pos, measure_ne_top _ _⟩ hD
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  have h3 := (h2.eventually_lt_const (show len D < len D + ε by linarith)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨η, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
  exact ⟨η, h5, h4⟩

/-- An open neighborhood is exhausted by finitely many slightly smaller balls. -/
theorem exists_finite_balls (D : Set 𝕋) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset 𝕋, (F : Set 𝕋) ⊆ D ∧ ∃ κ > 0,
      len (Metric.thickening r D) - ε ≤ len (⋃ φ ∈ F, Metric.ball φ (r - κ)) := by
  classical
  obtain ⟨C, hC, hCc, hCl⟩ := Metric.isOpen_thickening.measurableSet.exists_isCompact_lt_add
    (μ := (volume : Measure 𝕋)) (A := Metric.thickening r D) (measure_ne_top _ _)
    (ENNReal.ofReal_pos.2 hε).ne'
  have hcov : ∀ ψ ∈ C, ∃ φ ∈ D, ∃ κ > 0, dist ψ φ < r - κ := by
    intro ψ hψ
    obtain ⟨φ, hφ, h⟩ := Metric.mem_thickening_iff.1 (hC hψ)
    exact ⟨φ, hφ, (r - dist ψ φ) / 2, by linarith, by linarith⟩
  choose! φ hφ κ hκ hd using hcov
  obtain ⟨T, hT, hT'⟩ := hCc.elim_nhds_subcover (fun ψ => Metric.ball (φ ψ) (r - κ ψ))
    fun ψ hψ => Metric.isOpen_ball.mem_nhds (hd ψ hψ)
  obtain ⟨κ₀, hκ₀, hκ₁⟩ : ∃ κ₀ > 0, ∀ ψ ∈ T, κ₀ ≤ κ ψ := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨ψ, hψ, hmin⟩ := exists_min_image T κ hne
      exact ⟨κ ψ, hκ ψ (hT ψ hψ), hmin⟩
  refine ⟨T.image φ, ?_, κ₀, hκ₀, ?_⟩
  · intro z hz
    obtain ⟨ψ, hψ, rfl⟩ := mem_image.1 (mem_coe.1 hz)
    exact hφ ψ (hT ψ hψ)
  · have h1 : len (Metric.thickening r D) ≤ len C + ε := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
        hCl.le
      rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε.le] at this
    have h2 : len C ≤ len (⋃ z ∈ T.image φ, Metric.ball z (r - κ₀)) := by
      refine len_mono (hT'.trans ?_)
      intro z hz
      simp only [Set.mem_iUnion] at hz ⊢
      obtain ⟨ψ, hψ, hz⟩ := hz
      exact ⟨φ ψ, mem_image_of_mem φ hψ, Metric.ball_subset_ball (by linarith [hκ₁ ψ hψ]) hz⟩
    linarith

/-- Reflections preserve length. -/
theorem len_reflect (g : 𝕋) {D : Set 𝕋} (hD : IsClosed D) : len ((fun φ => g - φ) '' D) = len D := by
  have h1 : (fun φ => g - φ) '' D = (fun φ => g - φ) ⁻¹' D := by
    ext z
    constructor
    · rintro ⟨φ, hφ, rfl⟩; simpa using hφ
    · intro h; exact ⟨g - z, h, by simp⟩
  have h2 : MeasurePreserving (fun φ : 𝕋 => g - φ) volume volume :=
    Measure.measurePreserving_sub_left _ g
  rw [h1, len, len, h2.measure_preimage hD.measurableSet.nullMeasurableSet]

theorem isClosed_reflect (g : 𝕋) {D : Set 𝕋} (hD : IsClosed D) :
    IsClosed ((fun φ => g - φ) '' D) :=
  ((hD.isCompact).image (by fun_prop)).isClosed

/-- If an arc contains a shorter arc then the centers are close. -/
theorem center_le {a b : 𝕋} {r s : ℝ} (hr : 0 ≤ r) (hs : s < 1 / 2)
    (h : Metric.closedBall a r ⊆ Metric.closedBall b s) : ‖a - b‖ ≤ s - r := by
  obtain ⟨t, ht, ht1, ht2⟩ := exists_lift (a - b)
  have key : ∀ p : ℝ, |p| ≤ r → |t + p| ≤ 1 / 2 → |t + p| ≤ s := by
    intro p hp hp'
    have h1 : a + ((p : ℝ) : 𝕋) ∈ Metric.closedBall b s := h (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (norm_coe_le _).trans hp)
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm, ← ht, ← AddCircle.coe_add,
      norm_coe_of_le hp'] at h1
    exact h1
  rw [← ht1]
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht2 ⊢
    rcases le_or_gt (t + r) (1 / 2) with h1 | h1
    · have := key r (abs_of_nonneg hr).le (by rw [abs_of_nonneg (by linarith)]; exact h1)
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    · have := key (1 / 2 - t) (by rw [abs_of_nonneg (by linarith)]; linarith) (by
        rw [add_sub_cancel, abs_of_pos (by norm_num)])
      rw [add_sub_cancel, abs_of_pos (by norm_num)] at this
      linarith
  · rw [abs_of_neg h0] at ht2 ⊢
    rcases le_or_gt (-t + r) (1 / 2) with h1 | h1
    · have := key (-r) (by rw [abs_neg, abs_of_nonneg hr]) (by
        rw [abs_of_nonpos (by linarith)]; linarith)
      rw [abs_of_nonpos (by linarith)] at this
      linarith
    · have := key (-(1 / 2) - t) (by rw [abs_of_nonpos (by linarith)]; linarith) (by
        rw [add_sub_cancel, abs_neg, abs_of_pos (by norm_num)])
      rw [add_sub_cancel, abs_neg, abs_of_pos (by norm_num)] at this
      linarith

end AckelsbergRichterStability
