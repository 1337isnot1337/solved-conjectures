import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# How often a boundary point survives a small shift

Let `D` be a symmetric closed convex set with the origin in its interior and let `v` be a boundary
point. The set of small shifts `h` with `v - h ∈ D` fills at most half of a ball, and exactly half
when `D` is flat at `v`.
-/

open Set Metric Topology MeasureTheory Filter

namespace ErdosRogersStarNumber

namespace Survival

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E} {v : E} {ρ : ℝ}

/-- The shifts `h` in a ball that keep `v` in `D`. -/
def shifts (D : Set E) (v : E) (ρ : ℝ) : Set E := {h ∈ ball 0 ρ | v - h ∈ D}

/-- `D` contains a flat disc of codimension one about `v`. -/
def Flat (D : Set E) (v : E) : Prop :=
  ∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∃ ρ > 0, ∀ h, ‖h‖ < ρ → f h = 0 → v + h ∈ D

/-- A supporting functional at a point that is not interior. -/
theorem exists_support (hc : Convex ℝ D) (h0 : (0 : E) ∈ interior D) (hv : v ∉ interior D) :
    ∃ f : StrongDual ℝ E, 0 < f v ∧ ∀ u ∈ D, f u ≤ f v := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hv
  refine ⟨f, by simpa using hf 0 h0, fun u hu => ?_⟩
  have h1 : u ∈ closure (interior D) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0⟩]
    exact subset_closure hu
  exact closure_minimal (fun x hx => (hf x hx).le) (isClosed_le f.continuous continuous_const) h1

theorem ne_zero_of_pos {f : StrongDual ℝ E} (h : 0 < f v) : f ≠ 0 := fun h0 => by simp [h0] at h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurableSet_shifts (hD : IsClosed D) : MeasurableSet (shifts D v ρ) :=
  measurableSet_ball.inter (hD.preimage (continuous_const.sub continuous_id)).measurableSet

theorem volume_ball_ne_top : volume (ball (0 : E) ρ) ≠ ⊤ := measure_ball_lt_top.ne

/-- A hyperplane through the origin cuts a ball in two halves. -/
theorem half_ball {f : StrongDual ℝ E} (hf : f ≠ 0) :
    volume.real (ball (0 : E) ρ ∩ {h | 0 < f h}) = volume.real (ball (0 : E) ρ) / 2 := by
  have h0 : volume {h : E | f h = 0} = 0 := by
    have h1 : LinearMap.ker (f : E →ₗ[ℝ] ℝ) ≠ ⊤ := fun h => hf (by
      ext x; exact (LinearMap.mem_ker (f := (f : E →ₗ[ℝ] ℝ))).1 (h ▸ Submodule.mem_top))
    exact Measure.addHaar_submodule volume _ h1
  have hm : MeasurableSet {h : E | f h < 0} := (isOpen_lt f.continuous continuous_const).measurableSet
  have h2 : volume.real (ball (0 : E) ρ ∩ {h | 0 < f h}) =
      volume.real (ball (0 : E) ρ ∩ {h | f h < 0}) := by
    have h3 := Measure.measure_neg (volume : Measure E) (ball (0 : E) ρ ∩ {h | f h < 0})
    have h4 : -(ball (0 : E) ρ ∩ {h | f h < 0}) = ball (0 : E) ρ ∩ {h | 0 < f h} := by
      ext x; simp
    rw [h4] at h3
    rw [measureReal_def, measureReal_def, h3]
  have h5 : ball (0 : E) ρ =ᵐ[volume]
      (ball (0 : E) ρ ∩ {h | 0 < f h} ∪ ball (0 : E) ρ ∩ {h | f h < 0} : Set E) := by
    refine (ae_iff.2 ?_ : ∀ᵐ x : E, _ = _)
    refine measure_mono_null (fun x hx => ?_) h0
    by_contra hx0
    refine hx (propext ⟨fun hb => ?_, fun hb => hb.elim (·.1) (·.1)⟩)
    rcases lt_or_gt_of_ne (hx0 : f x ≠ 0) with h | h
    · exact Or.inr ⟨hb, h⟩
    · exact Or.inl ⟨hb, h⟩
  have h6 := measureReal_congr h5
  have hdis : Disjoint (ball (0 : E) ρ ∩ {h | 0 < f h}) (ball (0 : E) ρ ∩ {h | f h < 0}) :=
    disjoint_left.2 fun x h h' => lt_asymm (show 0 < f x from h.2) h'.2
  rw [measureReal_union hdis
    (measurableSet_ball.inter hm)
    (measure_ne_top_of_subset inter_subset_left volume_ball_ne_top)
    (measure_ne_top_of_subset inter_subset_left volume_ball_ne_top), ← h2] at h6
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shifts_subset {f : StrongDual ℝ E} (hf : ∀ u ∈ D, f u ≤ f v) :
    shifts D v ρ ⊆ ball 0 ρ ∩ {h | 0 ≤ f h} := by
  rintro h ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have := hf _ h2
  rw [map_sub] at this
  change 0 ≤ f h
  linarith

theorem half_ball_le {f : StrongDual ℝ E} (hf : f ≠ 0) :
    volume.real (ball (0 : E) ρ ∩ {h | 0 ≤ f h}) = volume.real (ball (0 : E) ρ) / 2 := by
  have h1 : ball (0 : E) ρ \ (ball (0 : E) ρ ∩ {h | 0 < -f h}) = ball (0 : E) ρ ∩ {h | 0 ≤ f h} := by
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, Set.mem_ofPred_eq, not_and, not_lt, neg_nonpos]
    tauto
  have h2 := half_ball (ρ := ρ) (neg_ne_zero.2 hf)
  have hm : MeasurableSet {h : E | 0 < -f h} :=
    (isOpen_lt continuous_const f.continuous.neg).measurableSet
  rw [← h1, measureReal_sdiff inter_subset_left (measurableSet_ball.inter hm) volume_ball_ne_top]
  change volume.real (ball (0 : E) ρ ∩ {h | 0 < -f h}) = _ at h2
  rw [h2]; ring

/-- At most half of the shifts keep a boundary point. -/
theorem shifts_le (hc : Convex ℝ D) (h0 : (0 : E) ∈ interior D) (hv : v ∉ interior D) :
    volume.real (shifts D v ρ) ≤ volume.real (ball (0 : E) ρ) / 2 := by
  obtain ⟨f, hf0, hf⟩ := exists_support hc h0 hv
  rw [← half_ball_le (ne_zero_of_pos hf0)]
  exact measureReal_mono (shifts_subset hf)
    (measure_ne_top_of_subset inter_subset_left volume_ball_ne_top)

/-- Some shifts keep the point. -/
theorem shifts_pos (hc : Convex ℝ D) (h0 : (0 : E) ∈ interior D) (hv : v ∈ D) (hρ : 0 < ρ) :
    0 < volume.real (shifts D v ρ) := by
  have h1 : (0 : E) ∈ closure (interior (shifts D v ρ)) := by
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v ∈ interior (shifts D v ρ) := by
      have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v ∈ ball (0 : E) ρ := by
        have : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
          have : Continuous fun t : ℝ => t • v := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        exact this.eventually (ball_mem_nhds _ hρ)
      filter_upwards [h3, Ioo_mem_nhdsGT one_pos] with t ht ht1
      rw [mem_interior_iff_mem_nhds]
      have h4 : v - t • v ∈ interior D := by
        have := hc.combo_self_interior_mem_interior hv h0 (by linarith [ht1.2] : (0 : ℝ) ≤ 1 - t)
          ht1.1 (by ring)
        rwa [smul_zero, add_zero, sub_smul, one_smul] at this
      filter_upwards [isOpen_ball.mem_nhds ht,
        (continuous_const.sub continuous_id).tendsto (t • v) (mem_interior_iff_mem_nhds.1 h4)]
        with h h5 h6 using ⟨h5, h6⟩
    have h3 : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t • v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto h3 h2
  have h2 : (interior (shifts D v ρ)).Nonempty := closure_nonempty_iff.1 ⟨0, h1⟩
  have h3 : 0 < volume (shifts D v ρ) :=
    (isOpen_interior.measure_pos _ h2).trans_le (measure_mono interior_subset)
  exact ENNReal.toReal_pos h3.ne' (measure_ne_top_of_subset (sep_subset _ _) volume_ball_ne_top)

/-- If half of the shifts keep the point, then `D` is flat there. -/
theorem flat_of_eq (hD : IsClosed D) (hc : Convex ℝ D) (h0 : (0 : E) ∈ interior D)
    (hv : v ∉ interior D) (hρ : 0 < ρ)
    (h : volume.real (shifts D v ρ) = volume.real (ball (0 : E) ρ) / 2) : Flat D v := by
  obtain ⟨f, hf0, hf⟩ := exists_support hc h0 hv
  have hfne := ne_zero_of_pos hf0
  have key : ∀ h ∈ ball (0 : E) ρ, 0 < f h → v - h ∈ D := by
    intro h₀ hb hpos
    by_contra hn
    set U : Set E := ball 0 ρ ∩ {h | 0 < f h} ∩ {h | v - h ∈ Dᶜ}
    have hU : IsOpen U := (isOpen_ball.inter (isOpen_lt continuous_const f.continuous)).inter
      (hD.isOpen_compl.preimage (continuous_const.sub continuous_id))
    have h1 : 0 < volume U := hU.measure_pos _ ⟨h₀, ⟨hb, hpos⟩, hn⟩
    have h2 : shifts D v ρ ∪ U ⊆ ball 0 ρ ∩ {h | 0 ≤ f h} :=
      union_subset (shifts_subset hf) fun x hx => ⟨hx.1.1, show 0 ≤ f x from le_of_lt hx.1.2⟩
    have hfin : volume (ball (0 : E) ρ ∩ {h | 0 ≤ f h}) ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_left volume_ball_ne_top
    have h3 := measureReal_mono h2 hfin
    rw [half_ball_le hfne, measureReal_union (disjoint_left.2 fun x hx hx' => hx'.2 hx.2)
      hU.measurableSet (measure_ne_top_of_subset (subset_union_left.trans h2) hfin)
      (measure_ne_top_of_subset (subset_union_right.trans h2) hfin), h] at h3
    have h4 : 0 < volume.real U := ENNReal.toReal_pos h1.ne'
      (measure_ne_top_of_subset (subset_union_right.trans h2) hfin)
    linarith
  refine ⟨f, hfne, ρ, hρ, fun h hh hfh => ?_⟩
  have h1 : Tendsto (fun t : ℝ => v - (-h + t • v)) (𝓝[>] 0) (𝓝 (v + h)) := by
    have : Continuous fun t : ℝ => v - (-h + t • v) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hD.mem_of_tendsto h1 ?_
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, -h + t • v ∈ ball (0 : E) ρ := by
    have h3 : Tendsto (fun t : ℝ => -h + t • v) (𝓝[>] 0) (𝓝 (-h)) := by
      have : Continuous fun t : ℝ => -h + t • v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h3.eventually (isOpen_ball.mem_nhds (by simpa using hh))
  filter_upwards [h2, self_mem_nhdsWithin] with t ht ht0
  exact key _ ht (by simpa [hfh] using mul_pos ht0 hf0)

/-- At a flat point exactly half of the small shifts keep the point. -/
theorem exists_eq_of_flat (hc : Convex ℝ D)
    (h0 : (0 : E) ∈ interior D) (hv : v ∉ interior D) (hfl : Flat D v) :
    ∃ ρ₀ > 0, ∀ ρ ≤ ρ₀, volume.real (shifts D v ρ) = volume.real (ball (0 : E) ρ) / 2 := by
  obtain ⟨g, hg0, r, hr, hg⟩ := hfl
  obtain ⟨f, hf0, hf⟩ := exists_support hc h0 hv
  have hfne := ne_zero_of_pos hf0
  -- the supporting functional vanishes on the disc
  have h1 : ∀ h, g h = 0 → f h = 0 := by
    intro h hh
    by_contra hne
    set t : ℝ := r / (2 * ‖h‖) with ht
    have hn : 0 < ‖h‖ := norm_pos_iff.2 fun h' => hne (by simp [h'])
    have ht0 : 0 < t := by positivity
    have hsmall : ∀ s : ℝ, |s| = t → f (s • h) ≤ 0 := by
      intro s hs
      have h2 := hf _ (hg (s • h) (by
        rw [norm_smul, Real.norm_eq_abs, hs, ht]; field_simp; linarith) (by simp [hh]))
      rw [map_add] at h2
      linarith
    have h2 := hsmall t (abs_of_pos ht0)
    have h3 := hsmall (-t) (by rw [abs_neg, abs_of_pos ht0])
    simp only [map_smul, smul_eq_mul] at h2 h3
    have h4 : t * f h = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h4 | h4
    · exact ht0.ne' h4
    · exact hne h4
  have h2 : ∀ h, f h = 0 → g h = 0 := by
    intro h hh
    have h3 := h1 (g h • v - g v • h) (by simp [mul_comm])
    rw [map_sub, map_smul, map_smul, hh, smul_zero, sub_zero, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_right hf0.ne'
  -- a small shift is a small step in the disc followed by a step to the origin
  have h3 : ∀ᶠ h in 𝓝 (0 : E), f h < f v ∧ ‖(1 - f h / f v)⁻¹ • ((f h / f v) • v - h)‖ < r := by
    have hc1 : ContinuousAt (fun h : E => (1 - f h / f v)⁻¹ • ((f h / f v) • v - h)) 0 := by
      have h4 : ContinuousAt (fun h : E => (1 - f h / f v)⁻¹) 0 :=
        ContinuousAt.inv₀ (by fun_prop) (by simp)
      exact h4.smul (by fun_prop)
    refine (f.continuous.tendsto' 0 0 (map_zero f) |>.eventually (gt_mem_nhds hf0)).and ?_
    have h5 := hc1.norm
    refine h5.eventually (gt_mem_nhds ?_)
    simpa using hr
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 h3
  refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
  refine le_antisymm (shifts_le hc h0 hv) ?_
  rw [← half_ball hfne]
  refine measureReal_mono (fun h hh => ⟨hh.1, ?_⟩)
    (measure_ne_top_of_subset (sep_subset _ _) volume_ball_ne_top)
  obtain ⟨h4, h5⟩ := hball h (ball_subset_ball hρ hh.1)
  set l := f h / f v with hl
  have hl1 : l < 1 := (div_lt_one hf0).2 h4
  have hl0 : 0 < l := div_pos hh.2 hf0
  have hfl : l * f v = f h := div_mul_cancel₀ _ hf0.ne'
  have h6 := hg _ h5 (h2 _ (by simp [hfl]))
  have h7 := hc h6 (interior_subset h0) (by linarith : (0 : ℝ) ≤ 1 - l) hl0.le (by ring)
  have h8 : (1 - l) • (v + (1 - l)⁻¹ • (l • v - h)) + l • (0 : E) = v - h := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ (by linarith)]; module
  rwa [h8] at h7

end Survival

end ErdosRogersStarNumber
