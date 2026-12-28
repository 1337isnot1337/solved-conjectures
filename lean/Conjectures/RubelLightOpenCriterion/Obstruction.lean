import Conjectures.RubelLightOpenCriterion.Critical
import Conjectures.RubelLightOpenCriterion.Mapping
import Mathlib.Analysis.Calculus.Implicit

/-!
# The topological obstruction

Close to a regular point `y` of a differentiable function `v`, the set `v > v y` is connected.
Close to a point on the third axis where `φ` has a local maximum, the set where the first component
`u` of the mapping is larger than at that point has two parts, which are separated by `x₁ = 0`.
-/

open Set Filter Topology

namespace RubelLightOpenCriterion

/-- Close to a regular point the strict superlevel sets are connected. -/
lemma exists_nhds_isPreconnected {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → ℝ} {y : E} (hv : AnalyticAt ℝ v y) (hv' : fderiv ℝ v y ≠ 0)
    {N : Set E} (hN : N ∈ 𝓝 y) :
    ∃ N' ⊆ N, N' ∈ 𝓝 y ∧ IsPreconnected (N' ∩ {z | v y < v z}) := by
  have hs : HasStrictFDerivAt v (fderiv ℝ v y) y := hv.hasStrictFDerivAt
  have hr : (fderiv ℝ v y).range = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective ?_)
    exact fun h ↦ hv' (ContinuousLinearMap.coe_injective h)
  let Φ := hs.implicitToOpenPartialHomeomorph v (fderiv ℝ v y) hr
  have hΦy : Φ y = (v y, 0) := hs.implicitToOpenPartialHomeomorph_self hr
  have hsrc : y ∈ Φ.source := hs.mem_implicitToOpenPartialHomeomorph_source hr
  have hfst : ∀ z, (Φ z).1 = v z := hs.implicitToOpenPartialHomeomorph_fst hr
  have h1 : Φ.target ∩ Φ.symm ⁻¹' N ∈ 𝓝 (Φ y) := by
    refine inter_mem (Φ.open_target.mem_nhds (Φ.map_source hsrc)) ?_
    exact Φ.continuousAt_symm (Φ.map_source hsrc) (by rwa [Φ.left_inv hsrc])
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 h1
  rw [hΦy, ← ball_prod_same] at hB
  let B := Metric.ball (v y) ε ×ˢ Metric.ball (0 : (fderiv ℝ v y).ker) ε
  refine ⟨Φ.symm '' B, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hB hp).2
  · have h2 : Φ.source ∩ Φ ⁻¹' B ∈ 𝓝 y := by
      refine inter_mem (Φ.open_source.mem_nhds hsrc) (Φ.continuousAt hsrc ?_)
      rw [hΦy]
      exact prod_mem_nhds (Metric.ball_mem_nhds _ hε) (Metric.ball_mem_nhds _ hε)
    filter_upwards [h2] with z hz
    exact ⟨Φ z, hz.2, Φ.left_inv hz.1⟩
  · have h3 : Φ.symm '' B ∩ {z | v y < v z} =
        Φ.symm '' ((Metric.ball (v y) ε ∩ Ioi (v y)) ×ˢ Metric.ball 0 ε) := by
      ext z
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hz⟩
        have h4 : v (Φ.symm p) = p.1 := by rw [← hfst, Φ.right_inv (hB hp).1]
        exact ⟨p, ⟨⟨hp.1, by simpa [h4] using hz⟩, hp.2⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        have hp' : p ∈ B := ⟨hp.1.1, hp.2⟩
        have h4 : v (Φ.symm p) = p.1 := by rw [← hfst, Φ.right_inv (hB hp').1]
        exact ⟨⟨p, hp', rfl⟩, by simpa [h4] using hp.1.2⟩
    rw [h3]
    have h5 : IsPreconnected (Metric.ball (v y) ε ∩ Ioi (v y)) :=
      ((convex_ball _ _).inter (convex_Ioi _)).isPreconnected
    refine (h5.prod (convex_ball _ _).isPreconnected).image _ (Φ.continuousOn_symm.mono ?_)
    exact fun p hp ↦ (hB ⟨hp.1.1, hp.2⟩).1

section

variable {n : ℕ} (hn : 3 ≤ n)

/-- The point with the third coordinate `s` and all other coordinates `0`. -/
noncomputable def axisPoint (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨2, by omega⟩ s

lemma continuous_euclideanSingle (i : Fin n) :
    Continuous fun t : ℝ ↦ (EuclideanSpace.single i t : EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuous_toLp 2 _).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i).continuous

lemma continuous_axisPoint : Continuous (axisPoint hn) := continuous_euclideanSingle _

end

/-- **Part 2 of the theorem.** Near the origin the first component of the mapping is not
homeomorphic to any real analytic function. -/
theorem not_analytic_after_homeomorph {n : ℕ} (hn : 3 ≤ n) {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : W ∈ 𝓝 0) :
    ¬ ∃ (W' : Set (EuclideanSpace ℝ (Fin n))) (h : W ≃ₜ W') (v : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen W' ∧ AnalyticOnNhd ℝ v W' ∧ ∀ x : W, rubelFun hn x = v (h x) := by
  rintro ⟨W', h, v, hW', hv, huv⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  let ax : ℝ → EuclideanSpace ℝ (Fin n) := axisPoint hn
  have hax0 : ax 0 = 0 := by simp [ax, axisPoint]
  -- critical points close to the image of the origin have the critical value `0`
  let o : W := ⟨0, mem_of_mem_nhds hW⟩
  have hvo : v (h o) = 0 := by rw [← huv]; simp [rubelFun, o]
  have hcrit := eventually_eq_of_fderiv_eq_zero (hv _ (h o).2)
  rw [hvo] at hcrit
  have h1 : ∀ᶠ x : W in 𝓝 o, fderiv ℝ v (h x) = 0 → v (h x) = 0 :=
    (continuous_subtype_val.comp h.continuous).continuousAt.eventually hcrit
  have h2 : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), x ∈ interior W ∧
      ∀ hx : x ∈ W, fderiv ℝ v (h ⟨x, hx⟩) = 0 → v (h ⟨x, hx⟩) = 0 := by
    have hWi : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), x ∈ interior W := interior_mem_nhds.2 hW
    refine hWi.and ?_
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [h1] with x hx hxW using hx ⟨x, hxW⟩ rfl
  have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), ax s ∈ interior W ∧
      ∀ hx : ax s ∈ W, fderiv ℝ v (h ⟨ax s, hx⟩) = 0 → v (h ⟨ax s, hx⟩) = 0 := by
    have := (continuous_axisPoint hn).tendsto 0
    rw [show axisPoint hn 0 = 0 from hax0] at this
    exact this.eventually h2
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h3
  -- a local maximum of `φ` gives a point that has to be regular
  obtain ⟨s, hs0, hsε, hφs, hmax⟩ := exists_localMax hε
  obtain ⟨hpW, hreg⟩ := h3 s (by simpa [abs_of_pos hs0] using hsε)
  have hpW' : ax s ∈ W := interior_subset hpW
  let p : W := ⟨ax s, hpW'⟩
  have hup : rubelFun hn (ax s) = phi s := by simp [rubelFun, ax, axisPoint]
  have hvp : v (h p) = phi s := by rw [← huv]; exact hup
  have hfd : fderiv ℝ v (h p) ≠ 0 := fun h0 ↦ hφs.ne' (hvp ▸ hreg hpW' h0)
  -- the neighbourhood of the point in which `φ x₃` is not larger than `φ s`
  let V : Set (EuclideanSpace ℝ (Fin n)) := {x | phi (x i₂) ≤ phi s}
  have hV : V ∈ 𝓝 (ax s) := by
    have h4 : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₂) (𝓝 (ax s)) (𝓝 s) := by
      have := (continuous_coord i₂).tendsto (ax s)
      simpa [ax, axisPoint, i₂] using this
    exact h4.eventually hmax
  let k : W' → EuclideanSpace ℝ (Fin n) := fun z ↦ (h.symm z : EuclideanSpace ℝ (Fin n))
  have hk : Continuous k := continuous_subtype_val.comp h.symm.continuous
  have hkh : ∀ x : W, k (h x) = x := fun x ↦ by simp [k]
  have hN : Subtype.val '' (k ⁻¹' V) ∈ 𝓝 ((h p : W') : EuclideanSpace ℝ (Fin n)) := by
    refine hW'.isOpenEmbedding_subtypeVal.image_mem_nhds.2 (hk.continuousAt ?_)
    rw [hkh]; exact hV
  obtain ⟨N', hN'N, hN', hconn⟩ := exists_nhds_isPreconnected (hv _ (h p).2) hfd hN
  rw [hvp] at hconn
  -- the corresponding connected set around the point
  let C : Set W' := Subtype.val ⁻¹' (N' ∩ {z | phi s < v z})
  have hCim : Subtype.val '' C = N' ∩ {z | phi s < v z} := by
    refine image_preimage_eq_of_subset ?_
    rintro z ⟨hz, -⟩
    obtain ⟨w, -, rfl⟩ := hN'N hz
    exact ⟨w, rfl⟩
  have hC : IsPreconnected C := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, hCim]
    exact hconn
  have hI : IsPreconnected ((fun z : W' ↦ k z i₀) '' C) :=
    hC.image _ ((continuous_coord i₀).comp hk).continuousOn
  -- the points on both sides of the plane `x₁ = 0`
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ ax s + EuclideanSpace.single i₀ t
  have hγ : Continuous γ :=
    continuous_const.add (continuous_euclideanSingle _)
  have hγ0 : γ 0 = ax s := by simp [γ]
  have h5 : ∀ᶠ x : W in 𝓝 p, ((h x : W') : EuclideanSpace ℝ (Fin n)) ∈ N' :=
    (continuous_subtype_val.comp h.continuous).continuousAt.eventually hN'
  have h6 : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ hx : γ t ∈ W,
      ((h ⟨γ t, hx⟩ : W') : EuclideanSpace ℝ (Fin n)) ∈ N' := by
    rw [nhds_subtype_eq_comap, eventually_comap] at h5
    have h7 : ∀ᶠ x in 𝓝 (ax s), ∃ hx : x ∈ W,
        ((h ⟨x, hx⟩ : W') : EuclideanSpace ℝ (Fin n)) ∈ N' := by
      filter_upwards [h5, mem_interior_iff_mem_nhds.1 hpW] with x hx hxW
        using ⟨hxW, hx ⟨x, hxW⟩ rfl⟩
    have h8 := hγ.tendsto 0
    rw [hγ0] at h8
    exact h8.eventually h7
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff_ball.1 h6
  have hγi : ∀ t, γ t i₀ = t := fun t ↦ by simp [γ, ax, axisPoint, i₀]
  have hγu : ∀ t, rubelFun hn (γ t) = t ^ 2 + phi s := fun t ↦ by
    simp [rubelFun, γ, ax, axisPoint, i₀]
  have h9 : ∀ t, |t| < δ → t ≠ 0 → t ∈ (fun z : W' ↦ k z i₀) '' C := by
    intro t ht ht0
    obtain ⟨hx, hxN⟩ := h6 t (by simpa using ht)
    refine ⟨h ⟨γ t, hx⟩, ⟨hxN, ?_⟩, by simp only [hkh, hγi]⟩
    change phi s < v (h ⟨γ t, hx⟩)
    rw [← huv]
    simp only [hγu]
    have : 0 < t ^ 2 := by positivity
    linarith
  have h10 : (0 : ℝ) ∈ (fun z : W' ↦ k z i₀) '' C := by
    refine hI.Icc_subset (h9 (-(δ / 2)) ?_ ?_) (h9 (δ / 2) ?_ ?_) ⟨?_, ?_⟩
    · rw [abs_neg, abs_of_pos (by positivity)]; linarith
    · have : 0 < δ / 2 := by positivity
      exact (neg_lt_zero.2 this).ne
    · rw [abs_of_pos (by positivity)]; linarith
    · positivity
    · linarith
    · positivity
  obtain ⟨z, ⟨hzN, hzv⟩, hz0⟩ := h10
  obtain ⟨z', hz', hzz'⟩ := hN'N hzN
  obtain rfl : z' = z := Subtype.val_injective hzz'
  have h11 : rubelFun hn (k z') = v z' := by
    have := huv (h.symm z')
    rwa [h.apply_symm_apply] at this
  have h12 : phi (k z' i₂) ≤ phi s := hz'
  have h13 : phi s < v z' := hzv
  have h14 : k z' i₀ = 0 := hz0
  have h15 : rubelFun hn (k z') = k z' i₀ ^ 2 - k z' i₁ ^ 2 + phi (k z' i₂) := rfl
  rw [h14] at h15
  nlinarith [sq_nonneg (k z' i₁)]

end RubelLightOpenCriterion
