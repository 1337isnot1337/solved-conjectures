import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# M-sets and positively curved spheres

Definitions, and Proposition 2 of the written proof: if the unit sphere of a finite-dimensional
real normed space is a hypersurface of class `C²` with positive definite second fundamental form,
then every M-set is finite.  The proof here does not pass to a graph.  It uses a local defining
function `g` and a limit direction of the vectors `(y - x) / 2` in the tangent space.
-/

namespace InfiniteMidpointSets

open Filter Topology Set
open scoped RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An *M-set*: all its vectors have norm greater than one, and the midpoint of any two distinct
vectors is a unit vector. -/
def IsMSet (S : Set X) : Prop :=
  (∀ x ∈ S, 1 < ‖x‖) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖(1 / 2 : ℝ) • (x + y)‖ = 1

variable (X) in
/-- The norm is differentiable away from zero. -/
def IsSmoothSpace : Prop := ∀ x : X, x ≠ 0 → DifferentiableAt ℝ (fun y : X => ‖y‖) x

variable (X) in
/-- The unit sphere is a hypersurface of class `C²` with positive definite second fundamental
form.  Near each unit vector `x` the sphere is the zero set of a function `g` of class `C²` whose
derivative at `x` is not zero, and the second derivative of `g` at `x` is positive definite on the
tangent space, the kernel of the first derivative. -/
def HasPositivelyCurvedSphere : Prop :=
  ∀ x : X, ‖x‖ = 1 → ∃ g : X → ℝ, ContDiffAt ℝ 2 g x ∧ fderiv ℝ g x ≠ 0 ∧
    (∀ᶠ y in 𝓝 x, ‖y‖ = 1 ↔ g y = 0) ∧
    ∀ v : X, v ≠ 0 → fderiv ℝ g x v = 0 → 0 < fderiv ℝ (fderiv ℝ g) x v v

lemma IsMSet.norm_add {S : Set X} (hS : IsMSet S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (h : x ≠ y) : ‖x + y‖ = 2 := by
  have := hS.2 x hx y hy h
  rw [norm_smul] at this
  norm_num at this
  linarith

lemma IsMSet.norm_le {S : Set X} (hS : IsMSet S) (hinf : S.Infinite) {x : X} (hx : x ∈ S) :
    ‖x‖ ≤ 3 := by
  obtain ⟨y, hy, hyx⟩ := hinf.exists_notMem_finite (finite_singleton x)
  obtain ⟨z, hz, hzx⟩ := hinf.exists_notMem_finite (toFinite {x, y})
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hyx hzx
  have h1 := hS.norm_add hx hy (Ne.symm hyx)
  have h2 := hS.norm_add hx hz (Ne.symm hzx.1)
  have h3 := hS.norm_add hy hz (Ne.symm hzx.2)
  have h4 : (2 : ℝ) • x = (x + y) + (x + z) - (y + z) := by module
  have h5 : ‖(2 : ℝ) • x‖ ≤ 2 + 2 + 2 := by
    rw [h4, ← h1]
    nth_rewrite 2 [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [h3]
    linarith [norm_add_le (x + y) (x + z)]
  rw [norm_smul] at h5
  norm_num at h5
  linarith

/-- Second difference of a function of class `C²`. -/
lemma second_difference {g : X → ℝ} {x : X} (hg : ContDiffAt ℝ 2 g x) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ a b : X, ‖a‖ < r → ‖b‖ < r →
      |g (x + a + b) - g (x + a) - g (x + b) + g x - fderiv ℝ (fderiv ℝ g) x b a|
        ≤ η * ‖b‖ * ‖a‖ := by
  have h1 : HasStrictFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt one_ne_zero
  have h2 := h1.isLittleO.def hη
  have h3 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  rw [nhds_prod_eq] at h2
  obtain ⟨p, hp, hp'⟩ := eventually_prod_self_iff
    (r := fun y z => ‖fderiv ℝ g y - fderiv ℝ g z - fderiv ℝ (fderiv ℝ g) x (y - z)‖
      ≤ η * ‖y - z‖) |>.1 h2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hp h3)
  refine ⟨r / 2, by positivity, fun a b ha hb => ?_⟩
  set Q := fderiv ℝ (fderiv ℝ g) x
  have hmem : ∀ u ∈ Metric.ball (0 : X) (r / 2), x + u + b ∈ Metric.ball x r ∧
      x + u ∈ Metric.ball x r := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    constructor
    · rw [mem_ball_iff_norm, show x + u + b - x = u + b by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
    · rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
  have hd : ∀ u ∈ Metric.ball (0 : X) (r / 2),
      HasFDerivWithinAt (fun u => g (x + u + b) - g (x + u) - Q b u)
        (fderiv ℝ g (x + u + b) - fderiv ℝ g (x + u) - Q b) (Metric.ball 0 (r / 2)) u := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := hmem u hu
    have e1 : HasFDerivAt (fun u => g (x + u + b)) (fderiv ℝ g (x + u + b)) u := by
      have h4 := (hball hu1).2.hasFDerivAt
      have h5 : HasFDerivAt (fun u : X => x + u + b) (ContinuousLinearMap.id ℝ X) u :=
        ((hasFDerivAt_id u).const_add x).add_const b
      exact h4.comp u h5
    have e2 : HasFDerivAt (fun u => g (x + u)) (fderiv ℝ g (x + u)) u := by
      have h4 := (hball hu2).2.hasFDerivAt
      have h5 : HasFDerivAt (fun u : X => x + u) (ContinuousLinearMap.id ℝ X) u :=
        (hasFDerivAt_id u).const_add x
      exact h4.comp u h5
    exact ((e1.sub e2).sub (Q b).hasFDerivAt).hasFDerivWithinAt
  have hbd : ∀ u ∈ Metric.ball (0 : X) (r / 2),
      ‖fderiv ℝ g (x + u + b) - fderiv ℝ g (x + u) - Q b‖ ≤ η * ‖b‖ := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := hmem u hu
    have := hp' _ (hball hu1).1 _ (hball hu2).1
    simpa using this
  have := (convex_ball (0 : X) (r / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbd
    (Metric.mem_ball_self (by positivity)) (mem_ball_zero_iff.2 ha)
  simp only [add_zero, map_zero, sub_zero, Real.norm_eq_abs] at this
  convert this using 2
  ring

/-- Proposition 2: if the unit sphere of a finite-dimensional real normed space is a `C²`
hypersurface with positive definite second fundamental form, then every M-set is finite. -/
theorem IsMSet.finite [FiniteDimensional ℝ X] (hX : HasPositivelyCurvedSphere X) {S : Set X}
    (hS : IsMSet S) : S.Finite := by
  by_contra hinf
  change S.Infinite at hinf
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  obtain ⟨x, -, hx⟩ := hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall (0 : X) 3)
    fun y hy => mem_closedBall_zero_iff.2 (hS.norm_le hinf hy)
  rw [accPt_iff_frequently_nhdsNE] at hx
  -- the filter of points of `S` near `x`
  set F : Filter X := 𝓝[≠] x ⊓ 𝓟 S with hF
  have hFne : F.NeBot := by
    rw [hF, inf_principal_neBot_iff]
    intro U hU
    obtain ⟨y, hy, hyU⟩ := (hx.and_eventually hU).exists
    exact ⟨y, hyU, hy⟩
  have hFS : ∀ᶠ y in F, y ∈ S := mem_inf_of_right (mem_principal_self S)
  have hFx : ∀ᶠ y in F, y ≠ x := mem_inf_of_left self_mem_nhdsWithin
  have hFle : F ≤ 𝓝 x := inf_le_left.trans nhdsWithin_le_nhds
  have hFother : ∀ y, ∀ᶠ z in F, z ≠ y := by
    intro y
    rcases eq_or_ne y x with rfl | h
    · exact hFx
    · exact hFle (isOpen_ne.mem_nhds h.symm)
  have hlim : ∀ y ∈ S, ‖y + x‖ = 2 := by
    intro y hy
    have h1 : Tendsto (fun z => ‖y + z‖) F (𝓝 ‖y + x‖) :=
      ((continuous_const.add continuous_id).norm.tendsto x).mono_left hFle
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hFS, hFother y] with z hz hzy
    exact (hS.norm_add hy hz hzy.symm).symm
  have hx1 : ‖x‖ = 1 := by
    have h1 : Tendsto (fun z => ‖z + x‖) F (𝓝 ‖x + x‖) :=
      ((continuous_id.add continuous_const).norm.tendsto x).mono_left hFle
    have h2 : ‖x + x‖ = 2 := tendsto_nhds_unique h1
      (tendsto_const_nhds.congr' (hFS.mono fun z hz => (hlim z hz).symm))
    rw [← two_smul ℝ x, norm_smul] at h2
    norm_num at h2
    exact h2
  obtain ⟨g, hg, -, hzero, hpos⟩ := hX x hx1
  have hgx : g x = 0 := hzero.self_of_nhds.1 hx1
  -- half differences and their directions
  set a : X → X := fun y => (1 / 2 : ℝ) • (y - x) with ha
  have ha0 : Tendsto a F (𝓝 0) := by
    have : Continuous a := by fun_prop
    have h := (this.tendsto x).mono_left hFle
    simpa [ha] using h
  have hane : ∀ᶠ y in F, a y ≠ 0 := hFx.mono fun y hy => by
    simpa [ha, sub_eq_zero] using hy
  set u : X → X := fun y => ‖a y‖⁻¹ • a y with hu
  have hu1 : ∀ᶠ y in F, u y ∈ Metric.sphere (0 : X) 1 := hane.mono fun y hy => by
    rw [mem_sphere_zero_iff_norm, hu]
    simp [norm_smul, hy]
  obtain ⟨w, hw, hcl⟩ := (isCompact_sphere (0 : X) 1).exists_clusterPt
    (f := map u F) (le_principal_iff.2 hu1)
  rw [mem_sphere_zero_iff_norm] at hw
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  -- pass to a finer filter along which the directions converge
  set G : Filter X := F ⊓ comap u (𝓝 w) with hG
  have hGne : G.NeBot := by
    rw [hG, inf_comm]
    exact neBot_inf_comap_iff_map'.2 hcl
  have hGF : G ≤ F := inf_le_left
  have hGu : Tendsto u G (𝓝 w) := tendsto_comap.mono_left inf_le_right
  have hone : ∀ᶠ y in G, g (x + a y) = 0 := by
    have h1 : Tendsto (fun y => x + a y) F (𝓝 x) := by simpa using ha0.const_add x
    filter_upwards [hGF hFS, hGF (h1.eventually hzero)] with y hy hy'
    refine hy'.1 ?_
    rw [show x + a y = (1 / 2 : ℝ) • (y + x) by simp only [ha]; module, norm_smul, hlim y hy]
    norm_num
  -- the limit direction is tangent
  have htan : fderiv ℝ g x w = 0 := by
    have h1 := (hg.differentiableAt (by norm_num)).hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h1
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    rw [zero_add]
    refine le_of_tendsto (((fderiv ℝ g x).continuous.abs.tendsto w).comp hGu) ?_
    filter_upwards [(ha0.mono_left hGF).eventually (h1.def hε), hone, hGF hane] with y hy hy0 hya
    have hn := norm_pos_iff.2 hya
    rw [hy0, hgx, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs] at hy
    simp only [Function.comp_apply, hu, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm]
    rw [inv_mul_le_iff₀ hn]
    linarith
  -- the second derivative vanishes on it
  have hQ := hpos w hw0 htan
  set Q := fderiv ℝ (fderiv ℝ g) x
  obtain ⟨r, hr, hdiff⟩ := second_difference hg (half_pos hQ)
  have hsmall : ∀ᶠ y in G, ‖a y‖ < r := by
    have := (ha0.mono_left hGF).norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds hr)
  have hev : ∀ᶠ y in G, ‖a y‖ < r ∧ g (x + a y) = 0 ∧ a y ≠ 0 ∧ y ∈ S := by
    filter_upwards [hsmall, hone, hGF hane, hGF hFS] with y h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hmid : ∀ᶠ y in F, ∀ᶠ z in F, g (x + a y + a z) = 0 := by
    have h1 : Tendsto (fun p : X × X => x + a p.1 + a p.2) (𝓝 (x, x)) (𝓝 x) := by
      have : Continuous fun p : X × X => x + a p.1 + a p.2 := by fun_prop
      have h := this.tendsto (x, x)
      simpa [ha] using h
    have h2 := h1.eventually hzero
    rw [nhds_prod_eq] at h2
    filter_upwards [hFle h2.curry, hFS] with y hy hyS
    filter_upwards [hFle hy, hFS, hFother y] with z hz hzS hzy
    refine hz.1 ?_
    rw [show x + a y + a z = (1 / 2 : ℝ) • (y + z) by simp only [ha]; module]
    exact hS.2 y hyS z hzS hzy.symm
  have hle : ∀ᶠ y in G, |Q w (u y)| ≤ Q w w / 2 := by
    filter_upwards [hev, hGF hmid] with y hy hym
    have hcont : Continuous fun t => |Q t (u y)| := by fun_prop
    refine le_of_tendsto ((hcont.tendsto w).comp hGu) ?_
    filter_upwards [hev, hGF hym] with z hz hzm
    have h1 := hdiff (a y) (a z) hy.1 hz.1
    rw [hzm, hy.2.1, hz.2.1, hgx] at h1
    simp only [sub_zero, add_zero, zero_sub, abs_neg] at h1
    have hn := norm_pos_iff.2 hy.2.2.1
    have hm := norm_pos_iff.2 hz.2.2.1
    simp only [Function.comp_apply, hu, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm,
      _root_.smul_apply]
    rw [inv_mul_le_iff₀ hn, inv_mul_le_iff₀ hm]
    linarith
  have hcont : Continuous fun t => |Q w t| := by fun_prop
  have := le_of_tendsto ((hcont.tendsto w).comp hGu) hle
  linarith [le_abs_self (Q w w)]

/-- The hypothesis of Proposition 2 holds in every real inner product space. -/
theorem hasPositivelyCurvedSphere_of_innerProductSpace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : HasPositivelyCurvedSphere V := by
  intro x hx
  have h1 : fderiv ℝ (fun y : V => ‖y‖ ^ 2 - 1) = fun y => (2 • innerSL ℝ) y := by
    funext y
    rw [fderiv_sub_const, fderiv_norm_sq_apply]
    rfl
  refine ⟨fun y => ‖y‖ ^ 2 - 1, ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun l : V →L[ℝ] ℝ => l x) h
    rw [h1] at this
    simp [hx] at this
  · refine Eventually.of_forall fun y => ?_
    exact ⟨fun h => by simp [h], fun h => by nlinarith [norm_nonneg y]⟩
  · intro v hv _
    rw [h1, ContinuousLinearMap.fderiv]
    have := norm_pos_iff.2 hv
    change 0 < 2 • ⟪v, v⟫
    rw [real_inner_self_eq_norm_sq]
    positivity

end InfiniteMidpointSets
