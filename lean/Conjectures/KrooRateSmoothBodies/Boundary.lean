import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bodies with a boundary of class `C^{1,1}` and their normal functionals

`HasC11Boundary K` says that near each boundary point the set `K` is a sublevel set of a
differentiable function whose derivative is Lipschitz and does not vanish at the point. For a
compact convex set `K` with `0` in its interior the normal functional `ν y` at a boundary point `y`
is normalised by `ν y y = 1` and satisfies `ν y ≤ 1` on `K`. The smoothness of the boundary enters
the proof of the theorem only through two facts: `ν` is continuous, and
`1 - ν y x ≤ L ‖x - y‖ ^ 2` for boundary points `x, y`.
-/

open Set Filter Topology Metric
open scoped NNReal

namespace KrooRateSmoothBodies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The boundary of `K` is of class `C^{1,1}`: each boundary point `y` has a neighbourhood `U` with
a differentiable function `g` on `U` whose derivative is Lipschitz on `U` and not zero at `y`, such
that `K` and `{x | g x ≤ 0}` agree on `U`. -/
def HasC11Boundary (K : Set E) : Prop :=
  ∀ y ∈ frontier K, ∃ U ∈ 𝓝 y, ∃ g : E → ℝ, (∀ x ∈ U, DifferentiableAt ℝ g x) ∧
    (∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ g) U) ∧ fderiv ℝ g y ≠ 0 ∧ ∀ x ∈ U, (x ∈ K ↔ g x ≤ 0)

/-- The boundary of `K` is of class `C^2`: near each boundary point `y` the set `K` agrees with
`{x | g x ≤ 0}` for a function `g` that is `C^2` near `y` and whose derivative at `y` is not
zero. -/
def HasC2Boundary (K : Set E) : Prop :=
  ∀ y ∈ frontier K, ∃ g : E → ℝ, ContDiffAt ℝ 2 g y ∧ fderiv ℝ g y ≠ 0 ∧
    ∀ᶠ x in 𝓝 y, (x ∈ K ↔ g x ≤ 0)

theorem HasC2Boundary.hasC11Boundary {K : Set E} (h : HasC2Boundary K) : HasC11Boundary K := by
  intro y hy
  obtain ⟨g, hg, hg0, hK⟩ := h y hy
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) y := hg.fderiv_right (by norm_num)
  obtain ⟨C, t, ht, hC⟩ := h1.exists_lipschitzOnWith
  have h2 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ g x :=
    (hg.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp)
  obtain ⟨U, hU, hU'⟩ := (h2.and (hK.and ht)).exists_mem
  exact ⟨U, hU, g, fun x hx ↦ (hU' x hx).1, ⟨C, hC.mono fun x hx ↦ (hU' x hx).2.2⟩, hg0,
    fun x hx ↦ (hU' x hx).2.1⟩

/-- The properties of the normal functionals that the proof uses. -/
structure IsNormal (K : Set E) (ν : E → E →L[ℝ] ℝ) (L : ℝ) : Prop where
  one : ∀ y ∈ frontier K, ν y y = 1
  le : ∀ y ∈ frontier K, ∀ x ∈ K, ν y x ≤ 1
  cont : ContinuousOn ν (frontier K)
  quad : ∀ y ∈ frontier K, ∀ x ∈ frontier K, 1 - ν y x ≤ L * ‖x - y‖ ^ 2

/-- A nonzero functional whose maximum on `K` is attained at `y` is positive at `y`. -/
lemma pos_of_support {K : Set E} (h0 : (0 : E) ∈ interior K) {l : E →L[ℝ] ℝ} (hl : l ≠ 0) {y : E}
    (h : ∀ x ∈ K, l x ≤ l y) : 0 < l y := by
  by_contra hy
  obtain ⟨v, hv⟩ : ∃ v, 0 < l v := by
    by_contra hv
    push Not at hv
    refine hl (ContinuousLinearMap.ext fun v ↦ le_antisymm (hv v) ?_)
    have := hv (-v)
    simpa using this
  have ht : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htK, ht0⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.1 h0)).and
    self_mem_nhdsWithin).exists
  have h1 := h _ htK
  rw [map_smul, smul_eq_mul] at h1
  have : 0 < t * l v := mul_pos ht0 hv
  linarith

/-- The local information near one boundary point. -/
lemma exists_local {K : Set E} (hc : Convex ℝ K) (hcl : IsClosed K) (h0 : (0 : E) ∈ interior K)
    (hK : HasC11Boundary K) {y₀ : E} (hy₀ : y₀ ∈ frontier K) :
    ∃ η > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : E → E →L[ℝ] ℝ, ContinuousOn m (ball y₀ η) ∧
      ∀ y ∈ frontier K ∩ ball y₀ η, 0 < m y y ∧ (∀ x ∈ K, m y x ≤ m y y) ∧
        (∀ v, m y v < 0 → ∃ t : ℝ, 0 < t ∧ y + t • v ∈ K) ∧
        ∀ x ∈ frontier K ∩ ball y₀ η, m y y - m y x ≤ C * m y y * ‖x - y‖ ^ 2 := by
  obtain ⟨U, hU, g, hg, ⟨C, hC⟩, hg0, hUK⟩ := hK y₀ hy₀
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  have hnhds : ∀ y ∈ ball y₀ ε, U ∈ 𝓝 y := fun y hy ↦ mem_of_superset (isOpen_ball.mem_nhds hy) hεU
  have hgy : ∀ y ∈ frontier K ∩ ball y₀ ε, g y = 0 := by
    rintro y ⟨hy, hyb⟩
    have h1 : g y ≤ 0 := (hUK y (hεU hyb)).1 (hcl.frontier_subset hy)
    by_contra hne
    have h2 : g y < 0 := lt_of_le_of_ne h1 hne
    refine hy.2 (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [hnhds y hyb, (hg y (hεU hyb)).continuousAt.eventually (gt_mem_nhds h2)]
      with x hx hx'
    exact (hUK x hx).2 (le_of_lt hx')
  -- one-sided derivative along a line
  have hline : ∀ y ∈ frontier K ∩ ball y₀ ε, ∀ v,
      Tendsto (fun t : ℝ ↦ t⁻¹ * g (y + t • v)) (𝓝[>] 0) (𝓝 (fderiv ℝ g y v)) := by
    intro y hy v
    have h1 := ((hg y (hεU hy.2)).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
    simpa [hgy y hy] using h1
  have hmem : ∀ y ∈ frontier K ∩ ball y₀ ε, ∀ v : E, ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • v ∈ U := by
    intro y hy v
    have : Tendsto (fun t : ℝ ↦ y + t • v) (𝓝 0) (𝓝 (y + (0 : ℝ) • v)) :=
      (by fun_prop : Continuous fun t : ℝ ↦ y + t • v).tendsto 0
    rw [zero_smul, add_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (hnhds y hy.2)
  have hsupp : ∀ y ∈ frontier K ∩ ball y₀ ε, ∀ x ∈ K, fderiv ℝ g y x ≤ fderiv ℝ g y y := by
    intro y hy x hx
    rw [← sub_nonpos, ← map_sub]
    refine le_of_tendsto (hline y hy (x - y)) ?_
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    filter_upwards [hmem y hy (x - y), h1, self_mem_nhdsWithin] with t ht ht1 ht0
    have h2 : y + t • (x - y) ∈ K :=
      hc.add_smul_sub_mem (hcl.frontier_subset hy.1) hx ⟨(show (0 : ℝ) < t from ht0).le, ht1.le⟩
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (show (0 : ℝ) < t from ht0).le)
      ((hUK _ ht).1 h2)
  have hcone : ∀ y ∈ frontier K ∩ ball y₀ ε, ∀ v, fderiv ℝ g y v < 0 →
      ∃ t : ℝ, 0 < t ∧ y + t • v ∈ K := by
    intro y hy v hv
    obtain ⟨t, ht, ht1, ht0⟩ := (((hline y hy v).eventually (gt_mem_nhds hv)).and
      ((hmem y hy v).and self_mem_nhdsWithin)).exists
    refine ⟨t, ht0, (hUK _ ht1).2 ?_⟩
    by_contra hcon
    exact absurd ht (not_lt.2 (mul_nonneg (inv_nonneg.2 (show (0 : ℝ) < t from ht0).le)
      (not_le.1 hcon).le))
  have hpos : 0 < fderiv ℝ g y₀ y₀ :=
    pos_of_support h0 hg0 (hsupp y₀ ⟨hy₀, mem_ball_self hε⟩)
  have hcont : ContinuousOn (fderiv ℝ g) (ball y₀ ε) := hC.continuousOn.mono hεU
  have h1 : ContinuousAt (fun y ↦ fderiv ℝ g y y) y₀ :=
    (hcont.continuousAt (ball_mem_nhds _ hε)).clm_apply continuousAt_id
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.eventually (lt_mem_nhds (half_lt_self hpos)))
  set κ := fderiv ℝ g y₀ y₀ / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hsub : ball y₀ (min ε η) ⊆ ball y₀ ε := ball_subset_ball (min_le_left _ _)
  have hsub' : ball y₀ (min ε η) ⊆ ball y₀ η := ball_subset_ball (min_le_right _ _)
  refine ⟨min ε η, lt_min hε hη, C / κ, by positivity, fderiv ℝ g, hcont.mono hsub, ?_⟩
  rintro y ⟨hy, hyb⟩
  have hyκ := hη' y (hsub' hyb)
  refine ⟨hκ0.trans hyκ, hsupp y ⟨hy, hsub hyb⟩, hcone y ⟨hy, hsub hyb⟩, ?_⟩
  rintro x ⟨hx, hxb⟩
  have h2 := hsupp x ⟨hx, hsub hxb⟩ y (hcl.frontier_subset hy)
  have h3 : fderiv ℝ g y y - fderiv ℝ g y x ≤ (fderiv ℝ g x - fderiv ℝ g y) (x - y) := by
    simp only [sub_apply, map_sub]; linarith
  have h4 : ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ C * ‖x - y‖ :=
    hC.norm_sub_le (hεU (hsub hxb)) (hεU (hsub hyb))
  calc _ ≤ (fderiv ℝ g x - fderiv ℝ g y) (x - y) := h3
    _ ≤ ‖fderiv ℝ g x - fderiv ℝ g y‖ * ‖x - y‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _))
    _ ≤ C * ‖x - y‖ * ‖x - y‖ := by gcongr
    _ = C / κ * κ * ‖x - y‖ ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-- A compact convex set with `0` in its interior and a boundary of class `C^{1,1}` has normal
functionals with the required properties. -/
theorem exists_isNormal {K : Set E} (hc : Convex ℝ K) (hcomp : IsCompact K)
    (hsymm : -K = K) (h0 : (0 : E) ∈ interior K) (hK : HasC11Boundary K) :
    ∃ (ν : E → E →L[ℝ] ℝ) (L : ℝ), 0 ≤ L ∧ IsNormal K ν L := by
  classical
  have hloc := fun y₀ (hy₀ : y₀ ∈ frontier K) ↦ exists_local hc hcomp.isClosed h0 hK hy₀
  have hex : ∀ y, ∃ l : E →L[ℝ] ℝ, y ∈ frontier K → l y = 1 ∧ ∀ x ∈ K, l x ≤ 1 := by
    intro y
    by_cases hy : y ∈ frontier K
    · obtain ⟨η, hη, C, -, m, -, hm⟩ := hloc y hy
      obtain ⟨h1, h2, -, -⟩ := hm y ⟨hy, mem_ball_self hη⟩
      refine ⟨(m y y)⁻¹ • m y, fun _ ↦ ⟨by simp [h1.ne'], fun x hx ↦ ?_⟩⟩
      rw [smul_apply, smul_eq_mul, inv_mul_le_iff₀ h1, mul_one]
      exact h2 x hx
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose ν hν using hex
  -- the normal is unique
  have huniq : ∀ y ∈ frontier K, ∀ m : E →L[ℝ] ℝ, 0 < m y →
      (∀ v, m v < 0 → ∃ t : ℝ, 0 < t ∧ y + t • v ∈ K) → ν y = (m y)⁻¹ • m := by
    intro y hy m hm hv
    obtain ⟨h1, h2⟩ := hν y hy
    have key : ∀ v, ν y v ≤ (m y)⁻¹ * m v := by
      intro v
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨t, ht, htK⟩ := hv (v - ((m y)⁻¹ * m v + ε) • y) (by
        simp only [map_sub, map_smul, smul_eq_mul]
        have : ((m y)⁻¹ * m v + ε) * m y = m v + ε * m y := by field_simp
        rw [this]; nlinarith [mul_pos hε hm])
      have h3 := h2 _ htK
      simp only [map_add, map_sub, map_smul, smul_eq_mul, h1, mul_one] at h3
      have h4 : t * (ν y v - ((m y)⁻¹ * m v + ε)) ≤ 0 := by linarith
      have := nonpos_of_mul_nonpos_right h4 ht
      linarith
    refine ContinuousLinearMap.ext fun v ↦ le_antisymm (key v) ?_
    have := key (-v)
    simp only [map_neg, mul_neg] at this
    simpa using this
  have hfr : IsCompact (frontier K) := hcomp.of_isClosed_subset isClosed_frontier
    hcomp.isClosed.frontier_subset
  have hcont : ContinuousOn ν (frontier K) := by
    intro y₀ hy₀
    obtain ⟨η, hη, C, -, m, hmc, hm⟩ := hloc y₀ hy₀
    have h1 : ContinuousAt m y₀ := hmc.continuousAt (ball_mem_nhds _ hη)
    have h2 : ContinuousAt (fun y ↦ (m y y)⁻¹ • m y) y₀ :=
      ((h1.clm_apply continuousAt_id).inv₀ (hm y₀ ⟨hy₀, mem_ball_self hη⟩).1.ne').smul h1
    have h3 : (fun y ↦ (m y y)⁻¹ • m y) =ᶠ[𝓝[frontier K] y₀] ν := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds y₀ hη)] with y hy hyb
      obtain ⟨a, -, b, -⟩ := hm y ⟨hy, hyb⟩
      exact (huniq y hy (m y) a b).symm
    exact h2.continuousWithinAt.congr_of_eventuallyEq h3.symm
      (h3.symm.eq_of_nhdsWithin hy₀)
  -- the quadratic bound, first locally
  have hquad : ∃ η > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ frontier K, ∀ x ∈ frontier K, ‖x - y‖ < η →
      1 - ν y x ≤ C * ‖x - y‖ ^ 2 := by
    refine hfr.induction_on (p := fun s ↦ ∃ η > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ s, y ∈ frontier K →
      ∀ x ∈ frontier K, ‖x - y‖ < η → 1 - ν y x ≤ C * ‖x - y‖ ^ 2) ?_ ?_ ?_ ?_ |>.imp ?_
    · exact ⟨1, one_pos, 0, le_rfl, fun y hy ↦ absurd hy (notMem_empty y)⟩
    · rintro s t hst ⟨η, hη, C, hC, h⟩
      exact ⟨η, hη, C, hC, fun y hy ↦ h y (hst hy)⟩
    · rintro s t ⟨η, hη, C, hC, h⟩ ⟨η', hη', C', hC', h'⟩
      refine ⟨min η η', lt_min hη hη', max C C', le_max_of_le_left hC, ?_⟩
      rintro y (hy | hy) hyK x hx hxy
      · exact (h y hy hyK x hx (hxy.trans_le (min_le_left _ _))).trans
          (by gcongr; exact le_max_left _ _)
      · exact (h' y hy hyK x hx (hxy.trans_le (min_le_right _ _))).trans
          (by gcongr; exact le_max_right _ _)
    · intro y₀ hy₀
      obtain ⟨η, hη, C, hC, m, -, hm⟩ := hloc y₀ hy₀
      refine ⟨ball y₀ (η / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),
        η / 2, by positivity, C, hC, fun y hy hyK x hx hxy ↦ ?_⟩
      have hyb : y ∈ ball y₀ η := ball_subset_ball (by linarith) hy
      have hxb : x ∈ ball y₀ η := by
        rw [mem_ball] at hy ⊢
        rw [← dist_eq_norm] at hxy
        linarith [dist_triangle x y y₀]
      obtain ⟨a, -, b, e⟩ := hm y ⟨hyK, hyb⟩
      rw [huniq y hyK (m y) a b]
      have h1 := e x ⟨hx, hxb⟩
      rw [smul_apply, smul_eq_mul]
      calc 1 - (m y y)⁻¹ * m y x = (m y y)⁻¹ * (m y y - m y x) := by field_simp
        _ ≤ (m y y)⁻¹ * (C * m y y * ‖x - y‖ ^ 2) := by gcongr
        _ = _ := by field_simp
    · rintro η ⟨hη, C, hC, h⟩
      exact ⟨hη, C, hC, fun y hy ↦ h y hy hy⟩
  obtain ⟨η, hη, C, hC, hq⟩ := hquad
  refine ⟨ν, C + 2 / η ^ 2, by positivity, fun y hy ↦ (hν y hy).1, fun y hy ↦ (hν y hy).2, hcont,
    fun y hy x hx ↦ ?_⟩
  by_cases hxy : ‖x - y‖ < η
  · refine (hq y hy x hx hxy).trans ?_
    gcongr
    linarith [show 0 ≤ 2 / η ^ 2 by positivity]
  · have hx' : -x ∈ K := by rw [← hsymm]; simpa using hcomp.isClosed.frontier_subset hx
    have h1 := (hν y hy).2 _ hx'
    rw [map_neg] at h1
    calc 1 - ν y x ≤ 2 := by linarith
      _ = 2 / η ^ 2 * η ^ 2 := by field_simp
      _ ≤ 2 / η ^ 2 * ‖x - y‖ ^ 2 := by gcongr; exact not_lt.1 hxy
      _ ≤ _ := by gcongr; linarith

end KrooRateSmoothBodies
