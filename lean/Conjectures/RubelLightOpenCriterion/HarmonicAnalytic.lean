import Conjectures.RubelLightOpenCriterion.Harmonic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.ContinuousMap.Units

/-!
# Harmonic functions are real analytic in dimension at least three

Close to a point outside a compact set `K`, the Newtonian potential of a continuous density on `K`
is real analytic, because the kernel is an analytic function with values in the Banach algebra of
continuous functions on `K`.
-/

open Filter Topology MeasureTheory InnerProductSpace Laplacian Module Set
open scoped ContDiff

namespace RubelLightOpenCriterion

/-- The square root is analytic at strictly positive elements of `C(A, ℝ)`. -/
lemma exists_analytic_sqrt {A : Type} [TopologicalSpace A] [CompactSpace A] (f₀ : C(A, ℝ))
    (hf₀ : ∀ y, 0 < f₀ y) : ∃ S : C(A, ℝ) → C(A, ℝ), AnalyticAt ℝ S f₀ ∧
      ∀ᶠ f in 𝓝 f₀, ∀ y, 0 < S f y ∧ S f y = √(f y) := by
  let g : C(A, ℝ) := ⟨fun y ↦ √(f₀ y), f₀.continuous.sqrt⟩
  have hg : ∀ y, 0 < g y := fun y ↦ Real.sqrt_pos.2 (hf₀ y)
  let g' : C(A, ℝ) := ⟨fun y ↦ (2 * g y)⁻¹,
    (continuous_const.mul g.continuous).inv₀ fun y ↦ (mul_pos two_pos (hg y)).ne'⟩
  let i : C(A, ℝ) ≃L[ℝ] C(A, ℝ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.mul ℝ C(A, ℝ) (g + g)) (ContinuousLinearMap.mul ℝ C(A, ℝ) g')
    (fun f ↦ by
      ext y
      have := (hg y).ne'
      change (2 * g y)⁻¹ * ((g y + g y) * f y) = f y
      field_simp
      ring)
    (fun f ↦ by
      ext y
      have := (hg y).ne'
      change (g y + g y) * ((2 * g y)⁻¹ * f y) = f y
      field_simp
      ring)
  have ha : AnalyticAt ℝ (fun f : C(A, ℝ) ↦ f * f) g := analyticAt_id.mul analyticAt_id
  have hd : fderiv ℝ (fun f : C(A, ℝ) ↦ f * f) g = (i : C(A, ℝ) →L[ℝ] C(A, ℝ)) := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) g).mul (hasFDerivAt_id (𝕜 := ℝ) g)).fderiv
    refine h1.trans ?_
    ext f y
    change g y * f y + g y * f y = (g y + g y) * f y
    ring
  have hs : HasStrictFDerivAt (fun f : C(A, ℝ) ↦ f * f) (i : C(A, ℝ) →L[ℝ] C(A, ℝ)) g :=
    hd ▸ ha.hasStrictFDerivAt
  let Φ := hs.toOpenPartialHomeomorph (fun f : C(A, ℝ) ↦ f * f)
  have hsrc : g ∈ Φ.source := hs.mem_toOpenPartialHomeomorph_source
  have hΦg : Φ g = f₀ := by
    ext y
    change √(f₀ y) * √(f₀ y) = f₀ y
    exact Real.mul_self_sqrt (hf₀ y).le
  have hΦ : ∀ f, Φ f = f * f := fun f ↦ rfl
  refine ⟨Φ.symm, ?_, ?_⟩
  · have := Φ.analyticAt_symm' (i := i) hsrc ha hd
    rwa [hΦg] at this
  · have htgt : f₀ ∈ Φ.target := hΦg ▸ Φ.map_source hsrc
    have h0 : Φ.symm f₀ = g := by rw [← hΦg, Φ.left_inv hsrc]
    have hopen : IsOpen {f : C(A, ℝ) | MapsTo f univ (Ioi 0)} :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi
    have h1 : ∀ᶠ f in 𝓝 f₀, Φ.symm f ∈ {f : C(A, ℝ) | MapsTo f univ (Ioi 0)} :=
      (Φ.continuousAt_symm htgt).eventually (hopen.mem_nhds (by
        rw [h0]; exact fun y _ ↦ hg y))
    filter_upwards [h1, Φ.open_target.mem_nhds htgt] with f hf hft y
    have h2 : 0 < Φ.symm f y := hf (mem_univ y)
    refine ⟨h2, ?_⟩
    have h3 : Φ.symm f * Φ.symm f = f := by rw [← hΦ, Φ.right_inv hft]
    have h4 : Φ.symm f y * Φ.symm f y = f y := congrArg (fun q : C(A, ℝ) ↦ q y) h3
    rw [← h4, Real.sqrt_mul_self h2.le]

section Potential

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integration against a continuous density on a compact set, as a continuous functional. -/
lemma exists_integral_functional {K : Set E} (hK : IsCompact K) {ψ : E → ℝ} (hψ : Continuous ψ) :
    ∃ Λ : C(K, ℝ) →L[ℝ] ℝ, ∀ (f : C(K, ℝ)) (F : E → ℝ), (∀ y : K, f y = F y) →
      Λ f = ∫ y in K, F y * ψ y := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let μ : Measure K := (volume : Measure E).comap Subtype.val
  have hμ : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [comap_subtype_coe_apply hK.measurableSet, image_univ, Subtype.range_coe]
    exact hK.measure_lt_top
  have hint : ∀ f : C(K, ℝ), Integrable (fun y : K ↦ f y * ψ y) μ := fun f ↦
    (f.continuous.mul (hψ.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let Λ : C(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ y : K, f y * ψ y ∂μ
      map_add' := fun f g ↦ by
        rw [← integral_add (hint f) (hint g)]
        simp only [ContinuousMap.add_apply, add_mul]
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
          RingHom.id_apply] }
  refine ⟨Λ.mkContinuous (∫ y : K, |ψ y| ∂μ) fun f ↦ ?_, fun f F hF ↦ ?_⟩
  · change ‖∫ y : K, f y * ψ y ∂μ‖ ≤ _
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((hψ.comp continuous_subtype_val).abs.mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (norm_nonneg _)
  · change ∫ y : K, f y * ψ y ∂μ = _
    simp only [hF]
    exact integral_subtype_comap hK.measurableSet fun y ↦ F y * ψ y

omit [MeasurableSpace E] [BorelSpace E] in
/-- The square of the distance to a variable point is an analytic function of this point with values
in `C(K, ℝ)`. -/
lemma exists_sqDist {K : Set E} [CompactSpace K] :
    ∃ F : E → C(K, ℝ), (∀ x₀, AnalyticAt ℝ F x₀) ∧ ∀ x (y : K), F x y = ‖(y : E) - x‖ ^ 2 := by
  let L : E →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun x ↦ ⟨fun y ↦ inner ℝ x (y : E), continuous_const.inner continuous_subtype_val⟩
      map_add' := fun x x' ↦ by ext y; simp [inner_add_left]
      map_smul' := fun c x ↦ by ext y; simp [inner_smul_left] }
  let N : C(K, ℝ) := ⟨fun y ↦ ‖(y : E)‖ ^ 2, continuous_subtype_val.norm.pow 2⟩
  let F : E → C(K, ℝ) := fun x ↦
    (inner ℝ x x : ℝ) • 1 - (2 : ℝ) • LinearMap.toContinuousLinearMap L x + N
  have hF : ∀ x (y : K), F x y = ‖(y : E) - x‖ ^ 2 := by
    intro x y
    have h1 : ‖(y : E) - x‖ ^ 2 = ‖(y : E)‖ ^ 2 - 2 * inner ℝ (y : E) x + ‖x‖ ^ 2 :=
      norm_sub_sq_real _ _
    change inner ℝ x x * 1 - 2 * inner ℝ x (y : E) + ‖(y : E)‖ ^ 2 = _
    rw [h1, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  refine ⟨F, fun x₀ ↦ ?_, hF⟩
  have hinner : AnalyticAt ℝ (fun x : E ↦ (inner ℝ x x : ℝ)) x₀ :=
    ((innerSL ℝ (E := E)).analyticAt_bilinear (x₀, x₀)).comp₂ analyticAt_id analyticAt_id
  exact ((hinner.smul analyticAt_const).sub
      ((analyticAt_const (v := (2 : ℝ))).smul ((LinearMap.toContinuousLinearMap L).analyticAt x₀))).add
        analyticAt_const

/-- The Newtonian potential of a density on a compact set is analytic outside the set. -/
lemma analyticAt_potential {K : Set E} (hK : IsCompact K) {ψ : E → ℝ} (hψ : Continuous ψ) {x₀ : E}
    (hx₀ : x₀ ∉ K) (d : ℕ) (hd : 2 ≤ d) :
    AnalyticAt ℝ (fun x ↦ ∫ y in K, (‖y - x‖ ^ 2) ^ (-((d : ℝ) - 2) / 2) * ψ y) x₀ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨Λ, hΛ⟩ := exists_integral_functional hK hψ
  obtain ⟨F, hFa', hF⟩ := exists_sqDist (K := K)
  have hFa := hFa' x₀
  have hpos : ∀ x ∉ K, ∀ y : K, 0 < ‖(y : E) - x‖ := fun x hx y ↦
    norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hx (h ▸ y.2))
  obtain ⟨S, hS, hS'⟩ := exists_analytic_sqrt (F x₀) (fun y ↦ by
    rw [hF]; exact pow_pos (hpos x₀ hx₀ y) 2)
  have hSF : AnalyticAt ℝ (fun x ↦ S (F x)) x₀ := AnalyticAt.fun_comp (g := S) (f := F) hS hFa
  have hunit : ∀ g : C(K, ℝ), (∀ y, 0 < g y) → IsUnit g := fun g hg ↦
    (ContinuousMap.isUnit_iff_forall_ne_zero g).2 fun y ↦ (hg y).ne'
  have hI : AnalyticAt ℝ (fun x ↦ Ring.inverse (S (F x))) x₀ := by
    obtain ⟨u, hu⟩ := hunit _ fun y ↦ (hS'.self_of_nhds y).1
    have h1 : AnalyticAt ℝ Ring.inverse (S (F x₀)) := by rw [← hu]; exact analyticAt_inverse u
    exact AnalyticAt.fun_comp (g := Ring.inverse) (f := fun x ↦ S (F x)) h1 hSF
  have hfin : AnalyticAt ℝ (fun x ↦ Λ (Ring.inverse (S (F x)) ^ (d - 2))) x₀ :=
    AnalyticAt.fun_comp (g := Λ) (f := fun x ↦ Ring.inverse (S (F x)) ^ (d - 2)) (Λ.analyticAt _)
      (hI.pow (d - 2))
  refine hfin.congr ?_
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ y, 0 < S (F x) y ∧ S (F x) y = √(F x y) :=
    hFa.continuousAt.eventually hS'
  filter_upwards [hev] with x hx
  refine hΛ _ _ fun y ↦ ?_
  have h1 : S (F x) y = ‖(y : E) - x‖ := by rw [(hx y).2, hF, Real.sqrt_sq (norm_nonneg _)]
  have h0 : 0 < ‖(y : E) - x‖ := h1 ▸ (hx y).1
  have h2 : Ring.inverse (S (F x)) y = ‖(y : E) - x‖⁻¹ := by
    have h3 := congrArg (fun q : C(K, ℝ) ↦ q y)
      (Ring.mul_inverse_cancel _ (hunit _ fun y ↦ (hx y).1))
    have h4 : S (F x) y * Ring.inverse (S (F x)) y = 1 := h3
    rw [h1] at h4
    exact eq_inv_of_mul_eq_one_right h4
  rw [ContinuousMap.pow_apply, h2, ← Real.rpow_natCast ‖(y : E) - x‖ 2,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast _ (d - 2), Real.inv_rpow (norm_nonneg _),
    ← Real.rpow_neg (norm_nonneg _), Nat.cast_sub hd]
  congr 1
  push_cast
  ring

end Potential

/-- **Harmonic functions are real analytic** on a Euclidean space of dimension at least three. -/
theorem analyticAt_of_harmonicAt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 3 ≤ finrank ℝ E) {v : E → ℝ} {x₀ : E} (hv : HarmonicAt v x₀) :
    AnalyticAt ℝ v x₀ := by
  borelize E
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hv.eventually
  let r := R / 3
  have hr : 0 < r := by positivity
  have hrR : 3 * r = R := by simp only [r]; ring
  let χ : ContDiffBump x₀ := ⟨r, 2 * r, hr, by linarith⟩
  let w : E → ℝ := fun y ↦ χ y * v y
  have hts : tsupport χ = Metric.closedBall x₀ (2 * r) := χ.tsupport_eq
  have hw : ContDiff ℝ 2 w := by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ Metric.ball x₀ R
    · exact χ.contDiffAt.mul (hball y hy).1
    · have h1 : y ∉ tsupport χ := by
        rw [hts, Metric.mem_closedBall]
        rw [Metric.mem_ball] at hy
        linarith
      have h2 : w =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with z hz
        simp [w, hz]
      exact contDiffAt_const.congr_of_eventuallyEq h2
  have hwc : HasCompactSupport w := χ.hasCompactSupport.mul_right
  have hwv : ∀ y ∈ Metric.ball x₀ r, w =ᶠ[𝓝 y] v := by
    intro y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    simp [w, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  have hΔ : ∀ y ∈ Metric.ball x₀ r, (Δ w) y = 0 := by
    intro y hy
    rw [(laplacian_congr_nhds (hwv y hy)).self_of_nhds]
    exact (hball y (Metric.ball_subset_ball (by linarith) hy)).2.self_of_nhds
  let K : Set E := Metric.closedBall x₀ (2 * r) \ Metric.ball x₀ r
  have hK : IsCompact K := (isCompact_closedBall x₀ (2 * r)).diff Metric.isOpen_ball
  have hKΔ : ∀ y ∉ K, (Δ w) y = 0 := by
    intro y hy
    by_cases h1 : y ∈ Metric.ball x₀ r
    · exact hΔ y h1
    · have h2 : y ∉ tsupport χ := fun h ↦ hy ⟨hts ▸ h, h1⟩
      have h3 : w =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h2] with z hz
        simp [w, hz]
      rw [(laplacian_congr_nhds h3).self_of_nhds]
      simp
  have hpot := analyticAt_potential hK (continuous_laplacian hw) (x₀ := x₀)
    (fun h ↦ h.2 (Metric.mem_ball_self hr)) (finrank ℝ E) (by omega)
  refine (analyticAt_const (v := (newtonConst E)⁻¹) |>.mul hpot).congr ?_
  filter_upwards [Metric.ball_mem_nhds x₀ (half_pos hr)] with x hx
  have hxr : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (by linarith) hx
  have h1 := newton_representation hd hw hwc (x := x) (half_pos hr) (fun y hy ↦ hΔ y (by
    rw [Metric.mem_ball] at hx ⊢
    rw [← dist_eq_norm] at hy
    linarith [dist_triangle y x x₀]))
  have h2 : ∫ y in K, (‖y - x‖ ^ 2) ^ (-((finrank ℝ E : ℝ) - 2) / 2) * (Δ w) y =
      ∫ y, (‖y - x‖ ^ 2) ^ (-((finrank ℝ E : ℝ) - 2) / 2) * (Δ w) y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by rw [hKΔ y hy, mul_zero]
  simp only [Pi.mul_apply]
  rw [h2, ← h1, inv_mul_cancel_left₀ (newtonConst_ne_zero hd), (hwv x hxr).self_of_nhds]

end RubelLightOpenCriterion
