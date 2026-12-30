import Conjectures.AmenableNonElementaryGroup.Groups
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Finite-dimensional representations of compact groups

`exists_rep`: the finite-dimensional continuous representations of a compact Hausdorff group separate its
points.  This is the part of the Peter–Weyl theorem that the proof of Proposition 2 uses.

For a unitary representation `π` of a compact group on a Hilbert space and a vector `ξ ≠ 0`, the average
of the rank one operators `⟨π(g)ξ, ·⟩ π(g)ξ` is a nonzero compact self-adjoint operator that commutes with
`π`.  Its eigenspaces are finite-dimensional invariant subspaces.
-/

namespace AmenableNonElementaryGroup

open Topology Filter MeasureTheory InnerProductSpace
open scoped ComplexConjugate

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : G →* (H →L[ℂ] H))

/-- The average of the projections to the lines `ℂ π(g) ξ`, up to the factor `‖ξ‖²`. -/
noncomputable def avg (ξ : H) : H →L[ℂ] H := ∫ g, rankOne ℂ (π g ξ) (π g ξ) ∂μ

variable {π} {ξ : H} (hc : ∀ v, Continuous fun g => π g v)

include hc

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompleteSpace H] in
theorem continuous_rankOne : Continuous fun g => rankOne ℂ (π g ξ) (π g ξ) :=
  (ContinuousLinearMap.smulRightL ℂ H H).continuous₂.comp
    (((innerSL ℂ).continuous.comp (hc ξ)).prodMk (hc ξ))

omit [μ.IsMulLeftInvariant] [CompleteSpace H] [IsTopologicalGroup G] in
theorem integrable_rankOne : Integrable (fun g => rankOne ℂ (π g ξ) (π g ξ)) μ :=
  (continuous_rankOne hc).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [μ.IsMulLeftInvariant] [IsTopologicalGroup G] [CompleteSpace H] in
theorem avg_apply (y : H) : avg μ π ξ y = ∫ g, ⟪π g ξ, y⟫_ℂ • π g ξ ∂μ := by
  rw [avg, ContinuousLinearMap.integral_apply (integrable_rankOne μ hc)]
  simp

omit [μ.IsMulLeftInvariant] [IsTopologicalGroup G] in
theorem inner_avg (x y : H) : ⟪x, avg μ π ξ y⟫_ℂ = ∫ g, ⟪π g ξ, y⟫_ℂ * ⟪x, π g ξ⟫_ℂ ∂μ := by
  rw [avg_apply μ hc, ← integral_inner]
  · simp [inner_smul_right]
  · exact (((hc ξ).inner continuous_const).smul (hc ξ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

omit [μ.IsMulLeftInvariant] [IsTopologicalGroup G] in
theorem avg_isCompactOperator : IsCompactOperator (avg μ π ξ) := by
  have h : Convex ℝ {T : H →L[ℂ] H | IsCompactOperator T} :=
    fun S hS T hT a b _ _ _ => (hS.smul a).add (hT.smul b)
  refine h.integral_mem isClosed_setOfPred_isCompactOperator (.of_forall fun g => ?_)
    (integrable_rankOne μ hc)
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (π g ξ))).clm_comp
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (π g ξ))

omit [μ.IsMulLeftInvariant] [IsTopologicalGroup G] in
theorem avg_isSymmetric : (avg μ π ξ : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  change ⟪avg μ π ξ x, y⟫_ℂ = ⟪x, avg μ π ξ y⟫_ℂ
  rw [← inner_conj_symm, inner_avg μ hc, inner_avg μ hc, ← integral_conj]
  congr 1
  funext g
  rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm]

theorem avg_comm (hi : ∀ g v w, ⟪π g v, w⟫_ℂ = ⟪v, π g⁻¹ w⟫_ℂ) (h : G) (y : H) :
    avg μ π ξ (π h y) = π h (avg μ π ξ y) := by
  rw [avg_apply μ hc, avg_apply μ hc, ← ContinuousLinearMap.integral_comp_comm,
    ← integral_mul_left_eq_self _ h]
  · congr 1
    funext g
    rw [map_smul, map_mul, mul_apply_eq_comp, hi h, ← mul_apply_eq_comp,
      ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  · exact (((hc ξ).inner continuous_const).smul (hc ξ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

omit [μ.IsMulLeftInvariant] [IsTopologicalGroup G] in
theorem avg_ne_zero [μ.IsOpenPosMeasure] (hξ : ξ ≠ 0) : avg μ π ξ ≠ 0 := by
  intro h
  have h1 := inner_avg μ hc (ξ := ξ) ξ ξ
  rw [h, zero_apply, inner_zero_right] at h1
  have h2 : ∀ g, ⟪π g ξ, ξ⟫_ℂ * ⟪ξ, π g ξ⟫_ℂ = ((‖⟪π g ξ, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun g => by
    rw [← inner_conj_symm ξ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2] at h1
  rw [integral_complex_ofReal] at h1
  have h3 : Continuous fun g => ‖⟪π g ξ, ξ⟫_ℂ‖ ^ 2 := ((hc ξ).inner continuous_const).norm.pow 2
  have h4 := h3.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (.of_compactSpace _)
    (fun g => by positivity) (x := 1) (by simpa using hξ)
  exact h4.ne (by exact_mod_cast h1)

/-- An element that acts trivially on all finite-dimensional invariant subspaces acts trivially. -/
theorem exists_finite_invariant [μ.IsOpenPosMeasure]
    (hi : ∀ g v w, ⟪π g v, w⟫_ℂ = ⟪v, π g⁻¹ w⟫_ℂ) {a : G} (ha : π a ≠ 1) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ (∀ g, ∀ v ∈ V, π g v ∈ V) ∧ ∃ v ∈ V, π a v ≠ v := by
  by_contra! hV
  let W : Submodule ℂ H := ⨆ V : {V : Submodule ℂ H // FiniteDimensional ℂ V ∧
    ∀ g, ∀ v ∈ V, π g v ∈ V}, V.1
  have hWf : W ≤ LinearMap.ker ((π a - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) := iSup_le fun V v hv => by
    have := hV V.1 V.2.1 V.2.2 v hv
    simp [this]
  have hWi : ∀ g, W ≤ W.comap (π g : H →ₗ[ℂ] H) := fun g => iSup_le fun V v hv =>
    Submodule.mem_iSup_of_mem V (V.2.2 g v hv)
  have hW : Wᗮ ≠ ⊥ := by
    intro h
    rw [← Submodule.topologicalClosure_eq_top_iff] at h
    refine ha (ContinuousLinearMap.ext fun v => ?_)
    have h1 : W.topologicalClosure ≤ LinearMap.ker ((π a - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
      Submodule.topologicalClosure_minimal _ hWf (π a - 1).isClosed_ker
    have h2 := h1 (by rw [h]; trivial : v ∈ W.topologicalClosure)
    simpa [sub_eq_zero] using h2
  obtain ⟨ξ, hξW, hξ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hsym := avg_isSymmetric μ hc (ξ := ξ)
  have hcpt := avg_isCompactOperator μ hc (ξ := ξ)
  obtain ⟨c, hcE, hc0⟩ : ∃ c : ℂ, Module.End.HasEigenvalue (avg μ π ξ : H →ₗ[ℂ] H) c ∧ c ≠ 0 := by
    by_contra! h
    exact avg_ne_zero μ hc hξ
      (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hcpt hsym |>.1 h)
  obtain ⟨v, hv, hv0⟩ := hcE.exists_hasEigenvector
  have hv' : avg μ π ξ v = c • v := Module.End.mem_eigenspace_iff.1 hv
  have hvW : v ∈ W := Submodule.mem_iSup_of_mem
    ⟨Module.End.eigenspace (avg μ π ξ : H →ₗ[ℂ] H) c,
      ContinuousLinearMap.finite_dimensional_eigenspace hcpt c hc0, fun g w hw => by
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        change avg μ π ξ w = c • w at hw
        change avg μ π ξ (π g w) = c • π g w
        rw [avg_comm μ hc hi, hw, map_smul]⟩ hv
  have hvW' : ⟪v, avg μ π ξ v⟫_ℂ = 0 := by
    rw [inner_avg μ hc]
    refine integral_eq_zero_of_ae (.of_forall fun g => ?_)
    have h1 : ⟪v, π g ξ⟫_ℂ = 0 := by
      have h2 := hi g⁻¹ v ξ
      rw [inv_inv] at h2
      rw [← h2]
      exact hξW _ (hWi g⁻¹ hvW)
    simp [h1]
  rw [hv', inner_smul_right] at hvW'
  rcases mul_eq_zero.1 hvW' with h | h
  · exact hc0 h
  · exact hv0 (inner_self_eq_zero.1 h)

end

/-- The space `ℂ^(n+1)`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

/-- The finite-dimensional continuous representations of a compact Hausdorff group separate points. -/
theorem exists_rep {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] {a : G} (ha : a ≠ 1) :
    ∃ (n : ℕ) (ρ : G →* (Euc n →L[ℂ] Euc n)), Continuous ρ ∧ ρ a ≠ 1 := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by
    have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))
    simpa using this⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let H := Lp ℂ 2 μ
  let π : G →* (H →L[ℂ] H) :=
    { toFun := fun g => LinearMap.mkContinuous
        { toFun := fun f => DomMulAct.mk g⁻¹ • f
          map_add' := fun f f' => smul_add _ _ _
          map_smul' := fun c f => smul_comm _ _ _ } 1 fun f => by
            change ‖DomMulAct.mk g⁻¹ • f‖ ≤ _
            rw [DomMulAct.norm_smul_Lp, one_mul]
      map_one' := by
        ext1 f
        change DomMulAct.mk (1 : G)⁻¹ • f = f
        rw [inv_one, DomMulAct.mk_one, one_smul]
      map_mul' := fun g h => by
        ext1 f
        change DomMulAct.mk (g * h)⁻¹ • f = DomMulAct.mk g⁻¹ • DomMulAct.mk h⁻¹ • f
        rw [smul_smul, mul_inv_rev, DomMulAct.mk_mul] }
  have hπ : ∀ g f, π g f = DomMulAct.mk g⁻¹ • f := fun _ _ => rfl
  have hc : ∀ f, Continuous fun g => π g f := fun f => by
    have h1 : Continuous fun g : G => DomMulAct.mk g⁻¹ :=
      DomMulAct.mkHomeomorph.continuous.comp continuous_inv
    exact h1.smul continuous_const
  have hin : ∀ g v w, ⟪π g v, π g w⟫_ℂ = ⟪v, w⟫_ℂ := fun g v w => by
    let U : H →ₗᵢ[ℂ] H := ⟨(π g : H →ₗ[ℂ] H), fun f => DomMulAct.norm_smul_Lp _ _⟩
    exact U.inner_map_map v w
  have hi : ∀ g v w, ⟪π g v, w⟫_ℂ = ⟪v, π g⁻¹ w⟫_ℂ := fun g v w => by
    rw [← hin g v, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  have hπa : π a ≠ 1 := by
    intro h
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := a⁻¹)) (isClosed_singleton (x := (1 : G)))
      (by simpa using fun h : a⁻¹ = 1 => ha (inv_eq_one.1 h))
    let F : C(G, ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩
    let F' : C(G, ℂ) := ⟨fun x => (f (a⁻¹ * x) : ℂ), by fun_prop⟩
    have h1 : π a (ContinuousMap.toLp (E := ℂ) 2 μ ℂ F) = ContinuousMap.toLp (E := ℂ) 2 μ ℂ F' := rfl
    rw [h, one_apply_eq_self, ContinuousMap.toLp_inj] at h1
    have h2 : (f 1 : ℂ) = f (a⁻¹ * 1) := DFunLike.congr_fun h1 1
    rw [mul_one, hf0 rfl, hf1 rfl] at h2
    simp at h2
  obtain ⟨V, hV, hVi, v, hv, hva⟩ := exists_finite_invariant μ hc hi hπa
  have : Nontrivial V := ⟨⟨⟨v, hv⟩, 0, fun h => hva (by
    have h1 : v = 0 := congrArg Subtype.val h
    rw [h1, map_zero])⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℂ) (M := V)).ne'
  let e : V ≃ₗᵢ[ℂ] Euc n := (stdOrthonormalBasis ℂ V).reindex (finCongr hn) |>.repr
  let r : G → V →L[ℂ] V := fun g => ((π g).comp V.subtypeL).codRestrict V fun w => hVi g w w.2
  let ρ : G →* (Euc n →L[ℂ] Euc n) :=
    { toFun := fun g => (e.toContinuousLinearEquiv : V →L[ℂ] Euc n).comp
        ((r g).comp (e.symm.toContinuousLinearEquiv : Euc n →L[ℂ] V))
      map_one' := by
        ext1 x
        change e (r 1 (e.symm x)) = x
        have : r 1 (e.symm x) = e.symm x := Subtype.ext (by
          change π 1 (e.symm x) = _
          rw [map_one]; rfl)
        rw [this, e.apply_symm_apply]
      map_mul' := fun g h => by
        ext1 x
        change e (r (g * h) (e.symm x)) = e (r g (e.symm (e (r h (e.symm x)))))
        rw [e.symm_apply_apply]
        congr 1
        refine Subtype.ext ?_
        change π (g * h) (e.symm x) = π g (π h (e.symm x))
        rw [map_mul]; rfl }
  refine ⟨n, ρ, continuous_clm_apply.2 fun x => ?_, fun h => hva ?_⟩
  · exact e.continuous.comp ((hc (e.symm x)).subtype_mk _)
  · have h1 : e (r a (e.symm (e ⟨v, hv⟩))) = e ⟨v, hv⟩ := DFunLike.congr_fun h (e ⟨v, hv⟩)
    rw [e.symm_apply_apply] at h1
    exact congrArg Subtype.val (e.injective h1)

end AmenableNonElementaryGroup
