/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Bridge/Law.lean. Changed here: the module keywords and import
  paths. Declarations not used here are removed.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.AhlbergHoffman.Bridge.Basic
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Inputs.MeasureExistsIsPathWalkCostLtLe
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.Edge
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.LatticeGraph
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.Vertex
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Conjectures.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Companions.BondCriticalProbPos

/-!
# Transport of laws and of the FPP-variance estimates

* `AhlbergHoffman.Bridge.isIIDWeights_map_iff`: i.i.d. weights are preserved by `configEquiv`.
* `AhlbergHoffman.Bridge.measure_exists_isPath_walkCost_lt_le`: Kesten's estimate on the grid.
* `AhlbergHoffman.Bridge.ae_exists_isPath_isGeodesic`: almost-sure existence of geodesics.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Bridge

theorem toVertex_zero : toVertex 0 = 0 := rfl

theorem walkCost_copy {V : Type*} {G : SimpleGraph V} (ω : G.edgeSet → ℝ≥0) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    dartWeightSum ω (p.copy hu hv) = dartWeightSum ω p := by
  subst hu hv
  rfl

theorem iIndepFun_map_equiv_iff {ι Ω Ω' β : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} [MeasurableSpace β] (T : Ω ≃ᵐ Ω') (f : ι → Ω' → β)
    (μ : Measure Ω) :
    iIndepFun f (μ.map T) ↔ iIndepFun (fun i ω ↦ f i (T ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul, iIndepFun_iff_measure_inter_preimage_eq_mul]
  refine forall_congr' fun S => forall_congr' fun sets => ?_
  simp only [MeasurableEquiv.map_apply, Set.preimage_iInter]
  rfl

theorem hasLaw_map_equiv_iff {Ω Ω' β : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} [MeasurableSpace β] (T : Ω ≃ᵐ Ω') {X : Ω' → β}
    (hX : Measurable X) (ν : Measure β) (μ : Measure Ω) :
    HasLaw X ν (μ.map T) ↔ HasLaw (fun ω ↦ X (T ω)) ν μ := by
  refine ⟨fun h => ⟨(hX.comp T.measurable).aemeasurable, ?_⟩, fun h => ⟨hX.aemeasurable, ?_⟩⟩
  · have := h.map_eq
    rw [Measure.map_map hX T.measurable] at this
    exact this
  · rw [← h.map_eq, Measure.map_map hX T.measurable]
    rfl

/-- The i.i.d. property of the weights is preserved by `configEquiv`. -/
theorem isIIDWeights_map_iff (P : Measure Config) (F : Measure ℝ≥0) :
    IsIIDWeights P F ↔ CurvatureVariance.IsIIDWeights (P.map configEquiv) F := by
  unfold IsIIDWeights CurvatureVariance.IsIIDWeights
  rw [iIndepFun_map_equiv_iff]
  have hind : iIndepFun (fun (e' : CurvatureVariance.Edge 1) (ω : Config) ↦
      configEquiv ω e') P ↔ iIndepFun (fun (e : Edge) (ω : Config) ↦ ω e) P := by
    have : (fun (e' : CurvatureVariance.Edge 1) (ω : Config) ↦ configEquiv ω e') =
        fun (e' : CurvatureVariance.Edge 1) (ω : Config) ↦ ω (edgeEquiv.symm e') := by
      funext e' ω
      exact configEquiv_apply ω e'
    rw [this]
    exact iIndepFun_precomp_of_bijective (f := fun (e : Edge) (ω : Config) ↦ ω e)
      (g := edgeEquiv.symm) edgeEquiv.symm.bijective
  rw [hind]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h e'
    refine (hasLaw_map_equiv_iff configEquiv (measurable_pi_apply e') F P).2 ?_
    simpa [configEquiv_apply] using h (edgeEquiv.symm e')
  · intro h e
    have := (hasLaw_map_equiv_iff configEquiv (measurable_pi_apply (edgeEquiv e)) F P).1
      (h (edgeEquiv e))
    simpa [configEquiv_edgeEquiv] using this

/-- Passing to the lattice: the set of configurations with a long, cheap self-avoiding path from
`0` is the preimage under `configEquiv` of the corresponding lattice set. -/
theorem preimage_cheap_paths (a : ℝ) (n : ℕ) :
    {ω : Config | ∃ (v : ℤ × ℤ) (γ : grid.Walk 0 v),
        γ.IsPath ∧ n ≤ γ.length ∧ (walkCost ω γ : ℝ) < a * n} =
      configEquiv ⁻¹' {ω' | ∃ (v : CurvatureVariance.Vertex 1)
        (γ : (CurvatureVariance.latticeGraph 1).Walk 0 v),
        γ.IsPath ∧ n ≤ γ.length ∧ (CurvatureVariance.walkCost ω' γ : ℝ) < a * n} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨v, γ, hp, hn, hc⟩
    refine ⟨toVertex v, (walkEquiv 0 v γ).copy toVertex_zero rfl, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_copy, isPath_walkEquiv]; exact hp
    · rw [SimpleGraph.Walk.length_copy, length_walkEquiv]; exact hn
    · have h : CurvatureVariance.walkCost (configEquiv ω)
          ((walkEquiv 0 v γ).copy toVertex_zero rfl) = walkCost ω γ :=
        (walkCost_copy (configEquiv ω) (walkEquiv 0 v γ) toVertex_zero rfl).trans
          (walkCost_walkEquiv ω γ)
      rw [h]
      exact hc
  · rintro ⟨v', γ', hp, hn, hc⟩
    obtain ⟨v, rfl⟩ := toVertex.surjective v'
    set γ'' : (CurvatureVariance.latticeGraph 1).Walk (toVertex 0) (toVertex v) :=
      γ'.copy toVertex_zero.symm rfl with hγ''
    refine ⟨v, (walkEquiv 0 v).symm γ'', ?_, ?_, ?_⟩
    · rw [← isPath_walkEquiv, Equiv.apply_symm_apply, hγ'', SimpleGraph.Walk.isPath_copy]
      exact hp
    · rw [← length_walkEquiv, Equiv.apply_symm_apply, hγ'', SimpleGraph.Walk.length_copy]
      exact hn
    · have h1 : walkCost ω ((walkEquiv 0 v).symm γ'') =
          CurvatureVariance.walkCost (configEquiv ω) γ'' := by
        have := walkCost_walkEquiv ω ((walkEquiv 0 v).symm γ'')
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      have h2 : CurvatureVariance.walkCost (configEquiv ω) γ'' =
          CurvatureVariance.walkCost (configEquiv ω) γ' :=
        walkCost_copy (configEquiv ω) γ' toVertex_zero.symm rfl
      rw [h1, h2]
      exact hc

/-- **Kesten's estimate on the grid.** -/
theorem measure_exists_isPath_walkCost_lt_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (h0 : F {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1)) :
    ∃ a C₉ : ℝ, 0 < a ∧ 0 < C₉ ∧ ∀ (P : Measure Config) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ n : ℕ, 1 ≤ n →
        P {ω | ∃ (v : ℤ × ℤ) (γ : grid.Walk 0 v),
            γ.IsPath ∧ n ≤ γ.length ∧ (walkCost ω γ : ℝ) < a * n} ≤
          ENNReal.ofReal (Real.exp (-(C₉ * n))) := by
  obtain ⟨a, C, ha, hC, h⟩ :=
    CurvatureVariance.measure_exists_isPath_walkCost_lt_le (m := 1) le_rfl F h0
  refine ⟨a, C, ha, hC, fun P _ hP n hn => ?_⟩
  rw [preimage_cheap_paths, ← MeasurableEquiv.map_apply]
  exact h (P.map configEquiv) ((isIIDWeights_map_iff P F).1 hP) n hn

/-- If `F` has no atoms, then `F {0}` is below the critical probability. -/
theorem singleton_lt_bondCriticalProb_of_forall_eq_zero (F : Measure ℝ≥0)
    (hF : ∀ x, F {x} = 0) :
    F {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) := by
  rw [hF 0]
  exact ENNReal.ofReal_pos.2 (CurvatureVariance.bondCriticalProb_pos le_rfl)

end AhlbergHoffman.Bridge
