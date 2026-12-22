/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/CurvatureVariance/Infra/FPP/Model.lean. Changed here: the module keywords and import
  paths. Declarations not used here are removed.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Conjectures.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice

/-!
# The model of independent, identically distributed weights

For the predicate `IsIIDWeights P F` (the weights `ω e` are independent under `P`, each with
law `F` on `[0, ∞)`):

* the law of the configuration is the product `Measure.infinitePi (fun _ => F)`, it exists, and it
  is invariant under the translations of `ℤ^d`;
* the cost of a walk is a sum over its darts; with an integrable weight it is integrable with mean
  `length · E τ`, and the cost of a walk with distinct edges (a path) has the moment generating
  function `M(θ)^length`, `M(θ) = E e^{θ τ}`, which gives a Chernoff bound for its upper tail;
* with an integrable weight the passage time is integrable, with `E T(u, v) ≤ |u - v|₁ E τ`;
* exponential moments of `F` below a rate with a finite exponential moment.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace CurvatureVariance.Infra.FPP

open CurvatureVariance.Infra.Percolation (latticeShift)

variable {m : ℕ} {F : Measure ℝ≥0} {P : Measure (Config m)}

/-! ### The law -/

/-- `IsIIDWeights` determines the law: it is the product of `F` over the edges. -/
theorem IsIIDWeights.eq_infinitePi (hP : IsIIDWeights P F) :
    P = Measure.infinitePi (fun _ : Edge m => F) := by
  have h := hP.1.map_fun_eq_infinitePi_map (fun e => measurable_pi_apply e)
  simp only [(hP.2 _).map_eq] at h
  simpa using h

/-- A law of independent weights with a probability law is a probability measure. -/
theorem IsIIDWeights.isProbabilityMeasure [IsProbabilityMeasure F] (hP : IsIIDWeights P F) :
    IsProbabilityMeasure P := by
  rw [(IsIIDWeights.eq_infinitePi hP)]; infer_instance

/-- **Translation invariance** of the law of independent identically distributed weights:
translation permutes the edges, and the law is a product of identical laws. -/
theorem IsIIDWeights.measurePreserving_translate [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (a : Vertex m) : MeasurePreserving (translate a) P P := by
  rw [(IsIIDWeights.eq_infinitePi hP)]
  have heq : (translate a : Config m → Config m) =
      MeasurableEquiv.piCongrLeft (fun _ : Edge m => ℝ≥0) ((latticeShift a).mapEdgeSet.symm) := by
    funext ω e
    rw [translate_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  refine ⟨measurable_translate a, ?_⟩
  rw [heq]
  exact Measure.infinitePi_map_piCongrLeft (μ := fun _ : Edge m => F)
    ((latticeShift a).mapEdgeSet.symm)

/-- Each real weight has law `F` pushed to `ℝ`. -/
theorem IsIIDWeights.hasLaw_real (hP : IsIIDWeights P F) (e : Edge m) :
    HasLaw (fun ω : Config m => (ω e : ℝ)) (F.map ((↑) : ℝ≥0 → ℝ)) P :=
  ⟨measurable_coe_nnreal_real.comp_aemeasurable (hP.2 e).aemeasurable, by
    rw [← (hP.2 e).map_eq, Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply e)]
    rfl⟩

/-- Each real weight has the law of the identity under `F`, as an `IdentDistrib`. -/
theorem IsIIDWeights.identDistrib (hP : IsIIDWeights P F) (e : Edge m) :
    IdentDistrib (fun ω : Config m => (ω e : ℝ)) (fun x : ℝ≥0 => (x : ℝ)) P F :=
  ⟨((IsIIDWeights.hasLaw_real hP) e).aemeasurable, measurable_coe_nnreal_real.aemeasurable, by
    rw [((IsIIDWeights.hasLaw_real hP) e).map_eq]⟩

/-! ### Walk costs as sums over darts -/

/-- The edge traversed by the `i`-th dart of a walk. -/
def dartEdge {u v : Vertex m} (p : (latticeGraph m).Walk u v) (i : Fin p.darts.length) : Edge m :=
  ⟨p.darts[i].edge, p.darts[i].edge_mem⟩

/-- The cost of a walk as a sum over the positions of its darts. -/
theorem coe_walkCost_eq_sum {u v : Vertex m} (p : (latticeGraph m).Walk u v) (ω : Config m) :
    (walkCost ω p : ℝ) = ∑ i : Fin p.darts.length, (ω (dartEdge p i) : ℝ) := by
  have h : walkCost ω p = ∑ i : Fin p.darts.length, ω (dartEdge p i) := by
    change (p.darts.map fun t => ω ⟨t.edge, t.edge_mem⟩).sum = _
    rw [← Fin.sum_univ_getElem]
    exact Fintype.sum_equiv (finCongr (List.length_map ..)) _ _ (fun i => by simp [dartEdge])
  rw [h, NNReal.coe_sum]

theorem walkCost_eq_sum_fun {u v : Vertex m} (p : (latticeGraph m).Walk u v) :
    (fun ω : Config m => (walkCost ω p : ℝ)) =
      ∑ i ∈ Finset.univ, fun ω : Config m => (ω (dartEdge p i) : ℝ) := by
  funext ω
  rw [Finset.sum_apply, coe_walkCost_eq_sum]

/-- The real cost of a fixed walk is measurable in the configuration. -/
theorem measurable_walkCost_real {u v : Vertex m} (p : (latticeGraph m).Walk u v) :
    Measurable fun ω : Config m => (walkCost ω p : ℝ) :=
  (measurable_walkCost p).coe_nnreal_real

/-! ### Moments of walk costs -/

section Moments

variable (hP : IsIIDWeights P F) {u v : Vertex m} (p : (latticeGraph m).Walk u v)
include hP

/-- With an integrable weight, the cost of a walk is integrable. -/
theorem IsIIDWeights.integrable_walkCost (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F) :
    Integrable (fun ω => (walkCost ω p : ℝ)) P := by
  rw [walkCost_eq_sum_fun]
  exact integrable_finsetSum' _ fun i _ =>
    ((IsIIDWeights.identDistrib hP) (dartEdge p i)).integrable_iff.2 hF

/-- With an integrable weight, a walk costs `length · E τ` on average (repeated edges counted with
multiplicity; no independence is needed). -/
theorem IsIIDWeights.integral_walkCost (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F) :
    ∫ ω, (walkCost ω p : ℝ) ∂P = p.length * ∫ x, (x : ℝ) ∂F := by
  simp_rw [coe_walkCost_eq_sum]
  rw [integral_finsetSum _ fun i _ =>
    ((IsIIDWeights.identDistrib hP) (dartEdge p i)).integrable_iff.2 hF]
  simp_rw [((IsIIDWeights.identDistrib hP) _).integral_eq]
  simp

variable (hnodup : p.edges.Nodup)
include hnodup

end Moments

/-! ### The passage time -/

section PassageTime

variable (hP : IsIIDWeights P F) (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F)
include hP hF

/-- With an integrable weight, the passage time is integrable (it is at most the cost of a
coordinate path). -/
theorem IsIIDWeights.integrable_passageTime [IsProbabilityMeasure F] (u v : Vertex m) :
    Integrable (fun ω => (passageTime ω u v : ℝ)) P := by
  have := (IsIIDWeights.isProbabilityMeasure hP)
  obtain ⟨p, -, -⟩ := exists_isPath_length_eq_l1Dist u v
  refine ((IsIIDWeights.integrable_walkCost hP) p hF).mono'
    (measurable_passageTime_real u v).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact NNReal.coe_le_coe.2 (passageTime_le_walkCost ω p)

/-- `E T(u, v) ≤ |u - v|₁ E τ`. -/
theorem IsIIDWeights.integral_passageTime_le [IsProbabilityMeasure F] (u v : Vertex m) :
    ∫ ω, (passageTime ω u v : ℝ) ∂P ≤ l1Dist u v * ∫ x, (x : ℝ) ∂F := by
  obtain ⟨p, -, hl⟩ := exists_isPath_length_eq_l1Dist u v
  rw [← hl, ← (IsIIDWeights.integral_walkCost hP) p hF]
  exact integral_mono ((IsIIDWeights.integrable_passageTime hP) hF u v)
    ((IsIIDWeights.integrable_walkCost hP) p hF)
    fun ω => NNReal.coe_le_coe.2 (passageTime_le_walkCost ω p)

end PassageTime

end CurvatureVariance.Infra.FPP
