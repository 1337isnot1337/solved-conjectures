import Conjectures.RohrbachMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

/-- Weak compactness along a finer nontrivial filter. -/
theorem compact_limit (f : ℕ → Dist) :
    ∃ (μ : Dist) (F : Filter ℕ), NeBot F ∧ F ≤ atTop ∧ Tendsto f F (𝓝 μ) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  exact ⟨(U.map f).lim,U,inferInstance,Ultrafilter.of_le _,(U.map f).le_nhds_lim⟩

theorem closed_upper {μ : Dist} {F : Filter ℕ} {f : ℕ → Dist}
    (h : Tendsto f F (𝓝 μ)) {S : Set ℝ} (hs : IsClosed S) :
    limsup (fun n => sums (f n) S) F ≤ sums μ S := by
  have ht : Tendsto (fun i => (f i).prod (f i)) F (𝓝 (μ.prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (μ,μ)).comp (h.prodMk_nhds h)
  simp only [sums,Measure.map_apply addPair_continuous.measurable hs.measurableSet]
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht
    (hs.preimage addPair_continuous)

end
end Rohrbach
