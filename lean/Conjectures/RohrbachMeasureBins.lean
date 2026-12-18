import Conjectures.RohrbachMeasure
import Conjectures.RohrbachCore
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.Floor

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

def bucket (n : ℕ) (x : Point) := ⌊(n:ℝ)*x.val⌋₊

def bin (n i : ℕ) := {x : Point | bucket n x = i}

def weights (μ : Dist) (n i : ℕ) := μ.toMeasure.real (bin n i)

theorem bin_measurable (n i : ℕ) : MeasurableSet (bin n i) := by
  have hc : Measurable (bucket n) := (measurable_const.mul measurable_subtype_coe).nat_floor
  exact hc (measurableSet_singleton i)

theorem weights_pos (μ : Dist) (n i : ℕ) : 0 ≤ weights μ n i :=
  measureReal_nonneg

theorem weights_total (μ : Dist) (n : ℕ) : total n (weights μ n) ≤ 1 := by
  have hd : Set.PairwiseDisjoint (↑(range n)) (bin n) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj =>
      hij ((show bucket n x = i from hi).symm.trans hj)
  refine (sum_measureReal_le_measureReal_univ (μ:=μ.toMeasure)
    (fun i _ => bin_measurable n i) hd).trans ?_
  simp [Measure.real]

def boxes (n s : ℕ) :=
  ⋃ i ∈ range (s+1), (bin n i ×ˢ bin n (s-i))

theorem mem_boxes {p : Point × Point} (he : bucket n p.1 + bucket n p.2 = s) :
    p ∈ boxes n s := by
  simp only [boxes,Set.mem_iUnion,mem_range]
  exact ⟨_,show bucket n p.1 < s+1 by omega,rfl,show bucket n p.2 = s-bucket n p.1 by omega⟩

theorem boxes_upper (μ : Dist) (n s : ℕ) :
    (μ.toMeasure.prod μ.toMeasure).real (boxes n s) ≤ square (weights μ n) s := by
  unfold boxes
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  simp only [measureReal_prod_prod,square,weights,le_refl]

end
end Rohrbach
