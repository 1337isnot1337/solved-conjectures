import Conjectures.SumCurveScale
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Function.Floor

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
/-- Work with half-open intervals. Endpoints have zero mass for densities. -/
def Based (μ : Measure ℝ) (c : ℝ) := ∀ᵐ x ∂μ, x ∈ Set.Ico 0 c

structure ContinuousLaw (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  ac : μ ≪ volume
  support : Based μ 1

def cell (n i : ℕ) : Set ℝ := Set.Ico ((i:ℝ)/n) ((i+1:ℝ)/n)

def bins (n : ℕ) (μ : Measure ℝ) (i : ℕ) := μ.real (cell n i)

theorem cell_measurable (n i : ℕ) : MeasurableSet (cell n i) := measurableSet_Ico

theorem cell_spec (hn : 0 < n) {x : ℝ} :
    x ∈ cell n i ↔ (i:ℝ) ≤ n*x ∧ n*x < (i:ℝ)+1 := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [cell,Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp,mul_comm x]

theorem cell_unique (hn : 0 < n) {x : ℝ} (hi : x ∈ cell n i)
    (hj : x ∈ cell n j) : i = j := by
  rw [cell_spec hn] at hi hj
  have hu : i < j+1 := by exact_mod_cast hi.1.trans_lt hj.2
  have hv : j < i+1 := by exact_mod_cast hj.1.trans_lt hi.2
  omega

theorem cell_disjoint (hn : 0 < n) (S : Set ℕ) : S.PairwiseDisjoint (cell n) :=
  fun _ _ _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (cell_unique hn hi hj)

theorem locate (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ cell n ⌊n*x⌋₊ :=
  (cell_spec hn).mpr ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem volume_cell (n : ℕ) (i : ℕ) :
    volume (cell n i) = ENNReal.ofReal (1/(n:ℝ)) := by
  rw [cell,Real.volume_Ico]
  congr 1
  ring

end
end SumCurve
