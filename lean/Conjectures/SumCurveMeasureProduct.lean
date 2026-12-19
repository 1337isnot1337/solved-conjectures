import Conjectures.SumCurveMeasureDiagonal
import Conjectures.SumCurveMeasureSpikes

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
theorem Profile.product (h : Profile n w) :
    spikes n n w ∗ spikes n n w = spikes n (2*n) (Rohrbach.square w) := by
  let g (i j : ℕ) :=
    ENNReal.ofReal (w i * w j) • Measure.dirac (((i+j:ℕ):ℝ)/n)
  have hz (i j : ℕ) (hi : n ≤ i ∨ n ≤ j) : g i j = 0 := by
    rcases hi with hi | hj
    · simp [g,h.stop i hi]
    simp [g,h.stop j hj]
  rw [spikes_conv]
  refine Eq.trans ?_ ((diagonal hz).symm.trans ?_)
  · refine sum_congr rfl ?_
    intro i _
    rw [Measure.conv_comm,spikes_conv,Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    rw [Measure.dirac_conv_dirac,smul_smul]
    unfold g
    rw [ENNReal.ofReal_mul (h.pos _),Nat.cast_add,add_div,add_comm ((i:ℝ)/n)]
  unfold spikes
  refine sum_congr rfl fun s _ => ?_
  rw [Rohrbach.square,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (h.pos _) (h.pos _)),Finset.sum_smul]
  exact sum_congr rfl fun i hi => by
    unfold g
    rw [Nat.add_sub_of_le (by have := mem_range.mp hi;omega : i ≤ s)]

theorem conv_mono [SFinite ξ] (he : μ ≤ ν) : μ ∗ ξ ≤ ν ∗ ξ :=
  Measure.map_mono (Measure.prod_mono he le_rfl) (by fun_prop)

theorem Profile.expand (h : Profile n w) [IsFiniteMeasure μ] :
    (spikes n n w ∗ μ) ∗ (spikes n n w ∗ μ) =
      (spikes n (2*n) (Rohrbach.square w) ∗ μ) ∗ μ := by
  rw [← h.product]
  simp only [← Measure.conv_assoc]
  rw [Measure.conv_assoc _ μ,Measure.conv_comm μ (spikes n n w),← Measure.conv_assoc]

end
end SumCurve
