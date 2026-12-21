import Conjectures.SumCurveMeasureUniform
import Conjectures.SumCurveMeasureSlice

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
def step (n k : ℕ) (w : ℕ → ℝ) := spikes n k w ∗ uniform n

theorem step_apply (hn : 0 < n) (k : ℕ) (w : ℕ → ℝ) (S : Set ℝ) :
    step n k w S =
      ∑ i ∈ range k, ENNReal.ofReal (w i) * n * (volume.restrict (cell n i)) S := by
  have := uniform_prob hn
  rw [step,spikes_conv,Measure.finsetSum_apply]
  exact sum_congr rfl fun i _ => by
    rw [uniform_shift hn,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem step_bound (hn : 0 < n) (k : ℕ)
    (hw : ∀ i, n * w i ≤ a) : step n k w ≤ ENNReal.ofReal a • volume := by
  apply Measure.le_iff.mpr
  intro S hs
  rw [step_apply hn,Measure.smul_apply,smul_eq_mul]
  have hd : Set.PairwiseDisjoint (↑(range k)) (fun i => S ∩ cell n i) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (cell_unique hn hi.2 hj.2)
  have hl : ∑ i ∈ range k, volume (S ∩ cell n i) ≤ volume S := by
    rw [← measure_biUnion_finset hd (fun i _ => hs.inter (cell_measurable _ _))]
    exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  apply le_trans _ (mul_le_mul_right hl (ENNReal.ofReal a))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Measure.restrict_apply hs]
  refine mul_le_mul_left ?_ _
  rw [mul_comm,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hw i)

theorem Law.as_measure (h : Law n w) : ContinuousLaw (step n n w) := by
  have := uniform_prob h.length
  have := h.prob
  refine ⟨by unfold step;infer_instance,Measure.conv_absolutelyContinuous (uniform_ac _),?_⟩
  rw [Based,ae_iff,step_apply h.length]
  refine sum_eq_zero fun i hi => ?_
  have ht : {x : ℝ | x ∉ Set.Ico (0:ℝ) 1} ∩ cell n i = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hp := h.length
    have he := mem_range.mp hi
    apply hx.1
    refine ⟨le_trans (by positivity) hx.2.1,?_⟩
    have hl := ((cell_spec hp).mp hx.2).2
    have hh : (i:ℝ)+1 ≤ n := by exact_mod_cast he
    exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp
      (by rw [mul_one];exact hl.trans_le hh)
  rw [Measure.restrict_apply' (cell_measurable _ _),ht,measure_empty,mul_zero]

end
end SumCurve
