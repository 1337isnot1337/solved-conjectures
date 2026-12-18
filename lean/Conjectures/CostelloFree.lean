import Conjectures.CostelloHalves

namespace Costello
open Finset
noncomputable section

open Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

variable {k : ℕ}

theorem flat_limit [Nonempty I] (hf : Flat a k) :
    Tendsto (multiplicity a) atTop (𝓝 (2*((1:ℝ)/2)^k)) := by
  have ht := ((tendsto_const_nhds (x:=(1:ℝ)/2)).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)))).pow k
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.const_mul 2) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [multiplicity,flat_total hf]
    have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ (pow_pos h k),mul_assoc,← mul_pow,one_div,inv_mul_eq_div]
    exact flat_lower hf n
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    rw [multiplicity,flat_total hf,div_le_iff₀ (pow_pos h k),mul_assoc,← mul_pow,
      add_mul,one_div,inv_mul_eq_div,div_mul_cancel₀ _ h.ne']
    exact flat_upper hf hn

theorem no_indices [IsEmpty I] (a : I → ℤ) : Converges a := by
  classical
  have hf : Flat a 0 := by
    rw [← show Fintype.card I = 0 by simp]
    exact zero_flat (a:=a) (fun i => isEmptyElim i)
  refine ⟨1,tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)⟩
  have he : least a n = total a n := by
    unfold least score monoSet total
    rw [filter_true_of_mem (fun _ _ i => isEmptyElim i)]
  simp [multiplicity,he,flat_total hf]

end
end Costello
