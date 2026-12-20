import Conjectures.JointWordUniformOutput
import Mathlib.Analysis.PSeries

/-! Moments of orders two and higher are continuous even at a limit
where some mass disappears. Ranked order supplies a common summable
majorant for those powers. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]
variable {x y : RankSpace}

def massMoment (n : ℕ) (x : RankSpace) := ∑' i, x i ^ (n+2)

theorem rank_decay (h : subPartition x) (i : ℕ) : x i ≤ 1 / ((i : ℝ)+1) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hh := sum_le_sum (s := range (i+1)) (f := fun _ => x i) (g := x)
    fun j hj => h.2.1 (Nat.le_of_lt_succ (mem_range.mp hj))
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
    hh.trans (h.2.2 (i+1))

theorem has_moment (h : subPartition x) (n : ℕ) :
    HasSum (fun i => x i ^ (n+2)) (massMoment n x) := by
  refine (Summable.of_nonneg_of_le (fun i => pow_nonneg (h.1 i) (n+2))
    (fun i => pow_le_of_le_one (h.1 i) (subPartition_cube h i).2 (by omega))
    (subPartition_sum h).1).hasSum

theorem moment_continuous (n : ℕ) :
    Continuous (fun x : CompactRanks => massMoment n x.val) := by
  have hs : Summable (fun i : ℕ => 1 / ((i : ℝ)+1)^2) := by
    have hh := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hh
  refine continuous_tsum (f := fun i (z : CompactRanks) => z.val i ^ (n+2))
    (fun i => ((continuous_apply i).comp continuous_subtype_val).pow _) hs ?_
  intro i z
  have hn := z.property.1 i
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hn _)]
  refine (pow_le_pow_of_le_one hn (subPartition_cube z.property i).2
    (by omega : 2 ≤ n+2)).trans ?_
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ hn (rank_decay z.property i) 2

end
end FerayNonpower.Joint
