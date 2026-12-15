import Conjectures.JointWordChildren

/-! Sorting the subdivided parts preserves every power sum. For
order n+2 the g children contribute the original power times the
factor g raised to the power -(n+1). -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]
variable {x y : RankSpace}
variable {N d n : ℕ}

theorem child_moments (hx : GoodMass x) {g : ℕ → ℕ} (hg : ∀ i, 0 < g i) (n : ℕ) :
    massMoment n (rankAt (childWeights x g)) =
      ∑' i, x i ^ (n+2) * (1 / (g i : ℝ)) ^ (n+1) := by
  have hy := children_good hx hg
  let F := fun t : ℝ => t ^ (n+2)
  have hf : F 0 = 0 := zero_pow (by omega)
  have ht : Summable (fun j => F (childWeights x g j)) :=
    Summable.of_nonneg_of_le (fun _ => pow_nonneg (hy.1 _) _)
      (fun j => pow_le_of_le_one (hy.1 j) (part_bound hy.1 hy.2 j) (by omega)) hy.2.summable
  have hu := (rank_sum hy.2.summable hy.1 hf ht.hasSum).tsum_eq
  refine hu.trans ?_
  rw [← Nat.pairEquiv.tsum_eq]
  have hs := Nat.pairEquiv.summable_iff.mpr ht
  refine hs.tsum_prod.trans (tsum_congr fun i => ?_)
  simp only [Function.comp_def,childWeights,Equiv.symm_apply_apply]
  rw [(child_row x g i hf).tsum_eq]
  have hp : (g i : ℝ) ≠ 0 := by exact_mod_cast (hg i).ne'
  unfold F
  rw [div_pow,one_div,inv_pow,pow_succ _ (n+1)]
  field_simp
  ring

end
end FerayNonpower.Joint
