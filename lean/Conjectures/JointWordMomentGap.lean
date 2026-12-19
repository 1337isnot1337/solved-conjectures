import Conjectures.JointWordMassMoment

/-! If the first unequal entry of two lists is larger in the first
list, some sufficiently high power sum of that list is larger. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]
variable {x y : RankSpace}

theorem moment_gap (hx : subPartition x) (hy : subPartition y) (i : ℕ)
    (he : ∀ j < i, x j = y j) (hi : y i < x i) :
    ∃ n, massMoment n y < massMoment n x := by
  have hp := (hy.1 i).trans_lt hi
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hy.1 i) hp.le)
    ((div_lt_one hp).mpr hi)
  obtain ⟨n,hn⟩ := ((ht.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hp)).exists
  change (y i / x i)^(n+1) < x i at hn
  rw [div_pow,div_lt_iff₀ (pow_pos hp _),← pow_succ'] at hn
  refine ⟨n,?_⟩
  have hs := ((has_moment hx n).sub (hasSum_ite_eq i (x i^(n+2)))).add
    ((subPartition_sum hy).1.hasSum.mul_right (y i^(n+1)))
  have hh : massMoment n y ≤ massMoment n x - x i^(n+2) + (∑' j, y j) * y i^(n+1) := by
    refine hasSum_le ?_ (has_moment hy n) hs
    intro j
    rcases lt_or_ge j i with hj | hj
    · rw [ite_eq_right hj.ne,sub_zero,he j hj]
      exact le_add_of_nonneg_right (mul_nonneg (hy.1 _) (pow_nonneg (hy.1 _) _))
    have ha : 0 ≤ x j ^ (n+2) - (if j = i then x i ^ (n+2) else 0) := by
      split
      · next h => rw [h,sub_self]
      exact sub_nonneg.mpr (pow_nonneg (hx.1 _) _)
    refine le_trans ?_ (le_add_of_nonneg_left ha)
    rw [pow_succ' (y j) (n+1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hy.1 j) (hy.2.1 hj) _) (hy.1 j)
  have hu := mul_le_of_le_one_left (pow_nonneg (hy.1 i) (n+1)) (subPartition_sum hy).2.1
  linarith only [hu,hn,hh]

theorem moment_separates (hx : subPartition x) (hy : subPartition y) (h : x ≠ y) :
    ∃ n, massMoment n x ≠ massMoment n y := by
  have hh := Function.ne_iff.mp h
  let i := Nat.find hh
  have he : ∀ j < i, x j = y j := fun j hj => not_not.mp (Nat.find_min hh hj)
  rcases (Nat.find_spec hh).lt_or_gt with hi | hi
  · obtain ⟨n,hn⟩ := moment_gap hy hx i (fun j hj => (he j hj).symm) hi
    exact ⟨n,hn.ne⟩
  obtain ⟨n,hn⟩ := moment_gap hx hy i he hi
  exact ⟨n,hn.ne'⟩

end
end FerayNonpower.Joint
