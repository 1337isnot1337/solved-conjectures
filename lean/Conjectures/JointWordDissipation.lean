import Conjectures.JointWordReversible

/-! The two-step difference tends to zero without an appeal to the
spectral theorem. Reversibility expresses its squared norm as a
second difference of a bounded decreasing sequence. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def energy (F : RankTest) (m : ℕ) := stickMean (splitMerge^[m] F * splitMerge^[m] F)

theorem energy_decreasing (F : RankTest) : Antitone (energy F) := by
  apply antitone_nat_of_succ_le
  intro m
  unfold energy
  rw [Function.iterate_succ_apply']
  exact contraction _

theorem energy_limit (F : RankTest) : ∃ q : ℝ, Tendsto (energy F) atTop (𝓝 q) := by
  have hb : BddBelow (Set.range (energy F)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨m,rfl⟩
    exact integral_nonneg fun x => mul_self_nonneg _
  exact ⟨_,tendsto_atTop_ciInf (energy_decreasing F) hb⟩

def gap (F : RankTest) (m : ℕ) := splitMerge^[m + 2] F - splitMerge^[m] F

theorem gap_identity (F : RankTest) (m : ℕ) :
    stickMean (gap F m * gap F m) =
      energy F (m+2) - energy F (m+1) - energy F (m+1) + energy F m := by
  let u := splitMerge^[m] F
  let v := splitMerge^[m + 2] F
  have he : stickMean (u * v) = energy F (m+1) := by
    unfold energy u v
    rw [Function.iterate_succ_apply' splitMerge (m+1),reversible,
      Function.iterate_succ_apply' splitMerge m]
  have hx : gap F m * gap F m = v*v - u*v - u*v + u*u := by
    change (v-u)*(v-u) = _
    ring
  rw [hx,← he]
  have h1 (A B : RankTest) : stickMean (A+B) = stickMean A + stickMean B :=
    integral_add (A.integrable _) (B.integrable _)
  have h2 (A B : RankTest) : stickMean (A-B) = stickMean A - stickMean B :=
    integral_sub (A.integrable _) (B.integrable _)
  rw [h1,h2,h2]
  rfl

theorem gap_squared_limit (F : RankTest) :
    Tendsto (fun m => stickMean (gap F m * gap F m)) atTop (𝓝 0) := by
  obtain ⟨q,hq⟩ := energy_limit F
  have hm (k : ℕ) : Tendsto (fun m => energy F (m+k)) atTop (𝓝 q) :=
    hq.comp (tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id)
  simp_rw [gap_identity]
  simpa only [sub_self,zero_sub,neg_add_cancel] using (((hm 2).sub (hm 1)).sub (hm 1)).add hq

theorem gap_l1_limit (F : RankTest) :
    Tendsto (fun m => ∫ x, |gap F m x| ∂(stickProbability : Measure RankSpace))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε * ε := mul_pos hε hε
  filter_upwards [(gap_squared_limit F).eventually (gt_mem_nhds hp)] with m hm
  have hA := (gap F m).integrable (stickProbability : Measure RankSpace)
  have hB := (gap F m * gap F m).integrable (stickProbability : Measure RankSpace)
  have hi := integral_mono ((hA.abs).const_mul (2 * ε)) (hB.add (integrable_const (ε * ε)))
    (show (fun x => 2 * ε * |gap F m x|) ≤ fun x => (gap F m * gap F m) x + ε * ε from
      fun x => by
        simp only [BoundedContinuousFunction.mul_apply]
        nlinarith [sq_nonneg (|gap F m x| - ε),sq_abs (gap F m x)])
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add hB (integrable_const _),integral_const,probReal_univ,
    one_smul] at hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * ε by positivity)
  unfold stickMean at hm
  linarith


end
end FerayNonpower.Joint
