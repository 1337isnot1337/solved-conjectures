import Conjectures.JointWordMomentGap

/-! A power sum with a residue-dependent coefficient is the
expectation of a finite sample test. All the probes must land
on the same part. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]
variable {x y : RankSpace}

def sameTest (n : ℕ) (c : ZMod m → ℝ) (w : Reading (Fin (n+2)) m) :=
  ticket (∀ i : Fin (n+1), w.1 i.succ 0) * c (w.2 0)

variable {c : ZMod m → ℝ}

omit [NeZero m] in
theorem same_bound (hc : ∀ a, |c a| ≤ 1) (n : ℕ) (w) : |sameTest n c w| ≤ 1 := by
  rw [sameTest,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ticket_abs _)).trans (hc _)

theorem all_equal_mass (x : ℕ → ℝ) (i n : ℕ) (a : ℝ) :
    (sampleMean x fun r : Fin n → ℕ => ticket (∀ j, r j = i) * a) = (x i)^n * a := by
  rw [sampleMean,weightMean,tsum_eq_single (fun _ => i)]
  · simp [ticket,chance]
  intro r hr
  rw [ticket,ite_eq_right (show ¬ ∀ j, r j = i from fun h => hr (funext h)),zero_mul,mul_zero]

omit [NeZero m] in
theorem same_draw (hc : ∀ a, |c a| ≤ 1) (n : ℕ) {z : SlotState ℕ (ZMod m)}
    (hz : GoodMass z.1) :
    draw (sameTest n c) z = ∑' i, z.1 i ^ (n+2) * c (z.2 i) := by
  let F := fun r => sameTest n c (recordDraw z r)
  change sampleMean z.1 F = _
  have hu (r) : |F r| ≤ 1 := same_bound hc _ _
  rw [take_first hz hu,weightMean]
  refine tsum_congr fun i => ?_
  simp only [F,sameTest,recordDraw,Function.comp_def,Fin.cons_succ,Fin.cons_zero]
  rw [all_equal_mass,← mul_assoc,pow_succ' _ (n+1)]

end
end FerayNonpower.Joint
