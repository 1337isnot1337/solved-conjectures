import Conjectures.JointWordMomentReading

/-! A criterion for a joint output limit. Each power sum can
use a different coefficient, evaluated on one selected root.
Several output lists can use the same root. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]
variable {x y : RankSpace}

def weightedMoment (n : ℕ) (b : ZMod m → ℝ) (z : SlotState ℕ (ZMod m)) :=
  ∑' i, z.1 i ^ (n+2) * b (z.2 i)

def MomentRule (Y : Outputs J K m) :=
  ∀ i : K, ∀ n : ℕ, ∃ (j : J) (b : ZMod m → ℝ), (∀ a, |b a| ≤ 1) ∧
    (∀ N W, massMoment n (Y.actual N W i).val = weightedMoment n b (tagged m N (W j))) ∧
    (∀ t, massMoment n (Y.ideal t i).val = weightedMoment n b (rootState (t j)))

def readMoment (i : K) (n : ℕ) : C(K → CompactRanks, ℝ) :=
  ⟨fun x => massMoment n (x i).val,(moment_continuous n).comp (continuous_apply i)⟩

omit [NeZero m] [Fintype K] in
theorem MomentRule.determines {Y : Outputs J K m} (h : MomentRule Y) : Determines Y := by
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  obtain ⟨n,hn⟩ := moment_separates (x i).property (y i).property
    (fun he => hi (Subtype.ext he))
  obtain ⟨j,b,hb,ha,ht⟩ := h i n
  let H := fun l : J => if l = j then sameTest n b else fun _ => (1 : ℝ)
  have hu (l w) : |H l w| ≤ 1 := by
    unfold H
    split
    · exact same_bound hb _ _
    exact abs_one.le
  have hp (z : J → SlotState ℕ (ZMod m)) (hz : ∀ l, GoodMass (z l).1) :
      (∏ l, draw (H l) (z l)) = weightedMoment n b (z j) := by
    rw [prod_eq_single_of_mem j (mem_univ _)]
    · rw [show H j = _ from ite_eq_left rfl]
      exact same_draw hb n (hz j)
    intro l _ hl
    rw [show H l = _ from ite_eq_right hl]
    exact draw_one (hz l) _
  refine ⟨readMoment i n,⟨n+2,1,H,le_rfl,hu,?_,?_⟩,hn⟩
  · exact fun N W => (ha N W).trans (hp _ (fun l => good_tagged m (W l))).symm
  exact fun t => (ht t).trans (hp _ (fun l => root_mass (t l))).symm

end
end FerayNonpower.Joint
