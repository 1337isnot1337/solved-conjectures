import Conjectures.JointWordChildMoments

/-! Realize the ideal output for one exponent on the common marked
root, use the prescribed subdivision and rank all children together. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]
variable {x y : RankSpace}
variable {N d n : ℕ}

def splitCount (d : ℕ) (t : MarkedRoot m) (i : ℕ) := childrenCount d (t.2 i)

def splitWeights (d : ℕ) (t : MarkedRoot m) := childWeights t.1.val (splitCount d t)

omit [NeZero m] in
theorem split_good (hd : 0 < d) (t : MarkedRoot m) : GoodMass (splitWeights d t) :=
  children_good (root_mass t) (fun _ => Nat.gcd_pos_of_pos_right _ hd)

def subdivide (hd : 0 < d) (t : MarkedRoot m) : UnitRanks :=
  ⟨rankAt (splitWeights d t),sorted_unit (split_good hd t)⟩

theorem measurable_subdivide (hd : 0 < d) : Measurable (subdivide (m := m) hd) := by
  refine (measurable_order ?_ (split_good (m := m) hd)).subtype_mk
  intro i
  let p := Nat.pairEquiv.symm i
  have hx : Measurable (fun t : MarkedRoot m => t.1.val p.1) :=
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_fst)
  have hg : Measurable (fun t : MarkedRoot m => splitCount d t p.1) :=
    (measurable_of_finite (childrenCount (m := m) d)).comp
      ((measurable_pi_apply _).comp measurable_snd)
  exact Measurable.ite (measurableSet_lt (measurable_const (a := p.2)) hg)
    (hx.div ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hg)) measurable_const

omit [NeZero m] in
theorem ideal_moment (hd : 0 < d) (t : MarkedRoot m) (n : ℕ) :
    massMoment n (subdivide hd t).val =
      weightedMoment n (powerFactor d n) (rootState t) :=
  child_moments (root_mass t) (g := splitCount d t) (fun _ => Nat.gcd_pos_of_pos_right _ hd) n

end
end FerayNonpower.Joint
