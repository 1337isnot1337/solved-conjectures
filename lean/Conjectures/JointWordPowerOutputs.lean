import Conjectures.JointWordSubdivide

/-! A list of powers indexed by K. The function from K to the list
of distinct roots J need not be injective. Both the finite and the
limiting rankings use exactly the indicated root in each coordinate. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]

variable (a : K → J) {d : K → ℕ} (hd : ∀ i, 0 < d i)

def powerOutputs (m : ℕ) [NeZero m] (a : K → J) (hd : ∀ i, 0 < d i) : Outputs J K m where
  actual N W i := ⟨rankedCycles N (W (a i) ^ d i),permutation_mass _⟩
  ideal t i := subdivide (hd i) (t (a i))
  measurable := measurable_pi_iff.mpr fun i =>
    (measurable_subdivide (hd i)).comp (measurable_pi_apply (a i))

omit [Fintype J] [Fintype K] in
theorem powers_rule (hm : ∀ i, d i ∣ m) : MomentRule (powerOutputs m a hd) := by
  intro i n
  exact ⟨a i,powerFactor (d i) n,factor_bound (hd i) n,
    fun _ W => power_moment (W (a i)) (hd i) (hm i) n,
    fun t => ideal_moment (hd i) (t (a i)) n⟩

omit [Fintype K] in
theorem powers_determine (hm : ∀ i, d i ∣ m) : Determines (powerOutputs m a hd) :=
  (powers_rule a hd hm).determines

end
end FerayNonpower.Joint
