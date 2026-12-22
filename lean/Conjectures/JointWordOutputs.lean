import Conjectures.JointWordRootLaw

/-! A family of output rankings at finite degree and on the reference
space. A test is observable when the same finite reading evaluates
it in both models. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] {m : ℕ}

structure Outputs (J K : Type) (m : ℕ) where
  actual : (N : ℕ) → (J → Perm (Fin (N+1))) → K → UnitRanks
  ideal : (J → MarkedRoot m) → K → UnitRanks
  measurable : Measurable ideal

variable (Y : Outputs J K m)

def Observable (f : C(K → CompactRanks, ℝ)) : Prop :=
  ∃ (k : ℕ) (M : ℝ) (H : J → Reading (Fin k) m → ℝ), 1 ≤ M ∧ (∀ j w, |H j w| ≤ M) ∧
    (∀ N W, f (unitFamily (Y.actual N W)) = ∏ j, draw (H j) (tagged m N (W j))) ∧
    (∀ t, f (unitFamily (Y.ideal t)) = ∏ j, draw (H j) (rootState (t j)))

theorem good_tagged {N : ℕ} (m : ℕ) (W : Perm (Fin (N+1))) :
    GoodMass (tagged m N W).1 :=
  ⟨(permutation_mass W).1,(permutation_mass W).2.2⟩

theorem observable_one : Observable Y 1 := by
  refine ⟨0,1,fun _ _ => 1,le_rfl,fun _ _ => abs_one.le,?_,?_⟩
  · intro N W
    simp only [ContinuousMap.one_apply,draw_one (good_tagged m _),prod_const_one]
  intro t
  simp only [ContinuousMap.one_apply,draw_one (root_mass _),prod_const_one]

theorem Observable.mul {f g : C(K → CompactRanks, ℝ)}
    (hf : Observable Y f) (hg : Observable Y g) : Observable Y (f * g) := by
  obtain ⟨k,M,H,hM,hH,ha,hb⟩ := hf
  obtain ⟨n,L,G,hL,hG,hc,hd⟩ := hg
  refine ⟨k+n,M*L,fun j => pairReading (H j) (G j),one_le_mul_of_one_le_of_one_le hM hL,
    fun j => pair_bound (hH j) (hG j),?_,?_⟩
  · intro N W
    rw [ContinuousMap.mul_apply,ha,hc,← prod_mul_distrib]
    exact prod_congr rfl fun j _ => (draw_product (hH j) (hG j) (good_tagged m _)).symm
  intro t
  rw [ContinuousMap.mul_apply,hb,hd,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => (draw_product (hH j) (hG j) (root_mass _)).symm

def observations : Submonoid C(K → CompactRanks, ℝ) where
  carrier := {f | Observable Y f}
  one_mem' := observable_one Y
  mul_mem' := Observable.mul Y

end
end FerayNonpower.Joint
