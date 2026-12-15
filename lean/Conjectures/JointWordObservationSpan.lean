import Conjectures.JointWordOutputs

/-! Convergence on a multiplicatively closed family of continuous
observations extends to its linear span. Point separation then
supplies weak convergence on the compact space. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]

variable (P : ℕ → ProbabilityMeasure (K → CompactRanks)) (Q : ProbabilityMeasure (K → CompactRanks))
    (S : Submonoid C(K → CompactRanks, ℝ))

theorem observed_convergence
    (hs : ∀ x y : K → CompactRanks, x ≠ y → ∃ f ∈ S, f x ≠ f y)
    (h : ∀ f ∈ S, tracks P Q f) : Tendsto P atTop (𝓝 Q) := by
  apply separating_convergence P Q (Algebra.adjoin ℝ (S : Set C(K → CompactRanks, ℝ)))
  · intro x y hxy
    obtain ⟨f,hf,hn⟩ := hs x y hxy
    exact ⟨_,⟨f,Algebra.subset_adjoin hf,rfl⟩,hn⟩
  intro f hf
  change f ∈ (Algebra.adjoin ℝ (S : Set C(K → CompactRanks, ℝ))).toSubmodule at hf
  rw [Algebra.adjoin_eq_span,Submonoid.closure_eq] at hf
  refine Submodule.span_induction (p := fun a _ => tracks P Q a) h ?_ ?_ ?_ hf
  · simp [tracks]
  · exact fun _ _ _ _ hx hy => tracks_add P Q hx hy
  intro a x _ hx
  rw [Algebra.smul_def]
  exact tracks_scale P Q hx a

def Determines (Y : Outputs J K m) :=
  ∀ x y : K → CompactRanks, x ≠ y → ∃ f, Observable Y f ∧ f x ≠ f y

end
end FerayNonpower.Joint
