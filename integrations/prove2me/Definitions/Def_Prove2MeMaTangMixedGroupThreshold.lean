import Mathlib

namespace Prove2MeMaTangMixedGroupThreshold

abbrev Mixed (d : ℕ) := (Fin d → ZMod 2) × ZMod 3

def Covers {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ x : G, ∃ B : Finset G, B ⊆ A ∧ (∑ y ∈ B, y)=x

noncomputable def successFraction (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) : ℝ :=
  (Set.ncard {A : Finset G | A.card=k ∧ Covers A} : ℝ)/(Fintype.card G).choose k

noncomputable def threshold (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  sInf {k | k ≤ Fintype.card G ∧ (1/2 : ℝ) ≤ successFraction G k}

noncomputable def log2 (x : ℝ) : ℝ := Real.log x/Real.log 2

end Prove2MeMaTangMixedGroupThreshold
