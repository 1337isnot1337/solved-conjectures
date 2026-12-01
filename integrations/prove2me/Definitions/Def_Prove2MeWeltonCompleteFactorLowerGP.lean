import Mathlib

namespace Prove2MeWeltonCompleteFactorLowerGP

def Walk {V : Type*} (G : SimpleGraph V) (u v : V) (k : ℕ) : Prop :=
  ∃ x : Fin (k+1) → V, x 0=u ∧ x (Fin.last k)=v ∧
    ∀ i : Fin k, G.Adj (x i.castSucc) (x i.succ)

def GP {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w →
    ¬ ∃ a b, Walk G u v a ∧ Walk G v w b ∧ ∀ d, Walk G u w d → a+b ≤ d

def MaximalGP {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  GP G S ∧ ∀ T : Finset V, S ⊆ T → GP G T → T=S

def Cart {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj a b := a ≠ b ∧ ((a.1=b.1 ∧ H.Adj a.2 b.2) ∨ (G.Adj a.1 b.1 ∧ a.2=b.2))
  symm := ⟨by
    intro a b h
    refine ⟨Ne.symm h.1,?_⟩
    exact h.2.elim (fun h => Or.inl ⟨h.1.symm,H.symm.symm _ _ h.2⟩)
      (fun h => Or.inr ⟨G.symm.symm _ _ h.1,h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Prove2MeWeltonCompleteFactorLowerGP
