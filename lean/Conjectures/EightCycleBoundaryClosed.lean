import Conjectures.EightCycleBoundaryDefs

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

def Coherent (S : A → B → Prop) :=
  ∀ x ∈ active S, ∀ y ∈ active S, x ≠ y → (¬ ∃ b, S x b ∧ S y b) →
    ∃ z w, z ≠ w ∧ middle S x y z ∧ middle S x y w ∧ middle S z w x ∧ middle S z w y

omit [Fintype A] [Fintype B] in
theorem middle_sub (sub : ∀ ⦃a b⦄, S a b → R a b)
    (h : middle S x y z) : middle R x y z := by
  obtain ⟨ne,m,b,c,h,p,q,r,s⟩ := h
  exact ⟨ne,m,b,c,h,sub p,sub q,sub r,sub s⟩

omit [Fintype A] [Fintype B] in
theorem middle_comm (h : middle S x y z) : middle S y x z := by
  obtain ⟨ne,m,b,c,h,p,q,r,s⟩ := h
  exact ⟨m,ne,c,b,h.symm,s,r,q,p⟩

omit [Fintype A] in
theorem degree_sub (sub : ∀ ⦃a b⦄, S a b → R a b) (x : A) :
    (links S x).card ≤ (links R x).card :=
  card_le_card fun _ h => link_iff.mpr (sub (link_iff.mp h))

omit [Fintype A] [Fintype B] in
theorem dual_sub (sub : ∀ ⦃a b⦄, S a b → R a b) :
    ∀ ⦃b a⦄, flip S b a → flip R b a := fun _ _ h => sub h

end
end EightCycle.Boundary
