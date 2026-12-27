import Mathlib

namespace Prove2MeErdosKleitmanMaximalUnions

abbrev Family (n : ℕ) := Set (Set (Fin n))

def IsIntersecting {n : ℕ} (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def IsMaximalIntersecting {n : ℕ} (F : Family n) : Prop :=
  IsIntersecting F ∧
    ∀ G : Family n, IsIntersecting G → F ⊆ G → G = F

def IsTwoUnion {n : ℕ} (U : Family n) : Prop :=
  ∃ F G : Family n, F ≠ G ∧ IsMaximalIntersecting F ∧ IsMaximalIntersecting G ∧ U = F ∪ G

def IsMaximalTwoUnion {n : ℕ} (U : Family n) : Prop :=
  IsTwoUnion U ∧
    ∀ V : Family n, IsTwoUnion V → U ⊆ V → V = U

noncomputable def maximalUnionCount (n : ℕ) : ℕ :=
  Set.ncard {U : Family n | IsMaximalTwoUnion U}

end Prove2MeErdosKleitmanMaximalUnions
