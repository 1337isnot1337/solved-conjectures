import Mathlib

open scoped Classical

namespace Prove2MeShramovJordan

def abelianSub {G : Type*} [Group G] (A : Subgroup G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x * y = y * x

end Prove2MeShramovJordan
