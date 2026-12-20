import Conjectures.PathPairOverlap

namespace PathPair.Packing
open Finset Function SimpleGraph Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

/-- Minimize the number of common ordered edges. If one remains,
a single exchange improves the minimum. -/
theorem pack (G H : SimpleGraph V)
    (room : 2 + 2*G.maxDegree*H.maxDegree < Fintype.card V) :
    ∃ f : Perm V, Disjoint G.edgeSet (reindex H f).edgeSet := by
  have ex : ∃ n : ℕ, ∃ f : Perm V, (overlap G H f).card = n := ⟨_,Equiv.refl V,rfl⟩
  obtain ⟨f,hf⟩ := Nat.find_spec ex
  refine ⟨f,Set.disjoint_left.mpr ?_⟩
  intro e a c
  induction e using Sym2.ind with
  | _ x y =>
    have q : 2 + 2*G.maxDegree*(reindex H f).maxDegree < Fintype.card V :=
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (reindex_degree H f)) _) room
    obtain ⟨z,hz⟩ := avoid G (reindex H f) q x y
    have strict := improve (f:=f) (H:=H) (mem_overlap.mpr ⟨a,c⟩) hz
    rw [hf] at strict
    exact not_lt_of_ge (Nat.find_min' ex ⟨(swap x z).trans f,rfl⟩) strict

end
end PathPair.Packing
