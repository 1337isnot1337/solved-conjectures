import Mathlib

namespace Prove2MeErdosTwoDesigns

-- Both the whole space and the design replacing a line use the same point labels.
def IsTwoDesignOn {v : ℕ} (S : Finset (Fin v)) (lines : Finset (Finset (Fin v))) : Prop :=
  (∀ L ∈ lines, L ⊆ S ∧ 2 ≤ L.card) ∧
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃! L : Finset (Fin v), L ∈ lines ∧ x ∈ L ∧ y ∈ L

def IsNearPencil {v : ℕ} (lines : Finset (Finset (Fin v))) : Prop :=
  IsTwoDesignOn Finset.univ lines ∧ ∃ L ∈ lines, L.card + 1 = v

abbrev LineFamily (n : ℕ) := Finset (Finset (Fin (n ^ 2 + n + 1)))

-- At this point count, the pair axiom and uniform line size force all plane axioms.
def IsProjectivePlane (n : ℕ) (lines : LineFamily n) : Prop :=
  2 ≤ n ∧ IsTwoDesignOn Finset.univ lines ∧ ∀ L ∈ lines, L.card = n + 1

def IsOneLineBreak (n : ℕ) (lines : LineFamily n) : Prop :=
  ∃ plane : LineFamily n, IsProjectivePlane n plane ∧
    ∃ L ∈ plane, ∃ replacement : LineFamily n,
      2 ≤ replacement.card ∧ IsTwoDesignOn L replacement ∧
      lines = plane.erase L ∪ replacement

end Prove2MeErdosTwoDesigns
