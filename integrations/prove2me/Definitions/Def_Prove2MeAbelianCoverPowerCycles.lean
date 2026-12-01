import Mathlib

namespace Prove2MeAbelianCoverPowerCycles

def baseEdges : Finset (Fin 5 × Fin 5) :=
  {(0,4),(4,1),(0,2),(0,3),(1,2),(1,3),(2,3)}

def BaseAdjacent (i j : Fin 5) : Prop :=
  i≠j ∧ ((i,j) ∈ baseEdges ∨ (j,i) ∈ baseEdges)

def AntisymmetricVoltage {A : Type*} [AddCommGroup A] (w : Fin 5 → Fin 5 → A) : Prop :=
  ∀ i j, w j i = -w i j

def cover {A : Type*} [AddCommGroup A] (w : Fin 5 → Fin 5 → A)
    (hw : AntisymmetricVoltage w) : SimpleGraph (Fin 5 × A) where
  Adj x y := BaseAdjacent x.1 y.1 ∧ y.2 = x.2+w x.1 y.1
  symm := ⟨by
    intro x y h
    refine ⟨⟨Ne.symm h.1.1,h.1.2.symm⟩,?_⟩
    rw [h.2,hw x.1 y.1]
    simp [add_assoc]⟩
  loopless := ⟨fun x h => h.1.1 rfl⟩

end Prove2MeAbelianCoverPowerCycles
