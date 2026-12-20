import Conjectures.PathPairSeparated

/-! Index the two halves of an even vertex set and pair them across
the complement of the balls. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d n : ℕ}

theorem distant (he : Fintype.card V = n+n) (hd : 2 ≤ d)
    (cap : G.maxDegree ≤ d) (large : 4*d^d ≤ n) :
    ∃ x y : Fin n → V, Function.Injective (Sum.elim x y) ∧
      ∀ i, y i ∉ ball G d (x i) := by
  let e : (Fin n ⊕ Fin n) ≃ V := Fintype.equivOfCardEq (by simp [he])
  let x (i : Fin n) := e (.inl i)
  let y (i : Fin n) := e (.inr i)
  have ix : Function.Injective x := fun _ _ h => Sum.inl.inj (e.injective h)
  have iy : Function.Injective y := fun _ _ h => Sum.inr.inj (e.injective h)
  obtain ⟨f,inj,far⟩ := separated ix iy hd cap (by simpa using large)
  refine ⟨x,y ∘ f,?_,far⟩
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl (ix eq)
  · have bad : (Sum.inl i : Fin n ⊕ Fin n) = .inr (f j) := e.injective eq
    cases bad
  · have bad : (Sum.inr (f i) : Fin n ⊕ Fin n) = .inl j := e.injective eq
    cases bad
  · exact congrArg Sum.inr (inj (iy eq))

end
end PathPair
