import Mathlib

namespace Prove2MeBrownMol

noncomputable def subtreePolynomial {V : Type} [Fintype V] (G : SimpleGraph V) :
    Polynomial ℂ := by
  classical
  let subtrees : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter
    (fun S => S.Nonempty ∧ (G.induce (S : Set V)).Connected)
  exact ∑ S ∈ subtrees, Polynomial.X ^ (Finset.card S)

end Prove2MeBrownMol
