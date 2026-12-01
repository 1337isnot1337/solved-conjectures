import Mathlib

namespace Prove2MeRossiPermutohedron

open Polynomial
open scoped BigOperators

def descents {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin (n-1))).filter (fun i =>
    p ⟨i.val+1, by have hi := i.isLt; omega⟩ <
      p ⟨i.val, by have hi := i.isLt; omega⟩)).card

noncomputable def characteristic (n : ℕ) : Polynomial ℝ :=
  X^n - ∑ p : Equiv.Perm (Fin n), (X-1)^(descents p)*X^(n-1-descents p)

end Prove2MeRossiPermutohedron
