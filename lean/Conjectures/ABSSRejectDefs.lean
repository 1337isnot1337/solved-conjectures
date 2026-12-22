import Conjectures.ABSSLaw

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type}

def rejected (P : V → V → ℝ) (L : Cell V → Cell V → Prop) (a : Cell V)
    (ω : V → Option V) : Prop :=
  picked P a (ω a.1) ∧ ∃ c, c.1 ≠ a.1 ∧ L a c ∧ picked P c (ω c.1)

def rejects (P : V → V → ℝ) (L : Cell V → Cell V → Prop) (U : Finset (Cell V))
    (ω : V → Option V) := U.filter fun a => rejected P L a ω

end
end ABSS
