import Conjectures.FourierPairsSupported

/-! Restricting the input by fixing the answers on a subspace. -/

namespace FourierDim.Project
open Finset
noncomputable section

abbrev Input (G : Type) [AddCommGroup G] [Module (ZMod 2) G] :=
  G →ₗ[ZMod 2] ZMod 2

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

def sign (x : Input G) (a : G) : ℝ := if x a = 0 then 1 else -1

def twist (f : G → ℝ) (x : Input G) (a : G) := f a * sign x a

variable [Fintype G]

def eval (f : G → ℝ) (x : Input G) := ∑ a, f a * sign x a

def restrict (D : Submodule (ZMod 2) G) [DecidableEq (G ⧸ D)] (f : G → ℝ) (x : Input G) :
    (G ⧸ D) → ℝ := Pairs.push D.mkQ (twist f x)

end
end FourierDim.Project
