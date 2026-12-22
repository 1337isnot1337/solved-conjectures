import Mathlib.Data.Fintype.EquivFin

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

abbrev Hue := Fin 3

/-- Edges outside the complete bipartite blocks can include every pair
whose colors differ in every proposed witness. -/
def Respects {V S : Type} (f : S → V → Hue) (g : V → Hue) :=
  ∀ x y, (∀ s, f s x ≠ f s y) → g x ≠ g y

structure Certificate {V S : Type} (f : S → V → Hue) (M : V → V → Prop) (m : ℕ) : Prop where
  distinct : ∀ x y, M x y → x ≠ y
  forced : ∀ g, Respects f g → ∃ x y, M x y ∧ g x = g y
  move : ∀ x y, M x y → ∃ s, ∀ u v, M u v → f s u = f s v → u = x ∧ v = y
  thick : ∀ x, ∃ U : Finset V, m ≤ 2*U.card ∧ ∀ y ∈ U, M x y ∨ M y x

variable {V S : Type} {f : S → V → Hue} {g : V → Hue}

theorem Respects.permute (a : Respects f g) (σ : Equiv.Perm Hue) :
    Respects f (fun x => σ (g x)) :=
  fun x y h e => a x y h (σ.injective e)

end
end Erdos1032
