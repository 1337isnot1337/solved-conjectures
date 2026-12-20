import Conjectures.PathPairCapacity
import Mathlib.Data.Fintype.Pi

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

abbrev Word (q : Fin d → ℕ) := ∀ i, Fin (q i)

abbrev Port (q : Fin d → ℕ) (b : ℕ) := Word q × Fin b

def splice {q : Fin d → ℕ} (j : ℕ) (x y : Word q) : Word q :=
  fun k => if k.val < j then y k else x k

@[simp]
theorem splice_zero {q : Fin d → ℕ} (x y : Word q) :
    splice 0 x y = x := by
  funext k
  simp [splice]

@[simp]
theorem splice_end {q : Fin d → ℕ} (x y : Word q) :
    splice d x y = y := by
  funext k
  simp [splice, k.isLt]
end
end PathPair
