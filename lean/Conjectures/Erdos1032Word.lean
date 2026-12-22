import Conjectures.Erdos1032Palette
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Powerset

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table
abbrev Word (k : ℕ) := Fin k → Bool
abbrev Digit (k : ℕ) := Bool × Fin k
abbrev World (k : ℕ) := State Mode (Digit k)
abbrev Lamp (k : ℕ) := Ctl Mode (Digit k)

variable {k H R m : ℕ}

/-- A word names one position in a row. Copying designated digits from
another word replaces its row while preserving the within-row address. -/
structure Address (k H R m : ℕ) where
  read : Word k ≃ Fin H × Fin m
  col : Fin H → Fin R
  onto : Surjective col
  rowBit : Fin k → Bool
  sync : ∀ x y : Word k, read (fun i => if rowBit i then x i else y i) =
    ((read x).1,(read y).2)

namespace Address
variable (a : Address k H R m)

def tap (f : Family) (i : Fin k) : Digit k :=
  match f.1 with
  | .inl _ => (f.2,i)
  | .inr _ => (if a.rowBit i then false else f.2,i)

def word (s : World k) (f : Family) : Word k := fun i => s.2.2 (a.tap f i)

def left (s : World k) := a.read (fun i => s.2.2 (false,i))
def right (s : World k) := a.read (fun i => s.2.2 (true,i))

theorem boxL (s : World k) (b : Box) :
    a.read (a.word s (.inl b,false)) = a.left s := rfl

theorem boxR (s : World k) (b : Box) :
    a.read (a.word s (.inl b,true)) = a.right s := rfl

theorem padL (s : World k) (p : Pad) :
    a.read (a.word s (.inr p,false)) = a.left s := by
  unfold left
  congr 1
  funext i
  simp [word,tap]

theorem padR (s : World k) (p : Pad) :
    a.read (a.word s (.inr p,true)) = ((a.left s).1,(a.right s).2) := by
  rw [← show a.read (fun i => if a.rowBit i then s.2.2 (false,i) else s.2.2 (true,i)) =
    ((a.left s).1,(a.right s).2) from a.sync _ _]
  congr 1
  funext i
  simp only [word,tap]
  split <;> rfl

theorem pick (i : Copy) (u : Mode) (x y : Fin H × Fin m) :
    ∃ s : World k, s.1 = i ∧ s.2.1 = u ∧ a.left s = x ∧ a.right s = y := by
  refine ⟨(i,u,fun j => if j.1 then a.read.symm y j.2 else a.read.symm x j.2),rfl,rfl,?_,?_⟩
  · simp [left]
  simp [right]

end Address

end
end Erdos1032
