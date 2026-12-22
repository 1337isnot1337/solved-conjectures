import Conjectures.Erdos1032Batch
import Conjectures.Erdos1032TableRoles

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table
abbrev Core (H : ℕ) := Copy × Pad × Fin H
abbrev Panel (H R m : ℕ) := Copy × Box × Fin H × Fin R × Fin m

structure Width (H m : ℕ) where
  size : Core H → ℕ
  positive : ∀ i, 0 < size i
  half : ∀ i, m ≤ 2 * size i
  le : ∀ i, size i ≤ m

abbrev Flex {H m : ℕ} (w : Width H m) := Σ i : Core H, Fin (w.size i)

abbrev Vertex (k R : ℕ) {H m : ℕ} (w : Width H m) :=
  Lamp k ⊕ (Panel H R m ⊕ Panel H R m) ⊕ (Flex w ⊕ (Core H × Fin m))

variable {k H R m : ℕ}

def Width.fold (w : Width H m) (a : Core H) (x : Fin m) : Fin (w.size a) :=
  if h : x.val < w.size a then ⟨x.val,h⟩ else ⟨0,w.positive a⟩

theorem Width.onto (w : Width H m) (a : Core H) : Surjective (w.fold a) := by
  intro i
  exact ⟨⟨i.val,lt_of_lt_of_le i.isLt (w.le a)⟩,by simp [fold,i.isLt]⟩

namespace Vertex
variable {w : Width H m}

def lamp (x : Lamp k) : Vertex k R w := .inl x
def left (i : Copy) (b : Box) (r : Fin H) (c : Fin R) (x : Fin m) : Vertex k R w :=
  .inr (.inl (.inl (i,b,r,c,x)))
def right (i : Copy) (b : Box) (r : Fin H) (c : Fin R) (x : Fin m) : Vertex k R w :=
  .inr (.inl (.inr (i,b,r,c,x)))
def small (a : Core H) (x : Fin (w.size a)) : Vertex k R w := .inr (.inr (.inl ⟨a,x⟩))
def fixed (a : Core H) (x : Fin m) : Vertex k R w := .inr (.inr (.inr (a,x)))

inductive Mark (w : Width H m) (t : Slots (Digit k) H) : Vertex k R w → Vertex k R w → Prop
  | box (i b r c x y) : Mark w t (left i b r c x) (right i b r c y)
  | pad (a x y) : Mark w t (small a x) (fixed a y)
  | extra (i p r y) : Mark w t (lamp (t.atSlot i p r)) (fixed (i,p,r) y)

end Vertex

end
end Erdos1032
