import Conjectures.Erdos1032Defs
import Conjectures.Erdos1032TableControls
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

/-- A target palette. The second coordinate exchanges the default sides. -/
abbrev Tint := Hue × Bool
abbrev Box := Tint × Hue × Hue × Hue
abbrev Pad := Hue × Hue × Hue
abbrev Kind := Box ⊕ Pad
abbrev Mode := Kind ⊕ Pad
abbrev Family := Kind × Bool

def Tint.base (t : Tint) (r : Bool) : Hue := if t.2 = r then t.1+1 else t.1
def Tint.alt (t : Tint) : Hue := t.1+2

theorem Tint.sep (t : Tint) (r : Bool) : t.base r ≠ t.base (!r) := by decide +revert

theorem Tint.away (t : Tint) (r : Bool) : t.base r ≠ t.alt := by decide +revert

theorem Tint.third (t : Tint) (r : Bool) (x : Hue)
    (a : x ≠ t.base r) (b : x ≠ t.base (!r)) : x = t.alt := by decide +revert

def Kind.tint : Kind → Tint
  | .inl b => b.1
  | .inr p => (p.1,true)

def Kind.idle : Kind → Hue
  | .inl b => b.2.1
  | .inr p => p.2.1

def Kind.prev : Kind → Hue
  | .inl b => b.2.2.1
  | .inr p => p.2.2

def Mode.dest : Mode → Kind
  | .inl k => k
  | .inr p => .inr p

def Mode.special : Mode → Bool
  | .inl _ => false
  | .inr _ => true

def Family.z (f : Family) := f.1.tint.base f.2
def Family.w (f : Family) := f.1.tint.base (!f.2)
def Family.c (f : Family) := f.1.tint.alt

/-- Color at the intermediate destination of an output in target role. -/
def Family.v (f : Family) := f.1.idle + if f.2 then (1 : Hue) else 0

/-- Color of each output when its destination plays the preceding role. -/
def Family.i (f : Family) : Hue :=
  match f.1 with
  | .inl b => b.2.2.1 + if f.2 then 1 else 0
  | .inr p => p.2.2+2

/-- The forbidden color of an output in the preceding role. -/
def Family.p (f : Family) : Hue :=
  match f.1 with
  | .inl b => b.2.2.2 + if f.2 then 1 else 0
  | .inr _ => 1

def Family.second (f : Family) (a : Mode) :=
  if a.special ∧ a.dest = f.1 ∧ f.2 then f.c else f.w

theorem Family.zw (f : Family) : f.z ≠ f.w := Tint.sep _ _
theorem Family.zc (f : Family) : f.z ≠ f.c := Tint.away _ _
theorem Family.wc (f : Family) : f.w ≠ f.c := Tint.away _ _
theorem Family.zsecond (f : Family) (a : Mode) : f.z ≠ f.second a := by
  unfold second
  split
  · exact f.zc
  exact f.zw

end
end Erdos1032
