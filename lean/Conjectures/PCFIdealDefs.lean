import Conjectures.PCFPickSwap

/-! A vertex is assigned a group, and all vertices of a group
share a palette with at least as many symbols as members. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

structure System (V D : Type) where
  group : V → Finset V
  colors : V → Finset D
  member : ∀ v, v ∈ group v
  same : ∀ {u v}, u ∈ group v → group u = group v ∧ colors u = colors v
  size : ∀ v, (group v).card ≤ (colors v).card

def System.remaining (M : System V D) (f : V → Option D) (v : V) : Finset D :=
  (M.colors v).filter fun c => ∀ y ∈ M.group v, f y ≠ some c

structure System.Valid (M : System V D) (f : V → Option D) : Prop where
  listed : ∀ v c, f v = some c → c ∈ M.colors v
  inj : ∀ v, ∀ y ∈ M.group v, ∀ c, f v = some c → f y = some c → y = v

variable {M : System V D} {x y v : V} {c d : D} {f : V → Option D}

omit [DecidableEq V] [DecidableEq D] in
theorem System.symm (h : y ∈ M.group x) : x ∈ M.group y :=
  (M.same h).1.symm ▸ M.member x

omit [DecidableEq V] [DecidableEq D] in
theorem System.together (h : y ∈ M.group x) : y ∈ M.group v ↔ x ∈ M.group v := by
  rw [show y ∈ M.group v ↔ v ∈ M.group y from ⟨System.symm,System.symm⟩,
    (M.same h).1]
  exact ⟨System.symm,System.symm⟩

omit [DecidableEq V] in
theorem System.mem_remaining : c ∈ M.remaining f v ↔
    c ∈ M.colors v ∧ ∀ y ∈ M.group v, f y ≠ some c := mem_filter

variable [Fintype D]

def System.insert (M : System V D) (ω : V → Equiv.Perm D) (f : V → Option D) (v : V) :=
  Function.update f v (pick (M.remaining f v) (ω v))

def System.ideal (M : System V D) (l : List V) (ω : V → Equiv.Perm D) :=
  l.foldl (M.insert ω) (fun _ => none)

end
end PCF
