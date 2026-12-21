import Conjectures.Erdos1032Palette

namespace Erdos1032.Table
open Function
open scoped Classical
noncomputable section

structure Slots (D : Type) (H : ℕ) where
  atSlot : Copy → Pad → Fin H → Ctl Mode D
  owner : ∀ i p b, (atSlot i p b).1 = i
  target : ∀ i p b (s : State Mode D), i - s.1 = 1 → eval (atSlot i p b) s = p.1
  idle : ∀ i p b (s : State Mode D), i - s.1 = 2 → eval (atSlot i p b) s = p.2.1
  prev : ∀ i p b (s : State Mode D), i - s.1 = 3 → eval (atSlot i p b) s = p.2.2
  all : ∀ x, ∃ p b, atSlot x.1 p b = x

variable {D : Type}

def triple (x : Ctl Mode D) : Pad :=
  (x.2.2.1 (x.1 - 1), x.2.2.1 (x.1 - 2), x.2.2.1 (x.1 - 3))

def filler (d : D) (i : Copy) (p : Pad) : Ctl Mode D :=
  (i,d,fun j => if i - j = 1 then p.1 else if i - j = 2 then p.2.1 else p.2.2,fun _ _ => 0)

theorem filler_triple (d : D) (i : Copy) (p : Pad) : triple (filler d i p) = p := by
  have sub (a b : Copy) : a - (a-b) = b := by decide +revert
  simp [triple,filler,sub]

theorem role_eval (x : Ctl Mode D) (s : State Mode D) {j : Copy}
    (ne : j ≠ 0) (role : x.1 - s.1 = j) : eval x s = x.2.2.1 (x.1 - j) := by
  have a (u v : Copy) : u - (u-v) = v := by decide +revert
  have b (u : Copy) : u-u = 0 := by decide +revert
  have h : x.1 ≠ s.1 := fun e => ne (role.symm.trans (by rw [e,b]))
  rw [eval,ite_eq_right h,← role,a]

end
end Erdos1032.Table
