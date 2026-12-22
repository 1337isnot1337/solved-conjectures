import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace Erdos1032.Table
open Function
open scoped Classical
noncomputable section

variable {Choice Digit : Type}

abbrev Copy := Fin 4
abbrev Ctl (Choice Digit : Type) := Copy × Digit × (Copy → Fin 3) × (Choice → Bool → Fin 3)
abbrev State (Choice Digit : Type) := Copy × Choice × (Digit → Bool)

def eval (x : Ctl Choice Digit) (s : State Choice Digit) : Fin 3 :=
  if x.1 = s.1 then x.2.2.2 s.2.1 (s.2.2 x.2.1) else x.2.2.1 s.1

def Edge (x y : Ctl Choice Digit) : Prop := ∀ s, eval x s ≠ eval y s

theorem Edge.symm {x y : Ctl Choice Digit} (h : Edge x y) : Edge y x :=
  fun s => (h s).symm

theorem Edge.ne {x y : Ctl Choice Digit} [Nonempty Choice] (h : Edge x y) : x ≠ y := by
  obtain ⟨a⟩ := ‹Nonempty Choice›
  exact fun e => h (0,a,fun _ => false) (congrArg (fun z => eval z _) e)

end
end Erdos1032.Table
