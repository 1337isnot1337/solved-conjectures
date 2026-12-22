import Conjectures.Erdos1032TableControls
import Conjectures.Erdos1032TableNormalize

namespace Erdos1032.Table
open Function
open scoped Classical
noncomputable section

variable {Choice Digit : Type}

abbrev Slot (Choice : Type) := Copy × Choice × Bool

def read (c : Choice) (i : Copy) (d : Digit) (s : State Choice Digit) : Slot Choice :=
  if i = s.1 then (s.1,s.2.1,s.2.2 d) else (s.1,c,false)

def program (c : Choice) (i : Copy) (d : Digit) (v : Slot Choice → Fin 3) :
    Ctl Choice Digit :=
  (i,d,(fun j => v (j,c,false)),fun b z => v (i,b,z))

theorem program_eval (c : Choice) (i : Copy) (d : Digit) (v : Slot Choice → Fin 3)
    (s : State Choice Digit) :
    eval (program c i d v) s = v (read c i d s) := by
  by_cases h : i = s.1 <;> simp [eval,program,read,h]

variable {f : Ctl Choice Digit → Fin 3} {c : Choice} {i : Copy} {d : Digit}

def Knows (f : Ctl Choice Digit → Fin 3) (c : Choice) (i : Copy) (d : Digit)
    (σ : Equiv.Perm (Fin 3)) (u : Slot Choice) : Prop :=
  ∀ v, f (program c i d v) = σ (v u)

theorem local_rule [Fintype Choice] (p : ∀ x y, Edge x y → f x ≠ f y)
    (c : Choice) (i : Copy) (d : Digit) :
    ∃ σ u, Knows f c i d σ u := by
  have _ : Nonempty Choice := ⟨c⟩
  refine normalize (fun v => f (program c i d v)) ?_
  intro v w h
  exact p _ _ (fun s => by rw [program_eval,program_eval]; exact h _)

theorem Knows.apply {σ : Equiv.Perm (Fin 3)} {u : Slot Choice}
    (a : Knows f c i d σ u) (p : ∀ x y, Edge x y → f x ≠ f y)
    (x : Ctl Choice Digit) (v : Slot Choice → Fin 3)
    (e : ∀ s, eval x s = v (read c i d s)) :
    f x = σ (v u) := by
  let b := σ.symm (f x)
  have h : f x = σ b := (σ.apply_symm_apply _).symm
  obtain ⟨k,hk⟩ := different b
  let w (y : Slot Choice) : Fin 3 := if v y = b then k else b
  have neq (y) : v y ≠ w y := by
    by_cases z : v y = b <;> simp [w,z,hk.symm]
  have adj : Edge x (program c i d w) := by
    intro s
    rw [e,program_eval]
    exact neq _
  by_cases z : v u = b
  · rw [z,h]
  have m : w u = b := ite_eq_right z
  exact False.elim (p _ _ adj (h.trans ((congrArg σ m.symm).trans (a w).symm)))

end
end Erdos1032.Table
