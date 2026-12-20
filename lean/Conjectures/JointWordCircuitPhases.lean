import Conjectures.JointWordSameRoot
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
Use signed letters of cyclically reduced blocks as circuit names. A phase
records a block and a position. Its successor stays in the same block,
including across the last edge of a one-letter block.
-/

namespace FerayNonpower.Joint.BlockCircuit

open Equiv FreeGroup
open scoped Classical
noncomputable section

variable {α J : Type} (b : J → List (α × Bool))

abbrev Phase := Σ j, Fin (b j).length

def len (p : Phase b) : ℕ := (b p.1).length

def step : Perm (Phase b) := Equiv.sigmaCongrRight fun j => finRotate (b j).length

def letter (p : Phase b) := (b p.1)[p.2.val]

theorem rotate_val {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  let : NeZero n := ⟨(Fin.pos i).ne'⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

theorem step_pow (j : J) (i : Fin (b j).length) (k : ℕ) :
    (step b ^ k) ⟨j,i⟩ =
      ⟨j,⟨(i.val + k) % (b j).length, Nat.mod_lt _ (Fin.pos i)⟩⟩ := by
  induction k with
  | zero =>
    rw [pow_zero, Perm.one_apply]
    exact congrArg (Sigma.mk j) (Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]))
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, step, Equiv.sigmaCongrRight_apply]
    exact congrArg (Sigma.mk j) (Fin.ext (by simp only [rotate_val, Nat.mod_add_mod, Nat.add_assoc]))

theorem not_inverse {x y : α × Bool} (h : x.1 = y.1 → x.2 = y.2) :
    y ≠ (x.1, !x.2) := by
  rintro rfl
  have he : x.2 = !x.2 := h rfl
  cases hb : x.2 <;> simp [hb] at he

theorem no_cancel {l : List (α × Bool)} (hr : IsCyclicallyReduced l) (i : Fin l.length) :
    l[(finRotate _ i).val] ≠ (l[i.val].1, !l[i.val].2) := by
  apply not_inverse
  by_cases hi : i.val + 1 < l.length
  · have hk : (finRotate _ i).val = i.val + 1 := by rw [rotate_val, Nat.mod_eq_of_lt hi]
    simpa only [hk] using List.IsChain.getElem hr.isReduced i.val hi
  have he : i.val + 1 = l.length := by omega
  have hlast : l[i.val] ∈ l.getLast? := by
    rw [Option.mem_def, List.getLast?_eq_getElem?, show l.length - 1 = i.val by omega,
      List.getElem?_eq_getElem i.isLt]
  have hfirst : l[(finRotate _ i).val] ∈ l.head? := by
    have hk : (finRotate _ i).val = 0 := by rw [rotate_val, he, Nat.mod_self]
    rw [Option.mem_def, List.head?_eq_getElem?, ← hk, List.getElem?_eq_getElem (finRotate _ i).isLt]
  exact hr.2 _ hlast _ hfirst

variable (hp : ∀ j, 0 < (b j).length) (hr : ∀ j, IsCyclicallyReduced (b j))

def start : J ↪ Phase b where
  toFun j := ⟨j,⟨0,hp j⟩⟩
  inj' _ _ h := congrArg Sigma.fst h

def circuit : Circuits (Phase b) (α × Bool) where
  next := step b
  name := letter b
  flip a := (a.1, !a.2)
  invol a := by simp
  reduced := by
    intro p
    obtain ⟨⟨j,i⟩, rfl⟩ := (step b).surjective p
    rw [Equiv.symm_apply_apply]
    exact no_cancel (hr j) i

theorem oriented (a : α × Bool) : ((circuit b hr).flip a).2 = !a.2 := rfl

theorem from_start (j : J) (i : Fin (b j).length) :
    ((circuit b hr).next ^ i.val) (start b hp j) = ⟨j,i⟩ := by
  change (step b ^ i.val) ⟨j,⟨0,hp j⟩⟩ = _
  rw [step_pow]
  exact congrArg (Sigma.mk j) (Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]))

def starts : (circuit b hr).Starts where
  base p := start b hp p.1
  inside := by
    rintro ⟨j,i⟩
    have h := Perm.SameCycle.rfl.pow_right (f := (circuit b hr).next) (x := start b hp j) (n := i.val)
    rw [from_start b hp hr j i] at h
    exact h
  fixed _ := rfl

theorem at_start (j : J) : (starts b hp hr).base (start b hp j) = start b hp j := rfl

theorem read_start (j : J) (k : ℕ) (hk : k < (b j).length) :
    (circuit b hr).forward (start b hp j) k = (b j)[k] := by
  rw [Circuits.forward, from_start b hp hr j ⟨k,hk⟩]
  rfl

end
end FerayNonpower.Joint.BlockCircuit
