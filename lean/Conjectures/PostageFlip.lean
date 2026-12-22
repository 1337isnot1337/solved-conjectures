import Conjectures.PostageSort
import Conjectures.PostageMarks

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

open Signed

variable {l r : Place s} {C : Code h T (Digit T n)}

section
omit [Fintype T]

def head (x : Words s (Digit T n)) (v : Place s) := x v none

def flip (l r : Place s) (x : Words s (Digit T n)) : Words s (Digit T n) :=
  fun i => Signed.attach (head x (Equiv.swap l r i)) (fun t => x i (some t))

theorem flip_twice (l r : Place s) : Function.Involutive (flip (n:=n) l r) := by
  intro x
  funext v t
  cases t <;> simp [flip,Signed.attach,head]

theorem flip_left (x : Words s (Digit T n)) :
    head (flip l r x) l = head x r := by simp [flip,Signed.attach,head]

theorem flip_right (x : Words s (Digit T n)) :
    head (flip l r x) r = head x l := by simp [flip,Signed.attach,head]

theorem flip_same (x : Words s (Digit T n)) {v : Place s} (hl : v ≠ l) (hr : v ≠ r) :
    flip l r x v = x v := by
  funext t
  cases t <;> simp [flip,Signed.attach,head,Equiv.swap_apply_of_ne_of_ne hl hr]

def edit (l : Place s) (x : Words s (Digit T n)) (k : Fin n) : Words s (Digit T n) :=
  fun i => Signed.attach (if i = l then k else head x i) (fun t => x i (some t))

theorem restore (h : r ≠ l) {x y : Words s (Digit T n)} {i j : Fin n}
    (hx : head x l = head x r) (hy : head y l = head y r)
    (he : edit l x i = edit l y j) : x = y ∧ i = j := by
  have hh (v : Place s) (hv : v ≠ l) : head x v = head y v := by
    simpa [edit,Signed.attach,hv] using congrFun (congrFun he v) none
  constructor
  · funext v t
    cases t with
    | some t => exact congrFun (congrFun he v) (some t)
    | none =>
      by_cases hl : v = l
      · subst v
        exact hx.trans ((hh r h).trans hy.symm)
      exact hh v hl
  simpa [edit,Signed.attach] using congrFun (congrFun he l) none

end

def sorted (l r : Place s) (n : ℕ) :=
  univ.filter (fun x : Words s (Digit T n) => head x l ≤ head x r)

theorem sorted_bound (hn : 2 ≤ n) (h : r ≠ l) :
    4*(sorted l r n).card ≤ 3*Fintype.card (Words s (Digit T n)) :=
  sort_count (l:=fun x => head x l) (r:=fun x => head x r) hn (flip l r)
    (flip_twice l r) flip_left flip_right (edit l) (fun _ _ _ _ => restore h)

end
end Postage.Joint
