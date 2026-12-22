import Conjectures.CompoundTraceAssignFlags

/-! A linear scan for the first successful index. The control flow may
stop early. We charge for one indexed test and one branch per visit. -/

namespace CompoundTrace.AssignmentSolver
open Finset RandomTape.Binary

variable {I : Type}

structure Choice (I : Type) where
  hit : Option I
  work : ℕ

def first (f : I → Test) : List I → Choice I
  | [] => ⟨none,1⟩
  | x :: xs =>
    let a := f x
    if a.yes then ⟨some x,a.work+2⟩
    else
      let t := first f xs
      ⟨t.hit,a.work+1+t.work⟩

variable {f : I → Test} {p : ℕ}

theorem first_work (hp : ∀ i, (f i).work ≤ p) (xs : List I) :
    (first f xs).work ≤ 1 + xs.length * (p+1) := by
  induction xs with
  | nil => simp [first]
  | cons i xs ih =>
    have := hp i
    simp only [first,List.length_cons,Nat.succ_mul]
    split <;> dsimp only <;> omega

theorem first_none (xs : List I) :
    (first f xs).hit = none ↔ ∀ i ∈ xs, (f i).yes = false := by
  induction xs with
  | nil => simp [first]
  | cons i xs ih =>
    cases h : (f i).yes <;> simp [h,first,ih]

variable [LinearOrder I]

private theorem first_some {xs : List I} (h : xs.Pairwise (· ≤ ·)) {x : I}
    (ha : (first f xs).hit = some x) :
    x ∈ xs ∧ (f x).yes = true ∧ ∀ y ∈ xs, (f y).yes = true → x ≤ y := by
  induction xs with
  | nil => simp [first] at ha
  | cons i xs ih =>
    obtain ⟨hi,h'⟩ := List.pairwise_cons.mp h
    cases he : (f i).yes with
    | true =>
      simp [first,he] at ha
      subst x
      refine ⟨List.mem_cons_self,he,?_⟩
      intro y hy _
      exact (List.mem_cons.mp hy).elim (fun e => e.ge) (hi y)
    | false =>
      simp [first,he] at ha
      obtain ⟨hx,hfx,hmin⟩ := ih h' ha
      refine ⟨List.mem_cons_of_mem _ hx,hfx,?_⟩
      intro y hy hf
      exact hmin y ((List.mem_cons.mp hy).resolve_left (by rintro rfl; simp [he] at hf)) hf

def least (s : Finset I) : Option I :=
  if h : s.Nonempty then some (s.min' h) else none

theorem least_some (s : Finset I) : (least s).isSome = true ↔ s.Nonempty := by
  unfold least
  split <;> simp_all

variable [Fintype I]

def pick (f : I → Test) := first f (indices I)

theorem pick_work (hp : ∀ i, (f i).work ≤ p) :
    (pick f).work ≤ 1 + Fintype.card I * (p+1) := by
  simpa only [pick,indices_length] using first_work hp (indices I)

theorem pick_eq {s : Finset I} (hf : ∀ i, (f i).yes = true ↔ i ∈ s) :
    (pick f).hit = least s := by
  have hall (i : I) : i ∈ indices I := by simp [indices]
  have ho : (indices I).Pairwise (· ≤ ·) := by
    exact Finset.pairwise_sort _ _
  unfold pick
  cases h : (first f (indices I)).hit with
  | none =>
    have hn : ¬ s.Nonempty := by
      rintro ⟨x,hx⟩
      have hy := first_none _ |>.mp h x (hall x)
      rw [(hf x).mpr hx] at hy
      contradiction
    simp [least,hn]
  | some x =>
    obtain ⟨_,hx,hm⟩ := first_some ho h
    have hx' := (hf x).mp hx
    have hs : s.Nonempty := ⟨x,hx'⟩
    rw [least,dite_eq_left hs]
    exact congrArg some (le_antisymm
      (hm _ (hall _) ((hf _).mpr (s.min'_mem hs))) (s.min'_le _ hx'))

end CompoundTrace.AssignmentSolver
