import Conjectures.CompoundTraceAssignFrontier

/-! Iterate the bit implementation and compare it to the solver trace.
The outer loop builds a table of at most m permutation pairs per update
and uses at most m frontier scans, where m is the matrix order. -/

namespace CompoundTrace.AssignmentSolver
open Finset RandomTape.Binary

variable {I : Type} [LinearOrder I] [Fintype I]

def free (s : State I) : Choice I :=
  pick fun i => ⟨!decide (i ∈ s.S),2⟩

theorem free_eq (s : State I) : (free s).hit = least (univ \ s.S) := by
  exact pick_eq (by intro i; simp)

theorem free_work (s : State I) : (free s).work ≤ pickCost (Fintype.card I) 2 :=
  pick_work fun _ => le_rfl

theorem root_eq {s : State I} {r : I} (hu : r ∉ s.S) (first : ∀ i, i ∉ s.S → r ≤ i) :
    (free s).hit = some r := by
  have hr : r ∈ univ \ s.S := mem_sdiff.mpr ⟨mem_univ _,hu⟩
  have h : (univ \ s.S).Nonempty := ⟨r,hr⟩
  rw [free_eq,least,dite_eq_left h]
  exact congrArg some (le_antisymm (min'_le _ _ hr)
    (first _ (mem_sdiff.mp (min'_mem _ h)).2))

def setup (m : ℕ) := 2*m*m+3*m+4

structure Answer (I : Type) where
  perm : Equiv.Perm I
  work : ℕ

def drive (Q : I → I → ℚ) (s : State I) (fuel : ℕ) : Answer I :=
  match fuel with
  | 0 => ⟨s.e,1⟩
  | a+1 =>
    let m := Fintype.card I
    let u := free s
    match u.hit with
    | none => ⟨s.e,u.work+1⟩
    | some r =>
      let t := explore Q s (2*m) r {r} (fun _ => s.e) m
      let d := drive Q t.state a
      ⟨d.perm,u.work+1+setup m+t.work+d.work⟩

def outerCost (m d : ℕ) := pickCost m 2 + 1 + setup m + (1+m*roundCost m d (2*m))

theorem drive_spec {Q : I → I → ℚ} (hq : ∀ i j, 0 ≤ Q i j)
    {s : State I} {e : Equiv.Perm I} {u c : ℕ} (ht : Trace Q s e u c)
    (fuel : ℕ) (hu : u ≤ fuel) :
    (drive Q s fuel).perm = e ∧
      (drive Q s fuel).work ≤ 1+fuel*outerCost (Fintype.card I) (digits Q) := by
  induction ht generalizing fuel with
  | @done s b full =>
    cases fuel with
    | zero => simp [drive]
    | succ m =>
      have hw := free_work s
      rw [Nat.succ_mul m]
      simp only [drive,free_eq,least,dite_eq_right full,outerCost]
      exact ⟨trivial,by omega⟩
  | @next s e u c r hb h hr hmin more ih =>
    cases fuel with
    | zero => omega
    | succ m =>
      have he : (explore Q s (2*Fintype.card I) r {r} (fun _ => s.e)
          (Fintype.card I)).state = (step h hr).state := by
        unfold step
        exact explore_eq hq hb h hr _ _ _ _ _
      obtain ⟨hp,hc⟩ := ih m (by omega)
      have hf := free_work s
      have hx := explore_work hq hb r {r} (fun _ => s.e) (Fintype.card I)
      rw [Nat.succ_mul m]
      simp only [drive,root_eq hr hmin,he,hp,true_and]
      unfold outerCost at hc ⊢
      omega

theorem drive_solve {Q : I → I → ℚ} (hq : ∀ i j, 0 ≤ Q i j) :
    let a := drive Q (initial I) (2*Fintype.card I)
    a.perm = (solve Q).e ∧
      a.work ≤ 1+2*Fintype.card I*outerCost (Fintype.card I) (digits Q) :=
  drive_spec hq (solve_trace Q) _ (solve Q).updates_le

end CompoundTrace.AssignmentSolver
