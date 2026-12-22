import Conjectures.CompoundTraceAssignUpdate

/-! Run one alternating search with a table of witness permutations.
A swap is applied to one stored permutation. The budget allows copying
that row and its inverse in full at each scan. -/

namespace CompoundTrace.AssignmentSolver
open Finset

variable {I : Type} [LinearOrder I] [Fintype I]

structure Round (I : Type) where
  state : State I
  work : ℕ

def explore (Q : I → I → ℚ) (s : State I) (n : ℕ) (r : I)
    (A : Finset I) (p : I → Equiv.Perm I) (fuel : ℕ) : Round I :=
  match fuel with
  | 0 => ⟨s,1⟩
  | fuel'+1 =>
    let t := scan Q s n A
    let w := t.work + 6 * Fintype.card I + 10
    match t.hit with
    | none => ⟨label s n A,w + labelWork s n A⟩
    | some (x,j) =>
      if j ∈ A then ⟨advance s r (p x),w⟩
      else
        let f := (Equiv.swap x j).trans (p x)
        if j ∈ s.S then
          let d := explore Q s n r (insert j A) (Function.update p j f) fuel'
          ⟨d.state,w+d.work⟩
        else ⟨advance s r f,w⟩

variable {Q : I → I → ℚ} {s : State I} {n : ℕ} {r : I}

theorem explore_eq (hq : ∀ i j, 0 ≤ Q i j) (hb : Bounded s n) (h : Valid Q s)
    (hu : r ∉ s.S) (A : Finset I) (p : I → Equiv.Perm I)
    (hf : Frontier Q s r A p) (fuel : ℕ) (enough : Fintype.card I < A.card + fuel) :
    (explore Q s n r A p fuel).state = (search h hu A p hf fuel enough).state := by
  induction fuel generalizing A p with
  | zero => have := card_le_univ A; omega
  | succ m ih =>
    rw [search,explore]
    dsimp only [Nat.casesAuxOn]
    rw [scan_eq hq hb]
    by_cases hR : (rows Q s A).Nonempty
    · have hx : (options Q s A ((rows Q s A).min' hR)).Nonempty :=
        (mem_filter.mp ((rows Q s A).min'_mem hR)).2
      unfold rows at hR hx ⊢
      simp only [least,dite_eq_left hR,Option.bind_some,dite_eq_left hx,Option.map_some]
      split
      · rfl
      split
      · apply ih
      · rfl
    unfold rows at hR ⊢
    simp only [least,dite_eq_right hR,Option.bind_none,label_eq hb]

def roundCost (m d n : ℕ) := scanCost m d n + 6*m + 10 + labelCost m n

theorem explore_work (hq : ∀ i j, 0 ≤ Q i j) (hb : Bounded s n)
    (r : I) (A : Finset I) (p : I → Equiv.Perm I) (fuel : ℕ) :
    (explore Q s n r A p fuel).work ≤ 1 + fuel * roundCost (Fintype.card I) (digits Q) n := by
  induction fuel generalizing A p with
  | zero => simp [explore]
  | succ m ih =>
    have hw := scan_work hq hb A
    rw [Nat.succ_mul m,explore]
    unfold roundCost at *
    dsimp only
    split
    · dsimp only
      rw [label_work hb]
      omega
    · rename_i x j h
      split
      · dsimp only
        omega
      split
      · dsimp only
        have := ih (insert j A) (Function.update p j ((Equiv.swap x j).trans (p x)))
        omega
      · dsimp only
        omega

end CompoundTrace.AssignmentSolver
