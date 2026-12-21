import Conjectures.CompoundTraceAssignmentSolver

/-! Bounds on every dual label encountered during the assignment search. -/

namespace CompoundTrace.AssignmentSolver
open Finset

variable {I : Type} [LinearOrder I] [Fintype I] {Q : I → I → ℚ}
  {s : State I} {n : ℕ} {r : I}

def Bounded (s : State I) (n : ℕ) : Prop :=
  ∀ i, 0 ≤ s.u i ∧ s.u i ≤ n ∧ -(n:ℤ) ≤ s.v i ∧ s.v i ≤ 0

omit [Fintype I] in
private theorem next_labels (hb : Bounded s n) (f : Equiv.Perm I) (r : I) :
    Bounded (advance s r f) (n+1) := by
  intro i
  have := hb i
  dsimp only [advance]
  omega

omit [Fintype I] in
private theorem bump_labels (hb : Bounded s n) (A : Finset I) :
    Bounded (bump s A) (n+1) := by
  intro i
  have := hb i
  dsimp only [bump]
  split_ifs <;> omega

theorem search_labels (h : Valid Q s) (hu : r ∉ s.S) (A : Finset I) (p : I → Equiv.Perm I)
    (hf : Frontier Q s r A p) (fuel : ℕ) (enough : Fintype.card I < A.card + fuel)
    (hb : Bounded s n) : Bounded (search h hu A p hf fuel enough).state (n+1) := by
  induction fuel generalizing A p with
  | zero => have := card_le_univ A; omega
  | succ m ih =>
    rw [search]
    dsimp only [Nat.casesAuxOn]
    split
    · split
      · exact next_labels hb _ _
      split
      · exact ih _ _ _ _
      · exact next_labels hb _ _
    exact bump_labels hb _

theorem step_labels (h : Valid Q s) (hu : r ∉ s.S) (hb : Bounded s n) :
    Bounded (step h hu).state (n+1) := by
  unfold step
  exact search_labels h hu _ _ _ _ _ hb

/-- The matching, number of updates and number of scans along a run in
which every label lies between minus twice the order and twice the order. -/
inductive Trace (Q : I → I → ℚ) : State I → Equiv.Perm I → ℕ → ℕ → Prop where
  | done {s : State I} (b : Bounded s (2*Fintype.card I)) (full : ¬ (univ \ s.S).Nonempty) :
      Trace Q s s.e 0 0
  | next {s : State I} {e : Equiv.Perm I} {u c : ℕ} {r : I} (b : Bounded s (2*Fintype.card I))
      (h : Valid Q s) (hu : r ∉ s.S)
      (first : ∀ i, i ∉ s.S → r ≤ i)
      (more : Trace Q (step h hu).state e u c) :
      Trace Q s e (u+1) (c + (step h hu).scans)

omit [LinearOrder I] [Fintype I] in
theorem Bounded.mono {a b : ℕ} (h : Bounded s a) (h' : a ≤ b) : Bounded s b := by
  intro i
  have := h i
  omega

theorem run_trace (h : Valid Q s) (fuel : ℕ) (enough : 2 * (Fintype.card I:ℤ) ≤ rank s + fuel)
    (hb : Bounded s n) (size : n + fuel ≤ 2 * Fintype.card I) :
    Trace Q s (run h fuel enough).e (run h fuel enough).updates (run h fuel enough).scans := by
  induction fuel generalizing s n with
  | zero =>
    rw [run]
    split
    · rename_i hU
      obtain ⟨i,hi⟩ := hU
      have hlt : s.S.card < Fintype.card I := by
        rw [← card_univ]
        exact card_lt_card ⟨subset_univ _,fun j => (mem_sdiff.mp hi).2 (j (mem_univ i))⟩
      have := ceiling h
      omega
    exact .done (hb.mono (by omega)) ‹_›
  | succ m ih =>
    rw [run]
    split
    · dsimp only [Nat.casesAuxOn]
      apply Trace.next (hb.mono (by omega)) h
      · intro i hi
        apply min'_le
        exact mem_sdiff.mpr ⟨mem_univ _,hi⟩
      · apply ih _ _ (step_labels _ _ hb)
        omega
    exact .done (hb.mono (by omega)) ‹_›

def initial (I : Type) : State I := ⟨Equiv.refl I,∅,fun _ => 0,fun _ => 0⟩

theorem solve_trace (Q : I → I → ℚ) :
    Trace Q (initial I) (solve Q).e (solve Q).updates (solve Q).scans := by
  unfold solve
  apply run_trace (n := 0)
  · intro i
    simp [initial]
  · omega

end CompoundTrace.AssignmentSolver
