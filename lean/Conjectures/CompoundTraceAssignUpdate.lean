import Conjectures.CompoundTraceAssignScan

/-! A label update uses two binary increments per index, each with
a one-bit carry input. The negative labels are stored by magnitude. -/

namespace CompoundTrace.AssignmentSolver
open Finset RandomTape.Binary RandomTape.Encoding

variable {I : Type} [LinearOrder I] {s : State I} {n : ℕ}

def mark (n : ℕ) (x : ℤ) (f : Bool) : Node :=
  inc (word (n+1) x.toNat).bits f

theorem mark_eq {x : ℤ} (hx : 0 ≤ x) (hu : x ≤ n) (f : Bool) :
    (readWord (mark n x f).bits : ℤ) = x + if f then 1 else 0 := by
  have hd : digit f ≤ 1 := by unfold digit; split <;> decide
  have hl : n+1 < 2^(n+1) := Nat.lt_two_pow_self
  have hw : x.toNat + digit f < 2^(n+1) := by omega
  unfold mark
  rw [inc_word hw,read_word hw]
  cases f <;> simp [digit,hx]

theorem mark_work {x : ℤ} (hu : x ≤ n) (f : Bool) :
    (mark n x f).work = 6*(n+1) := by
  have hd : digit f ≤ 1 := by unfold digit; split <;> decide
  have hl : n+1 < 2^(n+1) := Nat.lt_two_pow_self
  unfold mark
  rw [inc_word (by omega)]

def label (s : State I) (n : ℕ) (A : Finset I) : State I :=
  {s with
   u := fun i => readWord (mark n (s.u i) (decide (i ∈ A))).bits
   v := fun j => -(readWord (mark n (-s.v j)
     (decide (s.e.symm j ∈ A) && decide (s.e.symm j ∈ s.S))).bits : ℤ)}

theorem label_eq (hb : Bounded s n) (A : Finset I) : label s n A = bump s A := by
  have h (i : I) := mark_eq (hb i).1 (hb i).2.1 (decide (i ∈ A))
  have k (j : I) := mark_eq (show 0 ≤ -s.v j by have := hb j; omega)
    (show -s.v j ≤ (n:ℤ) by have := hb j; omega)
    (decide (s.e.symm j ∈ A) && decide (s.e.symm j ∈ s.S))
  unfold label bump
  congr 1
  · funext i
    simpa using h i
  · funext j
    rw [k j]
    simp [sub_eq_add_neg,add_comm]

variable [Fintype I]

def labelWork (s : State I) (n : ℕ) (A : Finset I) :=
  ∑ i, ((mark n (s.u i) (decide (i ∈ A))).work +
    (mark n (-s.v i) (decide (s.e.symm i ∈ A) && decide (s.e.symm i ∈ s.S))).work + 7)

def labelCost (m n : ℕ) := m * (6*(n+1)+6*(n+1)+7)

theorem label_work (hb : Bounded s n) (A : Finset I) :
    labelWork s n A = labelCost (Fintype.card I) n := by
  have h (i : I) := mark_work (hb i).2.1
  have k (i : I) := mark_work (show -s.v i ≤ (n:ℤ) by have := hb i; omega)
  simp [labelWork,labelCost,h,k]

end CompoundTrace.AssignmentSolver
