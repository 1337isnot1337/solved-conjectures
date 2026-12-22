import Conjectures.CompoundTraceAssignBit

/-! The final support comparison and degree-zero flag. -/

namespace CompoundTrace.AssignmentSolver
open Finset RandomTape.Binary RandomTape.Encoding

variable {I : Type}

def tally (w : ℕ) (f : I → Bool) : List I → Node
  | [] => ⟨(word w 0).bits,w⟩
  | x :: xs =>
    let a := tally w f xs
    let b := inc a.bits (f x)
    ⟨b.bits,a.work+b.work⟩

theorem tally_eq (w : ℕ) (f : I → Bool) (xs : List I) (h : xs.length < 2^w) :
    tally w f xs = ⟨(word w (xs.countP f)).bits,w + xs.length * (6*w)⟩ := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    rw [List.length_cons] at h
    have he : (x::xs).countP f = xs.countP f + digit (f x) := by
      simp [List.countP_cons,digit]
    have hs : xs.countP f + digit (f x) < 2^w :=
      he ▸ (List.countP_le_length.trans_lt h)
    simp only [tally,ih (by omega),inc_word hs,he,List.length_cons,Nat.succ_mul,add_assoc]

variable [Fintype I] [LinearOrder I] {Q : I → I → ℚ}

omit [LinearOrder I] in
theorem input_size (Q : I → I → ℚ) (i j : I) :
    (Q i j).num.natAbs.size ≤ digits Q :=
  (le_max_left _ _).trans ((le_sup (f:=fun j =>
    max (Q i j).num.natAbs.size (Q i j).den.size) (mem_univ j)).trans
    (le_sup (f:=fun i => univ.sup fun j =>
      max (Q i j).num.natAbs.size (Q i j).den.size) (mem_univ i)))

def input (Q : I → I → ℚ) (i j : I) :=
  support (word (digits Q) (Q i j).num.natAbs).bits

omit [LinearOrder I] in
theorem input_eq (hq : ∀ i j, 0 ≤ Q i j) (i j : I) :
    input Q i j = ⟨decide (0 < Q i j), 6*digits Q + 1⟩ :=
  support_eq (hq i j) (input_size Q i j)

def indices (I : Type) [Fintype I] [LinearOrder I] := (univ : Finset I).sort (· ≤ ·)

theorem indices_length : (indices I).length = Fintype.card I := by
  simp [indices]

theorem count_eq (Q : I → I → ℚ) (e : Equiv.Perm I) (hq : ∀ i j, 0 ≤ Q i j) :
    (indices I).countP (fun i => (input Q (e i) i).yes) = value Q e := by
  have hn : (indices I).Nodup := by simp [indices]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter _)]
  unfold value
  congr 1
  ext i
  simp [indices,input_eq hq]

structure Flags where
  constant : Bool
  unsupported : Bool
  work : ℕ

def flags (k : Degree I) (f : I → Bool) : Flags :=
  let w := Fintype.card I + 1
  let a := tally w f (indices I)
  let d := word w k.val
  let l := cmp d.bits a.bits true
  let z := cmp d.bits (word w 0).bits true
  ⟨z.yes,!l.yes,a.work+l.work+z.work+2*w+1⟩

def flagsCost (n : ℕ) := let w := n+1; w+n*(6*w)+5*w+5*w+2*w+1

theorem flags_eq (hq : ∀ i j, 0 ≤ Q i j) (k : Degree I) (e : Equiv.Perm I) :
    flags k (fun i => (input Q (e i) i).yes) =
      ⟨decide (k.val = 0),decide (value Q e < k.val),flagsCost (Fintype.card I)⟩ := by
  have h : Fintype.card I + 1 < 2^(Fintype.card I+1) := Nat.lt_two_pow_self
  have hv : value Q e ≤ Fintype.card I := card_le_univ _
  have hk := Nat.size_le.mpr (k.isLt.trans h)
  have hs := Nat.size_le.mpr ((Nat.lt_succ_of_le hv).trans h)
  dsimp only [flags]
  rw [tally_eq _ _ _ (by rw [indices_length];omega),count_eq Q e hq,indices_length,
    cmp_word hk hs,cmp_word hk (by simp)]
  by_cases hle : k.val ≤ value Q e
  · simp [flagsCost,hle,not_lt.mpr hle]
  simp [flagsCost,hle,lt_of_not_ge hle]

theorem zero_flags (hq : ∀ i j, 0 ≤ Q i j) (k : Degree I) :
    let t := flags k (fun i => (input Q ((solve Q).e i) i).yes)
    (t.constant = true ↔ k.val = 0) ∧ (t.unsupported = true ↔ rho (lift Q) k = 0) ∧
    t.work = flagsCost (Fintype.card I) := by
  simp [flags_eq hq,zero_test hq]

end CompoundTrace.AssignmentSolver
