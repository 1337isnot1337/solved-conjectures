module

public import Conjectures.MajorityTournament.LaneBasic

/-!
# Simultaneous comparisons of the packed fields

The guard in each field prevents a borrow in the subtraction. The top bit
of the result records the comparison in that field.
-/

@[expose] public section

namespace MajorityTournament.Lane
variable {n a b i u v : ℕ}

theorem base_pow : base = 2 ^ 32 := by decide
theorem guard_pow : guard = 2 ^ 31 := by decide
theorem guard_lt : guard < base := by decide
theorem guard_pos : 0 < guard := by decide

theorem digit_and (a b i : ℕ) : digit (a &&& b) i = digit a i &&& digit b i := by
  simp only [digit,base_pow,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem digit_or (a b i : ℕ) : digit (a ||| b) i = digit a i ||| digit b i := by
  simp only [digit,base_pow,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

theorem and_guard (ha : a < base) : a &&& guard = if guard ≤ a then guard else 0 := by
  have h : a.testBit 31 = decide (guard ≤ a) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    change decide (a / 2147483648 % 2 = 1) = decide (guard ≤ a)
    unfold base at ha
    unfold guard
    by_cases e : 2147483648 ≤ a
    · simp [e,show a / 2147483648 % 2 = 1 by omega]
    · simp [e,show a / 2147483648 % 2 ≠ 1 by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases e : i = 31
  · subst i
    rw [h]
    by_cases g : guard ≤ a <;> simp [g]
  have hg : guard.testBit i = false := by
    rw [guard_pow,Nat.testBit_two_pow]
    simp [Ne.symm e]
  by_cases g : guard ≤ a <;> simp [g,hg]

/-- The hypothesis rules out borrowing between fields. -/
theorem difference_parts (ha : a < modulus n) (hb : b < modulus n)
    (ok : ∀ i < n, digit b i ≤ digit a i) :
    b ≤ a ∧ ∀ i < n, digit (a-b) i = digit a i - digit b i := by
  induction n generalizing a b with
  | zero =>
    rw [modulus_eq,Nat.pow_zero] at ha hb
    constructor <;> omega
  | succ n ih =>
    have h0 := ok 0 (by omega)
    rw [digit_zero,digit_zero] at h0
    obtain ⟨le,fields⟩ := ih (lt_modulus_succ.mp ha) (lt_modulus_succ.mp hb)
      (fun i hi => by rw [← digit_succ,← digit_succ]; exact ok _ (by omega))
    have hle := Nat.mul_le_mul_left base le
    have ea := Nat.mod_add_div a base
    have eb := Nat.mod_add_div b base
    have eq : (a-b)/base = a/base - b/base ∧ (a-b)%base = a%base - b%base := by
      apply (Nat.div_mod_unique base_pos).mpr
      rw [Nat.mul_sub]
      have hh := Nat.mod_lt a base_pos
      omega
    refine ⟨by omega,?_⟩
    intro i hi
    cases i with
    | zero => simp only [digit_zero,eq.2]
    | succ i => rw [digit_succ,eq.1,digit_succ,digit_succ]; exact fields _ (by omega)

theorem digits_ext (ha : a < modulus n) (hb : b < modulus n)
    (ok : ∀ i < n, digit a i = digit b i) : a = b :=
  Nat.le_antisymm (difference_parts hb ha (fun i hi => Nat.le_of_eq (ok i hi))).1
    (difference_parts ha hb (fun i hi => Nat.le_of_eq (ok i hi).symm)).1

theorem guard_digit (hi : i < n) : digit (guardRep n) i = guard := rep_digit guard_lt hi
theorem guard_bound (n : ℕ) : guardRep n < modulus n := rep_lt _ guard_lt

theorem geBits_lt (n a b : ℕ) : geBits n a b < modulus n :=
  lt_of_le_of_lt Nat.and_le_right (guard_bound _)

theorem geBits_digit (ha : bound n a u) (hb : bound n b v) (hu : u ≤ guard)
    (hv : v ≤ guard) (hi : i < n) :
    digit (geBits n a b) i = if digit b i ≤ digit a i then guard else 0 := by
  have add_ok : ∀ j < n, digit a j + digit (guardRep n) j < base := by
    intro j hj
    rw [guard_digit hj]
    have hl := lt_of_lt_of_le (ha.2 _ hj) hu
    unfold guard base at *
    omega
  obtain ⟨lt,eq⟩ := add_parts ha.1 (guard_bound n) add_ok
  have sub_ok : ∀ j < n, digit b j ≤ digit (a+guardRep n) j := by
    intro j hj
    rw [eq j hj,guard_digit hj]
    have := lt_of_lt_of_le (hb.2 _ hj) hv
    omega
  have diff := (difference_parts lt hb.1 sub_ok).2
  rw [geBits,digit_and,guard_digit hi,and_guard (digit_lt _ _),diff _ hi,eq _ hi,guard_digit hi]
  have hh := guard_pos
  split <;> split <;> first | rfl | omega

theorem leAll_iff (ha : bound n a u) (hb : bound n b v) (hu : u ≤ guard) (hv : v ≤ guard) :
    leAll n a b = true ↔ ∀ i < n, digit a i ≤ digit b i := by
  rw [leAll,beq_iff_eq]
  constructor
  · intro eq i hi
    have e := geBits_digit hb ha hv hu hi
    rw [eq,guard_digit hi] at e
    split at e
    · assumption
    have := guard_pos
    omega
  intro hs
  apply digits_ext (geBits_lt _ _ _) (guard_bound _)
  intro i hi
  rw [geBits_digit hb ha hv hu hi,ite_eq_left (hs i hi),guard_digit hi]

end MajorityTournament.Lane
