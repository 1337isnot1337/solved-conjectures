module

public import Conjectures.MajorityTournament.LaneCompare

/-!
# The packed maximum

Extracting the comparison bits and multiplying by the all-ones field
produces disjoint full-field masks. Each output field comes from the
larger of its two input fields.
-/

@[expose] public section

namespace MajorityTournament.Lane
variable {n a b i u : ℕ}

theorem full_rep (n : ℕ) : modulus n - 1 = rep n (base-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [modulus_succ,rep_succ,← ih]
    have h := modulus_pos n
    unfold base
    omega

theorem full_digit (hi : i < n) : digit (modulus n - 1) i = base - 1 := by
  rw [full_rep,rep_digit (by decide : base-1 < base) hi]

theorem and_full (ha : a < base) : a &&& (base-1) = a := by
  rw [base_pow]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow ha

theorem complement_digit (ha : a < modulus n) (hi : i < n) :
    digit (modulus n - 1 - a) i = base - 1 - digit a i := by
  have le : ∀ j < n, digit a j ≤ digit (modulus n - 1) j := by
    intro j hj
    rw [full_digit hj]
    have := digit_lt a j
    omega
  have lt : modulus n - 1 < modulus n := Nat.sub_lt (modulus_pos n) (by decide)
  rw [(difference_parts lt ha le).2 i hi,full_digit hi]

/-- When each digit is either zero or the guard, division by the guard is
exact, and scaling the quotient spreads the bit across its whole field. -/
theorem spread_parts (ha : a < modulus n)
    (bits : ∀ i < n, digit a i = 0 ∨ digit a i = guard) :
    ∃ q, a = guard * q ∧ q * (base-1) < modulus n ∧
      ∀ i < n, digit (q * (base-1)) i = if digit a i = guard then base-1 else 0 := by
  induction n generalizing a with
  | zero =>
    rw [modulus_eq,Nat.pow_zero] at ha
    exact ⟨0,by simp [show a = 0 by omega],by simp [modulus_pos],by omega⟩
  | succ n ih =>
    obtain ⟨q,hq,hlt,hfields⟩ := ih (lt_modulus_succ.mp ha)
      (fun j hj => by rw [← digit_succ]; exact bits _ (by omega))
    have bit := bits 0 (by omega)
    rw [digit_zero] at bit
    let r : ℕ := if a % base = guard then 1 else 0
    have low : a % base = guard*r := by
      rcases bit with e|e <;> simp [r,e,show 0 ≠ guard by decide]
    have small : r * (base-1) < base := by
      unfold r
      split <;> decide
    have step : (r + base*q) * (base-1) = r * (base-1) + base * (q * (base-1)) := by
      rw [Nat.add_mul,Nat.mul_assoc]
    have parts : (r+base*q)*(base-1)/base = q*(base-1) ∧
        (r+base*q)*(base-1)%base = r*(base-1) :=
      (Nat.div_mod_unique base_pos).mpr ⟨step.symm,small⟩
    refine ⟨r+base*q,?_,?_,?_⟩
    · calc
        a = a%base + base*(a/base) := (Nat.mod_add_div _ _).symm
        _ = guard*r + base*(guard*q) := by rw [low,hq]
        _ = _ := by rw [Nat.mul_add,Nat.mul_left_comm base]
    · exact lt_modulus_succ.mpr (parts.1.symm ▸ hlt)
    intro j hj
    cases j with
    | zero =>
      rw [digit_zero,digit_zero,parts.2]
      unfold r
      split <;> simp
    | succ j =>
      rw [digit_succ,digit_succ,parts.1]
      exact hfields j (by omega)

theorem spread_digit (ha : a < modulus n)
    (bits : ∀ i < n, digit a i = 0 ∨ digit a i = guard) (hi : i < n) :
    digit ((a >>> 31) * (base-1)) i = if digit a i = guard then base-1 else 0 := by
  obtain ⟨q,hq,_,fields⟩ := spread_parts ha bits
  have he : a >>> 31 = q := by
    rw [Nat.shiftRight_eq_div_pow,← guard_pow,hq,Nat.mul_div_cancel_left _ guard_pos]
  rw [he,fields _ hi]

theorem mask_parts (ha : bound n a u) (hb : bound n b u) (hu : u ≤ guard) :
    let mask := (geBits n a b >>> 31) * (base-1)
    mask < modulus n ∧ ∀ i < n, digit mask i = if digit b i ≤ digit a i then base-1 else 0 := by
  have bits : ∀ j < n, digit (geBits n a b) j = 0 ∨ digit (geBits n a b) j = guard := by
    intro j hj
    rw [geBits_digit ha hb hu hu hj]
    split <;> simp
  obtain ⟨q,hq,hlt,fields⟩ := spread_parts (geBits_lt n a b) bits
  have he : geBits n a b >>> 31 = q := by
    rw [Nat.shiftRight_eq_div_pow,← guard_pow,hq,Nat.mul_div_cancel_left _ guard_pos]
  dsimp only
  rw [he]
  refine ⟨hlt,?_⟩
  intro j hj
  rw [fields _ hj,geBits_digit ha hb hu hu hj]
  split <;> simp [show 0 ≠ guard by decide]

theorem vmax_digit (ha : bound n a u) (hb : bound n b u) (hu : u ≤ guard) (hi : i < n) :
    digit (vmax n a b) i = max (digit a i) (digit b i) := by
  obtain ⟨lt,fields⟩ := mask_parts ha hb hu
  unfold vmax
  dsimp only
  rw [digit_or,digit_and,digit_and,complement_digit lt hi,fields _ hi]
  split
  next h => simp [and_full (digit_lt a i),Nat.max_eq_left h]
  next h => simp [and_full (digit_lt b i),Nat.max_eq_right (by omega : digit a i ≤ digit b i)]

theorem vmax_bound (ha : bound n a u) (hb : bound n b u) (hu : u ≤ guard) :
    bound n (vmax n a b) u := by
  constructor
  · have ha' := ha.1
    have hb' := hb.1
    rw [modulus,Nat.shiftLeft_eq,Nat.one_mul] at ha' hb' ⊢
    exact Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_left ha') (lt_of_le_of_lt Nat.and_le_left hb')
  intro j hj
  rw [vmax_digit ha hb hu hj]
  have := ha.2 j hj
  have := hb.2 j hj
  omega

end MajorityTournament.Lane
