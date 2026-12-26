import StarConvex

/-!
# Exactly one short block in a rounded extremal partition

For two possible block sizes, the total size and the number of p-subsets
determine both multiplicities. In the residue class t modulo t+1 the
rounded count therefore forces one block of size t.
-/

namespace Stars
open Finset

/-- Each point of a full block contributes strictly more p-subsets on
average than a point of a short block. Eliminate the full blocks using
the total size, then cancel the positive difference. -/
theorem one_small_card {a b n t p : ℕ} (gap : 3 ≤ p) (fit : p ≤ t) (rem : n % (t+1) = t)
    (size : a*(t+1) + b*t = n)
    (count : a*(t+1).choose p + b*t.choose p = rounded n (t+1) p) : b = 1 := by
  have strict : (t+1) * t.choose p < t * (t+1).choose p := by
    rw [Nat.mul_comm (t+1), Nat.choose_mul_succ_eq, Nat.mul_comm t]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le strict.le
  have pos : 0 < d := by omega
  have split := Nat.div_add_mod' n (t+1)
  rw [rem] at split
  rw [rounded, rem] at count
  apply Nat.mul_right_cancel pos
  have h₁ := congrArg (fun x => x * (t+1).choose p) (size.trans split.symm)
  have h₂ := congrArg (fun x => x * (t+1)) count
  have h₃ := congrArg (fun x => b*x) hd
  nlinarith only [h₁, h₂, h₃, hd]

/-- In a partition with part sizes t or t+1, equality with the rounded
count at remainder t determines a unique short part. -/
theorem one_small {A : Type*} [DecidableEq A] {B : Finset (Finset A)} {n t p : ℕ}
    (gap : 3 ≤ p) (fit : p ≤ t) (rem : n % (t+1) = t)
    (shapes : ∀ X ∈ B, X.card = t+1 ∨ X.card = t) (size : ∑ X ∈ B, X.card = n)
    (count : ∑ X ∈ B, X.card.choose p = rounded n (t+1) p) :
    ∃! X, X ∈ B ∧ X.card = t := by
  have split (f : ℕ → ℕ) : (∑ X ∈ B, f X.card) =
      (B.filter fun X => X.card ≠ t).card * f (t+1) +
      (B.filter fun X => X.card = t).card * f t := by
    rw [← sum_filter_add_sum_filter_not B (fun X => X.card = t), Nat.add_comm]
    congr 1
    · apply sum_const_nat
      intro X hx
      obtain ⟨mem, ne⟩ := mem_filter.mp hx
      exact congrArg f ((shapes X mem).resolve_right ne)
    exact sum_const_nat (fun X hx => congrArg f (mem_filter.mp hx).2)
  have one := one_small_card gap fit rem ((split id).symm.trans size)
    ((split (fun k => k.choose p)).symm.trans count)
  simpa only [mem_filter] using card_eq_one_iff_existsUnique.mp one

end Stars
