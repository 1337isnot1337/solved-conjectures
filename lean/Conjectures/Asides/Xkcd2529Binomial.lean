import Conjectures.Asides.Xkcd2529Many
import Mathlib.Data.Nat.Choose.Basic

/-! # Finite lower-tail counts -/

namespace MarbleWalk

/-- Number of full five-column groups allowed for in the elementary estimate.
Here t is one less than the desired number of aligned marbles. -/
def groups (k t : ℕ) := k / (5*t) - 3

private theorem groups_size (k t : ℕ) : 5*t * groups k t ≤ k - 10*t := by
  by_cases h : k / (5*t) ≤ 3
  · simp [groups,Nat.sub_eq_zero_of_le h]
  · have h' : 5*t * (groups k t + 3) ≤ k := by
      rw [groups, Nat.sub_add_cancel (by omega)]
      exact Nat.mul_div_le _ _
    rw [Nat.mul_add] at h'
    omega

/-- Count configurations by the number of insertions. This remains true
for s larger than the number of groups, with the usual zero binomial. -/
theorem binomial_count {N t : ℕ} (hN : 0 < N) (ht : 0 < t) (k s : ℕ) :
    C N k t * (groups k t).choose s ≤
    (space (N*k)).card * (6 * (space (2*(N*(t+1)+2))).card)^s := by
  let b := groups k t
  let W := (space (N*k)).card
  let c := (space (2*(N*(t+1)+2))).card
  have h₁ : s.factorial * b.choose s ≤ b^s := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have h₂ : 5*t*b ≤ k-10*t := groups_size k t
  have h₃ : 24*t*c ≤ (6*c)*(5*t) := by
    calc
      _ ≤ 30*t*c := Nat.mul_le_mul_right c (Nat.mul_le_mul_right _ (by decide))
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (5*t)^s * s.factorial from
    Nat.mul_pos (pow_pos (Nat.mul_pos (by decide) ht) s) (Nat.factorial_pos _))
  calc
    _ = C N k t * ((5*t)^s * (s.factorial * b.choose s)) := by dsimp [b]; ring
    _ ≤ C N k t * ((5*t)^s * b^s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁)
    _ = C N k t * (5*t*b)^s := by rw [mul_pow (5*t) b]
    _ ≤ C N k t * (k-10*t)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ s)
    _ ≤ W * (24*t*c)^s * s.factorial := Detour.raw hN k t s
    _ ≤ W * ((6*c)*(5*t))^s * s.factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ s))
    _ = W * (6*c)^s * ((5*t)^s * s.factorial) := by rw [mul_pow (6*c) (5*t)]; ring

end MarbleWalk
