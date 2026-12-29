import StarSharpNested

/-! # Endpoint inequalities for the two ranges of the ratio induction -/

namespace Stars.Extras.Sharp

/-- Product of the two consecutive factors left after cancellation. -/
def pair (q j a : ℕ) : ℕ := (q+j+a+1)*(q+j+a+2)

set_option maxHeartbeats 600000 in
/-- Write m = 4 + z and separate the three residues of q modulo 3.
In each inequality the right polynomial dominates coefficient by coefficient. -/
theorem products {q m : ℕ} (hq : 12 ≤ q) (hm : m = q / 3) :
    2*((q-m)*pair q m 3) ≤ q*pair q (2*m+1) 3 ∧
    3*((q-m)*pair q m 3*pair q (2*m) 0) ≤ q*pair q (2*m) 3*pair q q 0 ∧
    (54*q+38)*((q-m)*pair q m 3*pair q (2*m) 0) ≤
      (16*q+38)*(q*pair q (2*m) 3*pair q q 0) := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ m by omega)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 3*(4+z) ≤ q by omega)
  rw [show 3*(4+z)+a-(4+z) = 2*(4+z)+a by omega]
  unfold pair
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> ring_nf <;> omega

end Stars.Extras.Sharp
