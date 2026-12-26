module

public import Conjectures.SobolewskiUlasExceptionBlockDefs

@[expose] public section
namespace SobolewskiUlasException

/-- Choose a power of four at the scale of the block length. -/
theorem select_block_scale (q : ℕ) :
    ∃ r : ℕ, q < 48 * 4^r ∧ (r = 0 ∨ 12 * 4^r ≤ q) := by
  induction q with
  | zero => exact ⟨0, by decide, Or.inl rfl⟩
  | succ q ih =>
    obtain ⟨r, hu, hl⟩ := ih
    by_cases h : q + 1 < 48 * 4^r
    · exact ⟨r, h, hl.imp_right (fun h' => Nat.le.step h')⟩
    · refine ⟨r + 1, ?_, Or.inr ?_⟩
      · rw [pow_succ]
        omega
      · rw [pow_succ]
        omega

/-- From index four onward, powers of two dominate squares. -/
private theorem block_square_le_pow (k : ℕ) (hk : 4 ≤ k) : k * k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h := Nat.mul_le_mul_left k hk
    rw [Nat.succ_mul, Nat.mul_succ, pow_succ]
    omega

/-- Powers of any base at least two eventually exceed the linear block error. -/
theorem block_power_grows (m C : ℕ) (hm : 2 ≤ m) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → C * (k+1) < m^k := by
  refine ⟨C + 4, ?_⟩
  intro k hk
  have h := Nat.mul_le_mul_right k (show C + 1 ≤ k by omega)
  rw [Nat.add_mul, one_mul] at h
  have hs := block_square_le_pow k (by omega)
  have hp : 2^k ≤ m^k := Nat.pow_le_pow_left hm k
  rw [Nat.mul_add, mul_one]
  omega

end SobolewskiUlasException
