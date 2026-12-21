import Mathlib.NumberTheory.Bertrand
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A common prime scale for the design and the shift field. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

theorem prime_at {y : ℕ} (hy : 0 < y) (P : ℕ) :
    ∃ p : ℕ, p.Prime ∧ y^P < p ∧ p ≤ 2*y^P :=
  Nat.exists_prime_lt_and_le_two_mul _ (by positivity)

theorem field_at (p B : ℕ) [Fact p.Prime] (hB : 0 < B) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = p^B := by
  let : Fintype (GaloisField p B) := Fintype.ofFinite (GaloisField p B)
  refine ⟨GaloisField p B,inferInstance,inferInstance,?_⟩
  rw [← Nat.card_eq_fintype_card,GaloisField.card p B hB.ne']

theorem prime_power {p y P a : ℕ} (upper : p ≤ 2*y^P) (hy : 2^a ≤ y) :
    p^a ≤ y^(P*a+1) := by
  rw [pow_succ,pow_mul,mul_comm]
  have h := Nat.pow_le_pow_left upper a
  rw [mul_pow] at h
  exact h.trans (Nat.mul_le_mul_right _ hy)

end
end EightCycle.Power
