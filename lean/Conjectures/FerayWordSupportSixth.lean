import Conjectures.FerayWordSupportCharacter

/-! Compare the polynomial cost of locating the marks with the sixth
root of the dimension. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

private theorem sixth_cost {r P d : ℕ} (hr : 0 < r) (hP : r ≤ P)
    (hp : 4 * 8^6 * P^25 ≤ n) (hd : n^r ≤ (4*r)^r * d) :
    ((8*P^4)^r)^6 ≤ d := by
  have h : (8*P^4)^6 * (4*r) ≤ n := by
    apply le_trans _ hp
    apply (Nat.mul_le_mul_left ((8*P^4)^6) (Nat.mul_le_mul_left 4 hP)).trans
    rw [mul_pow, ← pow_mul, show 25 = 4*6 + 1 by decide, pow_succ]
    exact le_of_eq (by ring)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (4*r)^r by positivity)
  rw [← pow_mul, mul_comm r 6, pow_mul, ← mul_pow]
  exact (Nat.pow_le_pow_left h r).trans (hd.trans_eq (mul_comm _ _))

private theorem real_sixth_le {m d : ℕ} (h : m^6 ≤ d) :
    (m:ℝ) ≤ (d:ℝ)^(1/6 : ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 6 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity), show (1/6:ℝ) * ↑(6:ℕ) = 1 by norm_num,
    Real.rpow_one]
  exact_mod_cast h

theorem support_character_sixth (i : IrredChar (S n)) (g : S n)
    (hn : 4 * supportSize i ≤ n) (hr : 0 < supportSize i)
    (hp : 4 * 8^6 * (supportSize i + cycleCount g + 1)^25 ≤ n) :
    ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) :=
  (support_character_bound i g hn hr).trans (real_sixth_le
    (sixth_cost hr (by omega) hp (support_power_bound i (by omega))))


end
end FerayConjugatePowerWord.Mixture
