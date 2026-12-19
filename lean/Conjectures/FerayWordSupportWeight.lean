import Conjectures.FerayWordMiddleSupport

/-! A summable geometric bound for each support size. Work over
naturals after cubing to keep the fixed two-thirds exponent exact. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


theorem support_power_bound (i : IrredChar (S n)) (h : 2 * supportSize i ≤ n) :
    n ^ supportSize i ≤ (4 * supportSize i) ^ supportSize i * Module.finrank ℂ i.rep := by
  let r := supportSize i
  have he : n ≤ 2 * (n + 1 - r) := by unfold r; omega
  calc
    n^r ≤ (2 * (n+1-r)) ^ r := Nat.pow_le_pow_left he r
    _ = 2^r * (n+1-r)^r := mul_pow _ _ _
    _ ≤ 2^r * n.descFactorial r := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n r)
    _ = 2^r * (r.factorial * n.choose r) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^r * (r^r * (2^r * Module.finrank ℂ i.rep)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.factorial_le_pow _) ((support_dimension_bound i h).trans
        (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)))
    _ = (4 * r)^r * Module.finrank ℂ i.rep := by
      rw [show 4 * r = (2*2)*r by ring, mul_pow, mul_pow]
      ring

private theorem weight_cube_aux {r : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r)
    (h : (128*r^5)^2 ≤ n) :
    (128*r^5)^r * n^6 ≤ 31104^3 * (n^r)^2 := by
  by_cases he : r = 3
  · subst r
    ring_nf
    exact le_rfl
  have hr' : 4 ≤ r := by omega
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 31104^3))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = ((128*r^5)^2)^r * n^12 := by
      rw [mul_pow, ← pow_mul (128*r^5), ← pow_mul (128*r^5), mul_comm r 2, ← pow_mul n]
    _ ≤ n^r * n^12 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h r)
    _ = n^(r + 12) := (pow_add _ _ _).symm
    _ ≤ n^(4*r) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := by ring

theorem weight_cube_bound {r d : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r)
    (h : (128*r^5)^2 ≤ n) (hd : n^r ≤ (4*r)^r * d) :
    (2^r * r^r * n^2)^3 ≤ 31104^3 * d^2 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ((4*r)^r)^2 by positivity)
  calc
    _ = (128*r^5)^r * n^6 := by
      rw [show (128*r^5)^r = ((2^3) * r^3 * (4*r)^2)^r by ring,
        mul_pow (2^3*r^3), mul_pow (2^3), ← pow_mul (2:ℕ) 3 r, ← pow_mul (4*r) 2 r]
      ring
    _ ≤ 31104^3 * (n^r)^2 := weight_cube_aux hn hr h
    _ ≤ 31104^3 * ((4*r)^r * d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)
    _ = _ := by ring

theorem support_weight_bound {r d : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r)
    (h : (128*r^5)^2 ≤ n) (hd : n^r ≤ (4*r)^r * d) (hd' : 0 < d) :
    (2:ℝ)^r * (r:ℝ)^r * (n:ℝ)^2 * (d:ℝ)^(-(2/3) : ℝ) ≤ 31104 := by
  have hc : ((2:ℝ)^r * (r:ℝ)^r * (n:ℝ)^2)^3 ≤ 31104^3 * (d:ℝ)^2 := by
    exact_mod_cast weight_cube_bound hn hr h hd
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow (31104:ℝ), ← Real.rpow_mul_natCast (by positivity), show (2/3:ℝ) * ↑(3:ℕ) = 2 by norm_num,
    Real.rpow_two]
  exact hc


end
end FerayConjugatePowerWord.Mixture
