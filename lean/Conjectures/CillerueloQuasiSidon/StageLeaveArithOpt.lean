import Conjectures.CillerueloQuasiSidon.StageLeaveArith
import Mathlib.Tactic

/-!
# Arithmetic of the boundary out of the stage with two labels and options

`leave_arith_opt`: the stage `t` with two labels and options has level `h + 4W` and index bound and
step base `Y = ⌊2^{h+4W} / B⌋`; the next stage `v` has level `h + 5W` and step base
`X2 = ⌊2^{h+5W} / A⌋`, with `A ≤ B`. For large `h` the conditions of
`exists_boundary_data_two` hold.
-/

open Finset

namespace CillerueloQuasiSidon

theorem leave_arith_opt (W n n₃ A B : ℕ) (hW3 : 3 ≤ W) (hApos : 0 < A) (hAB : A ≤ B) :
    ∃ h₁ : ℕ, ∀ h, h₁ ≤ h →
      n ≤ ((Ioc (2 ^ (h + 4 * W) / B) (4 * (2 ^ (h + 4 * W) / B))).filter Nat.Prime).card ∧
      n₃ ≤ ((Ioc (2 ^ (h + 5 * W) / A) (4 * (2 ^ (h + 5 * W) / A))).filter Nat.Prime).card ∧
      2 ^ (h + 4 * W) / B * 2 ^ W ≤ 2 ^ (h + 5 * W) / A ∧
      4 * (2 ^ (h + 4 * W) / B) < 2 ^ (h + 5 * W) / A ∧
      4 * (2 ^ (h + 5 * W) / A) + 1 ≤ 2 ^ (h + 4 * W) / B * (2 ^ (h + 4 * W) / B) := by
  obtain ⟨N₀, hN₀⟩ := many_primes n
  obtain ⟨N₁, hN₁⟩ := many_primes n₃
  have hBpos : 0 < B := lt_of_lt_of_le hApos hAB
  set K := 8 * B * 2 ^ (5 * W) with hK
  refine ⟨B * (N₀ + N₁ + 1) + B * (K + 1) + 1, fun h hh => ?_⟩
  have h2h : h < 2 ^ h := Nat.lt_two_pow_self
  have hpw : ∀ k, 2 ^ h ≤ 2 ^ (h + k) := fun k => Nat.pow_le_pow_right (by norm_num) (by omega)
  set Y := 2 ^ (h + 4 * W) / B with hY
  set X2 := 2 ^ (h + 5 * W) / A with hX2
  have hYN : N₀ + N₁ + 1 ≤ Y := by
    refine (Nat.le_div_iff_mul_le hBpos).2 ?_
    calc (N₀ + N₁ + 1) * B = B * (N₀ + N₁ + 1) := by ring
      _ ≤ 2 ^ h := by omega
      _ ≤ _ := hpw _
  have hmul : Y * 2 ^ W ≤ X2 := by
    have e : h + 4 * W + W = h + 5 * W := by ring
    have := X0_mul_le A (h + 4 * W) W hApos
    rw [e] at this
    exact le_trans (Nat.mul_le_mul_right _ (Nat.div_le_div_left hAB hApos)) this
  have h8 : 8 ≤ 2 ^ W := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW3
  have hYpos : 0 < Y := by omega
  have hX2Y : Y ≤ X2 := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hmul
  have hX28 : Y * 8 ≤ X2 := le_trans (Nat.mul_le_mul_left Y h8) hmul
  have hq : K + 1 ≤ 2 ^ h / B := by
    refine (Nat.le_div_iff_mul_le hBpos).2 ?_
    calc (K + 1) * B = B * (K + 1) := by ring
      _ ≤ 2 ^ h := by omega
  have hq1 : 1 ≤ 2 ^ h / B := by omega
  have hqB : 2 ^ h ≤ 2 * (2 ^ h / B) * B := by
    have := (div_bounds (2 ^ h) B hBpos).2
    nlinarith
  have hX0q : 2 ^ h / B ≤ Y := Nat.div_le_div_right (hpw _)
  have hX2le : X2 ≤ 2 ^ h * 2 ^ (5 * W) := by
    calc X2 ≤ 2 ^ (h + 5 * W) := Nat.div_le_self _ _
      _ = _ := pow_add _ _ _
  refine ⟨hN₀ _ (by omega), hN₁ _ (by omega), hmul, by omega, ?_⟩
  set q := 2 ^ h / B with hqdef
  have h1 : 4 * (2 ^ h * 2 ^ (5 * W)) ≤ q * K := by
    calc 4 * (2 ^ h * 2 ^ (5 * W)) ≤ 4 * (2 * q * B * 2 ^ (5 * W)) := by
          have := Nat.mul_le_mul_right (2 ^ (5 * W)) hqB
          omega
      _ = q * K := by rw [hK]; ring
  calc 4 * X2 + 1 ≤ q * K + q := by omega
    _ ≤ q * q := by nlinarith
    _ ≤ Y * Y := Nat.mul_le_mul hX0q hX0q


end CillerueloQuasiSidon
