import Conjectures.CillerueloQuasiSidon.StageLeaveArith
import Mathlib.Tactic

/-!
# Arithmetic of an ordinary boundary between two stages of the layout after the stage with two labels

For `Y = ⌊2^h / D⌋` and `X1 = ⌊2^{h+W} / D⌋` and large `h`, the conditions of
`exists_boundary_data_two` with `n = n' = n₃`, `X0 = Y` and the steps the primes in `(Y, 4Y]`
and `(X1, 4 X1]` hold.
-/

open Finset

namespace CillerueloQuasiSidon

theorem same_arith (W n₃ D : ℕ) (hW3 : 3 ≤ W) (hD : 0 < D) :
    ∃ h₁ : ℕ, ∀ h, h₁ ≤ h →
      n₃ ≤ ((Ioc (2 ^ h / D) (4 * (2 ^ h / D))).filter Nat.Prime).card ∧
      n₃ ≤ ((Ioc (2 ^ (h + W) / D) (4 * (2 ^ (h + W) / D))).filter Nat.Prime).card ∧
      2 ^ h / D * 2 ^ W ≤ 2 ^ (h + W) / D ∧
      4 * (2 ^ h / D) < 2 ^ (h + W) / D ∧
      4 * (2 ^ (h + W) / D) + 1 ≤ 2 ^ h / D * (2 ^ h / D) := by
  obtain ⟨N₀, hN₀⟩ := many_primes n₃
  set K := 8 * D * 2 ^ W with hK
  refine ⟨D * (N₀ + K + 2), fun h hh => ?_⟩
  have h2h : h < 2 ^ h := Nat.lt_two_pow_self
  set Y := 2 ^ h / D with hY
  set X1 := 2 ^ (h + W) / D with hX1
  have hYN : N₀ + K + 2 ≤ Y := by
    refine (Nat.le_div_iff_mul_le hD).2 ?_
    calc (N₀ + K + 2) * D = D * (N₀ + K + 2) := by ring
      _ ≤ 2 ^ h := by omega
  have hmul : Y * 2 ^ W ≤ X1 := X0_mul_le D h W hD
  have h8 : 8 ≤ 2 ^ W := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW3
  have hX8 : Y * 8 ≤ X1 := le_trans (Nat.mul_le_mul_left Y h8) hmul
  have hXpos : 0 < X1 := by omega
  have hX1N : N₀ ≤ X1 := by omega
  have hqB : 2 ^ h ≤ 2 * Y * D := by
    have := (div_bounds (2 ^ h) D hD).2
    nlinarith
  have hX1le : X1 ≤ 2 ^ h * 2 ^ W := by
    calc X1 ≤ 2 ^ (h + W) := Nat.div_le_self _ _
      _ = _ := pow_add _ _ _
  refine ⟨hN₀ _ (by omega), hN₀ _ hX1N, hmul, by omega, ?_⟩
  have h1 : 4 * (2 ^ h * 2 ^ W) ≤ Y * K := by
    calc 4 * (2 ^ h * 2 ^ W) ≤ 4 * (2 * Y * D * 2 ^ W) := by
          have := Nat.mul_le_mul_right (2 ^ W) hqB
          omega
      _ = Y * K := by rw [hK]; ring
  calc 4 * X1 + 1 ≤ Y * K + Y := by omega
    _ ≤ Y * Y := by nlinarith

end CillerueloQuasiSidon
