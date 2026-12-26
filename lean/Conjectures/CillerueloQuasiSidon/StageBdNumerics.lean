import Conjectures.CillerueloQuasiSidon.StageBoundaryFuns
import Conjectures.CillerueloQuasiSidon.ManyPrimes
import Mathlib.Tactic

/-!
# Numerics of the boundary data at the end of a generation

`bd_numerics`: for a level `h` large, the hypotheses of `exists_boundary_funs` hold for
`X0 = Y = ⌊2^h / D0⌋`, `X1 = ⌊2^(h+W) / D1⌋` when `D1 ≤ D0` and `8 ≤ 2^W`.
-/

open Finset

namespace CillerueloQuasiSidon

theorem bd_numerics (W D0 D1 n n' : ℕ) (hD0 : 0 < D0) (hD1 : 0 < D1) (hD10 : D1 ≤ D0)
    (hW : 8 ≤ 2 ^ W) :
    ∃ H : ℕ, ∀ h, H ≤ h →
      n ≤ ((Ioc (2 ^ h / D0) (4 * (2 ^ h / D0))).filter Nat.Prime).card ∧
      n' ≤ ((Ioc (2 ^ (h + W) / D1) (4 * (2 ^ (h + W) / D1))).filter Nat.Prime).card ∧
      2 ^ h / D0 * 2 ^ W ≤ 2 ^ (h + W) / D1 ∧ 4 * (2 ^ h / D0) < 2 ^ (h + W) / D1 ∧
      4 * (2 ^ (h + W) / D1) + 1 ≤ 2 ^ h / D0 * (2 ^ h / D0) := by
  obtain ⟨N₁, hN₁⟩ := many_primes n
  obtain ⟨N₂, hN₂⟩ := many_primes n'
  refine ⟨D0 * (8 * D0 * 2 ^ W + 2 + N₁ + N₂), fun h hh => ?_⟩
  set X := 2 ^ h / D0 with hX
  set Y := 2 ^ (h + W) / D1 with hY
  have h2h : D0 * (8 * D0 * 2 ^ W + 2 + N₁ + N₂) ≤ 2 ^ h :=
    le_trans hh (Nat.lt_two_pow_self).le
  have hXbig : 8 * D0 * 2 ^ W + 2 + N₁ + N₂ ≤ X := (Nat.le_div_iff_mul_le hD0).2 (by
    rw [mul_comm]; exact h2h)
  have hmul : X * 2 ^ W ≤ Y := by
    rw [hY, Nat.le_div_iff_mul_le hD1, pow_add]
    calc X * 2 ^ W * D1 ≤ X * 2 ^ W * D0 := Nat.mul_le_mul_left _ hD10
      _ = (X * D0) * 2 ^ W := by ring
      _ ≤ 2 ^ h * 2 ^ W := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hXY : X ≤ Y := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hmul
  have hXpos : 0 < X := by omega
  have hlt : 2 ^ h < (X + 1) * D0 := (Nat.lt_mul_div_succ _ hD0 : 2 ^ h < D0 * (2 ^ h / D0 + 1)).trans_eq
    (by ring)
  have hYle : Y ≤ 2 ^ h * 2 ^ W := by
    have : Y ≤ 2 ^ (h + W) := Nat.div_le_self _ _
    rwa [pow_add] at this
  refine ⟨hN₁ X (by omega), hN₂ Y (by omega), hmul, ?_, ?_⟩
  · have : X * 8 ≤ X * 2 ^ W := Nat.mul_le_mul_left _ hW
    omega
  · have h1 : 2 ^ h ≤ 2 * X * D0 := by
      have : (X + 1) * D0 ≤ 2 * X * D0 := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : Y ≤ 2 * X * D0 * 2 ^ W := le_trans hYle (Nat.mul_le_mul_right _ h1)
    have h3 : 8 * D0 * 2 ^ W + 2 ≤ X := by omega
    calc 4 * Y + 1 ≤ 4 * (2 * X * D0 * 2 ^ W) + 1 := by omega
      _ = X * (8 * D0 * 2 ^ W) + 1 := by ring
      _ ≤ X * (8 * D0 * 2 ^ W) + X := by omega
      _ ≤ X * X := by nlinarith

end CillerueloQuasiSidon
