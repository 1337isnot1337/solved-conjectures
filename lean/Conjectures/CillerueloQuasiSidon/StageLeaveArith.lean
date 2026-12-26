import Conjectures.CillerueloQuasiSidon.StageLineTwoLabel
import Conjectures.CillerueloQuasiSidon.StageLeaveExists
import Mathlib.Tactic

/-!
# Arithmetic of the boundary out of the stage with two labels

For `t` at level `h + 4W` (index bound `X0t = ⌊2^{h+4W}/(128 p P Q E)⌋`, steps the primes in
`(Yt, 4 Yt]`, `Yt = ⌊2^{h+4W}/(128 p P Q L)⌋`) and `u` at level `h + 5W` (steps the primes in
`(X2, 4 X2]`, `X2 = ⌊2^{h+5W}/(128 p P Q L)⌋`): for large `h` the conditions of
`exists_boundary_data_two` hold.
-/

open Finset

namespace CillerueloQuasiSidon

theorem leave_arith (W n n₃ p P Q L E : ℕ) (hW3 : 3 ≤ W) (hp : 0 < p) (hP : 0 < P) (hQ : 0 < Q)
    (hL : 0 < L) (hLE : L ≤ E) :
    ∃ h₁ : ℕ, ∀ h, h₁ ≤ h →
      n ≤ ((Ioc (2 ^ (h + 4 * W) / (128 * p * P * Q * L))
        (4 * (2 ^ (h + 4 * W) / (128 * p * P * Q * L)))).filter Nat.Prime).card ∧
      n₃ ≤ ((Ioc (2 ^ (h + 5 * W) / (128 * p * P * Q * L))
        (4 * (2 ^ (h + 5 * W) / (128 * p * P * Q * L)))).filter Nat.Prime).card ∧
      2 ^ (h + 4 * W) / (128 * p * P * Q * E) * 2 ^ W ≤ 2 ^ (h + 5 * W) / (128 * p * P * Q * L) ∧
      4 * (2 ^ (h + 4 * W) / (128 * p * P * Q * L)) <
        2 ^ (h + 5 * W) / (128 * p * P * Q * L) ∧
      4 * (2 ^ (h + 5 * W) / (128 * p * P * Q * L)) + 1 ≤
        2 ^ (h + 4 * W) / (128 * p * P * Q * E) * (2 ^ (h + 4 * W) / (128 * p * P * Q * E)) ∧
      2 ^ (h + 4 * W) / (128 * p * P * Q * E) ≤ 2 ^ (h + 4 * W) / (128 * p * P * Q * L) := by
  obtain ⟨N₀, hN₀⟩ := many_primes n
  obtain ⟨N₁, hN₁⟩ := many_primes n₃
  have hE : 0 < E := by omega
  set A := 128 * p * P * Q * L with hA
  set B := 128 * p * P * Q * E with hB
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hAB : A ≤ B := Nat.mul_le_mul_left _ hLE
  set K := 8 * B * 2 ^ (5 * W) with hK
  refine ⟨A * (N₀ + N₁ + 1) + B * (K + 1) + 1, fun h hh => ?_⟩
  have h2h : h < 2 ^ h := Nat.lt_two_pow_self
  have hpw : ∀ k, 2 ^ h ≤ 2 ^ (h + k) := fun k => Nat.pow_le_pow_right (by norm_num) (by omega)
  set Yt := 2 ^ (h + 4 * W) / A with hYt
  set X2 := 2 ^ (h + 5 * W) / A with hX2
  set X0t := 2 ^ (h + 4 * W) / B with hX0t
  have hYtN : N₀ + N₁ + 1 ≤ Yt := by
    refine (Nat.le_div_iff_mul_le hApos).2 ?_
    calc (N₀ + N₁ + 1) * A = A * (N₀ + N₁ + 1) := by ring
      _ ≤ 2 ^ h := by omega
      _ ≤ _ := hpw _
  have hmul : X0t * 2 ^ W ≤ X2 := by
    have e : h + 4 * W + W = h + 5 * W := by ring
    have := X0_mul_le A (h + 4 * W) W hApos
    rw [e] at this
    exact le_trans (Nat.mul_le_mul_right _ (Nat.div_le_div_left hAB hApos)) this
  have hX2Y : Yt * 2 ^ W ≤ X2 := by
    have e : h + 4 * W + W = h + 5 * W := by ring
    have := X0_mul_le A (h + 4 * W) W hApos
    rwa [e] at this
  have h8 : 8 ≤ 2 ^ W := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW3
  have hYpos : 0 < Yt := by omega
  have hX2Yt : Yt ≤ X2 := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hX2Y
  have hX28 : Yt * 8 ≤ X2 := le_trans (Nat.mul_le_mul_left Yt h8) hX2Y
  have hq : K + 1 ≤ 2 ^ h / B := by
    refine (Nat.le_div_iff_mul_le hBpos).2 ?_
    calc (K + 1) * B = B * (K + 1) := by ring
      _ ≤ 2 ^ h := by omega
  have hq1 : 1 ≤ 2 ^ h / B := by omega
  have hqB : 2 ^ h ≤ 2 * (2 ^ h / B) * B := by
    have := (div_bounds (2 ^ h) B hBpos).2
    nlinarith
  have hX0q : 2 ^ h / B ≤ X0t := Nat.div_le_div_right (hpw _)
  have hX2le : X2 ≤ 2 ^ h * 2 ^ (5 * W) := by
    calc X2 ≤ 2 ^ (h + 5 * W) := Nat.div_le_self _ _
      _ = _ := pow_add _ _ _
  refine ⟨hN₀ _ (by omega), hN₁ _ (by omega), hmul, by omega, ?_, Nat.div_le_div_left hAB hApos⟩
  set q := 2 ^ h / B with hqdef
  have h1 : 4 * (2 ^ h * 2 ^ (5 * W)) ≤ q * K := by
    calc 4 * (2 ^ h * 2 ^ (5 * W)) ≤ 4 * (2 * q * B * 2 ^ (5 * W)) := by
          have := Nat.mul_le_mul_right (2 ^ (5 * W)) hqB
          omega
      _ = q * K := by rw [hK]; ring
  calc 4 * X2 + 1 ≤ q * K + q := by omega
    _ ≤ q * q := by nlinarith
    _ ≤ X0t * X0t := Nat.mul_le_mul hX0q hX0q

end CillerueloQuasiSidon
