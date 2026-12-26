import Conjectures.CillerueloQuasiSidon.StageLineTwoLabel
import Conjectures.CillerueloQuasiSidon.BoundaryArith
import Conjectures.CillerueloQuasiSidon.StageGeneration
import Mathlib.Tactic

/-!
# From a `TwoLineOptLayout` stage to the stage with two labels and options: arithmetic

`two_label_arith_opt`: the numerical conditions of `exists_boundary_data_steps` for the boundary
from the stage `s` with steps of base `Ys = ⌊⌊2^{h+2W} / D⌋ 2^W / (2L)⌋` and index bound
`X0 = ⌊2^{h+3W} / (D (4 L))⌋` to the stage `t` with steps of base `X1 = ⌊2^{h+4W} / C⌋`, where the
denominator `C` of the younger stage satisfies `D L ≤ C ≤ 4 D L`.
-/

open Finset

namespace CillerueloQuasiSidon

theorem two_label_arith_opt (W n D L C : ℕ) (hW4 : 4 ≤ W) (hD : 0 < D) (hL : 0 < L)
    (hC1 : D * L ≤ C) (hC2 : C ≤ 4 * (D * L)) :
    ∃ h₁ : ℕ, ∀ h, h₁ ≤ h →
      n ≤ ((Ioc (2 ^ (h + 2 * W) / D * 2 ^ W / (2 * L))
        (4 * (2 ^ (h + 2 * W) / D * 2 ^ W / (2 * L)))).filter Nat.Prime).card ∧
      n ≤ ((Ioc (2 ^ (h + 4 * W) / C) (4 * (2 ^ (h + 4 * W) / C))).filter Nat.Prime).card ∧
      2 ^ (h + 3 * W) / (D * (4 * L)) * 2 ^ W ≤ 2 ^ (h + 4 * W) / C ∧
      4 * (2 ^ (h + 2 * W) / D * 2 ^ W / (2 * L)) < 2 ^ (h + 4 * W) / C ∧
      4 * (2 ^ (h + 4 * W) / C) + 1 ≤
        2 ^ (h + 3 * W) / (D * (4 * L)) * (2 ^ (h + 3 * W) / (D * (4 * L))) ∧
      2 ^ (h + 3 * W) / (D * (4 * L)) ≤ 2 ^ (h + 2 * W) / D * 2 ^ W / (2 * L) := by
  obtain ⟨N₀, hN₀⟩ := many_primes n
  have hCpos : 0 < C := lt_of_lt_of_le (Nat.mul_pos hD hL) hC1
  have hDL : 0 < D * (4 * L) := by positivity
  have hDL' : D * (4 * L) = 4 * (D * L) := by ring
  set C0 := max (N₀ + 1) (32 * 2 ^ W + 2) with hC0
  refine ⟨D * (4 * L) * C0 + D * (2 * L) * C0, fun h hh => ?_⟩
  have h2h : h < 2 ^ h := Nat.lt_two_pow_self
  have hC0pos : 1 ≤ C0 := by omega
  set X0 := 2 ^ (h + 3 * W) / (D * (4 * L)) with hX0
  set X1 := 2 ^ (h + 4 * W) / C with hX1
  set Ys := 2 ^ (h + 2 * W) / D * 2 ^ W / (2 * L) with hYs
  have hpw : ∀ k, 2 ^ h ≤ 2 ^ (h + k) := fun k => Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbig1 : D * (4 * L) * C0 ≤ 2 ^ h := by omega
  have hbig2 : D * (2 * L) * C0 ≤ 2 ^ h := by omega
  have hX0C : C0 ≤ X0 := by
    refine (Nat.le_div_iff_mul_le hDL).2 ?_
    calc C0 * (D * (4 * L)) = D * (4 * L) * C0 := by ring
      _ ≤ 2 ^ h := hbig1
      _ ≤ _ := hpw _
  have hmul : X0 * 2 ^ W ≤ X1 := by
    have e : h + 3 * W + W = h + 4 * W := by ring
    have := X0_mul_le (D * (4 * L)) (h + 3 * W) W hDL
    rw [e] at this
    refine le_trans this (Nat.div_le_div_left ?_ hCpos)
    omega
  have hYsC : N₀ + 1 ≤ Ys := by
    refine (Nat.le_div_iff_mul_le (by positivity)).2 ?_
    have h1 : 2 * L * (N₀ + 1) ≤ 2 ^ (h + 2 * W) / D := by
      refine (Nat.le_div_iff_mul_le hD).2 ?_
      calc 2 * L * (N₀ + 1) * D = D * (2 * L) * (N₀ + 1) := by ring
        _ ≤ D * (2 * L) * C0 := Nat.mul_le_mul_left _ (le_max_left _ _)
        _ ≤ 2 ^ h := hbig2
        _ ≤ _ := hpw _
    calc (N₀ + 1) * (2 * L) = 2 * L * (N₀ + 1) := by ring
      _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hX1C : N₀ ≤ X1 :=
    le_trans (by omega : N₀ ≤ C0) (le_trans hX0C
      (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hmul))
  have hXY : X0 ≤ Ys := by
    set a := 2 ^ (h + 2 * W) / D with ha
    have ha1 : 1 ≤ a := by
      refine (Nat.le_div_iff_mul_le hD).2 ?_
      have hDA : D ≤ D * (4 * L) * C0 := by
        calc D = D * 1 * 1 := by ring
          _ ≤ D * (4 * L) * C0 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hC0pos
      calc 1 * D ≤ D * (4 * L) * C0 := by omega
        _ ≤ 2 ^ h := hbig1
        _ ≤ _ := hpw _
    have hlt : 2 ^ (h + 2 * W) < (a + 1) * D := (div_bounds _ _ hD).2
    have e3 : 2 ^ (h + 3 * W) = 2 ^ (h + 2 * W) * 2 ^ W := by rw [← pow_add]; ring_nf
    have h1 : X0 ≤ ((a + 1) * 2 ^ W) / (4 * L) := by
      rw [hX0]
      calc 2 ^ (h + 3 * W) / (D * (4 * L))
          ≤ ((a + 1) * 2 ^ W * D) / (D * (4 * L)) := by
            refine Nat.div_le_div_right ?_
            rw [e3]
            calc 2 ^ (h + 2 * W) * 2 ^ W ≤ (a + 1) * D * 2 ^ W :=
                Nat.mul_le_mul_right _ hlt.le
              _ = _ := by ring
        _ = ((a + 1) * 2 ^ W) / (4 * L) := by
            rw [mul_comm D (4 * L)]
            exact Nat.mul_div_mul_right _ _ hD
    refine le_trans h1 ?_
    rw [hYs]
    calc ((a + 1) * 2 ^ W) / (4 * L) ≤ (2 * (a * 2 ^ W)) / (4 * L) := by
          refine Nat.div_le_div_right ?_
          calc (a + 1) * 2 ^ W ≤ (2 * a) * 2 ^ W := Nat.mul_le_mul_right _ (by omega)
            _ = _ := by ring
      _ = (2 * (a * 2 ^ W)) / (2 * (2 * L)) := by rw [show 4 * L = 2 * (2 * L) by ring]
      _ = (a * 2 ^ W) / (2 * L) := Nat.mul_div_mul_left _ _ (by norm_num)
  refine ⟨hN₀ _ (by omega), hN₀ _ hX1C, hmul, ?_, ?_, hXY⟩
  · -- the gap
    have hY1 : Ys * (2 * L) ≤ 2 ^ (h + 2 * W) / D * 2 ^ W := Nat.div_mul_le_self _ _
    have hY2 : 2 ^ (h + 2 * W) / D * D ≤ 2 ^ (h + 2 * W) := Nat.div_mul_le_self _ _
    have hY3 : Ys * (2 * L) * D ≤ 2 ^ (h + 3 * W) := by
      calc Ys * (2 * L) * D ≤ 2 ^ (h + 2 * W) / D * 2 ^ W * D := Nat.mul_le_mul_right _ hY1
        _ = (2 ^ (h + 2 * W) / D * D) * 2 ^ W := by ring
        _ ≤ 2 ^ (h + 2 * W) * 2 ^ W := Nat.mul_le_mul_right _ hY2
        _ = 2 ^ (h + 3 * W) := by rw [← pow_add]; ring_nf
    have hW16 : 16 ≤ 2 ^ W := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW4
    have e : 2 ^ (h + 4 * W) = 2 ^ (h + 3 * W) * 2 ^ W := by rw [← pow_add]; ring_nf
    have hAle : 4 * (D * L) ≤ 2 ^ (h + 3 * W) := by
      calc 4 * (D * L) = D * (4 * L) := by ring
        _ ≤ D * (4 * L) * C0 := Nat.le_mul_of_pos_right _ hC0pos
        _ ≤ 2 ^ h := hbig1
        _ ≤ _ := hpw _
    show 4 * Ys + 1 ≤ X1
    rw [hX1]
    refine (Nat.le_div_iff_mul_le hCpos).2 ?_
    rw [e]
    have h6 : (4 * Ys + 1) * C ≤ 9 * 2 ^ (h + 3 * W) := by
      have h7 : (4 * Ys + 1) * C ≤ (4 * Ys + 1) * (4 * (D * L)) := Nat.mul_le_mul_left _ hC2
      have h8 : (4 * Ys + 1) * (4 * (D * L)) = 8 * (Ys * (2 * L) * D) + 4 * (D * L) := by ring
      omega
    calc (4 * Ys + 1) * C ≤ 9 * 2 ^ (h + 3 * W) := h6
      _ ≤ 16 * 2 ^ (h + 3 * W) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 2 ^ W * 2 ^ (h + 3 * W) := Nat.mul_le_mul_right _ hW16
      _ = _ := by ring
  · -- the size condition
    have hup : 2 ^ (h + 3 * W) < (X0 + 1) * (D * (4 * L)) :=
      (div_bounds _ _ hDL).2
    have hX1b : X1 * C ≤ 2 ^ (h + 4 * W) := Nat.div_mul_le_self _ _
    have e : 2 ^ (h + 4 * W) = 2 ^ (h + 3 * W) * 2 ^ W := by rw [← pow_add]; ring_nf
    have hX1lt : X1 ≤ 2 ^ W * (4 * (X0 + 1)) := by
      refine (Nat.le_of_mul_le_mul_right ?_ hCpos)
      calc X1 * C ≤ 2 ^ (h + 3 * W) * 2 ^ W := by rw [← e]; exact hX1b
        _ ≤ (X0 + 1) * (D * (4 * L)) * 2 ^ W := Nat.mul_le_mul_right _ hup.le
        _ = (X0 + 1) * (4 * (D * L)) * 2 ^ W := by rw [hDL']
        _ ≤ (X0 + 1) * (4 * C) * 2 ^ W :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2 ^ W * (4 * (X0 + 1)) * C := by ring
    have hC2' : 32 * 2 ^ W + 2 ≤ X0 := le_trans (le_max_right _ _) hX0C
    nlinarith


end CillerueloQuasiSidon
