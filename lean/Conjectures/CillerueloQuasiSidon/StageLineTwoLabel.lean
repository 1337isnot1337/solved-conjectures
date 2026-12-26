import Conjectures.CillerueloQuasiSidon.StageLinePath
import Conjectures.CillerueloQuasiSidon.StageTwoLabelExists
import Conjectures.CillerueloQuasiSidon.BoundaryArith
import Conjectures.CillerueloQuasiSidon.StageTwoLines
import Conjectures.CillerueloQuasiSidon.StageGeneration
import Mathlib.Tactic

/-!
# From a `LineStart` stage to the stage with two labels

Arithmetic of the boundary between the younger stage `s` of the insertion of the position `4`
(`TwoLineLayout`) and the stage `t` with two labels (`TwoLabelLayout`).
-/

open Finset

namespace CillerueloQuasiSidon

/-- Large levels: the index bound `X0` of `s`, the base `Ys` of its steps and the index bound `X1`
of the steps of `t` satisfy the conditions of `exists_boundary_data_steps`. -/
theorem two_label_arith (W n p P Q L : ℕ) (hW3 : 3 ≤ W) (hp : 0 < p) (hP : 0 < P) (hQ : 0 < Q)
    (hL : 0 < L) :
    ∃ h₁ : ℕ, ∀ h, h₁ ≤ h →
      n ≤ ((Ioc (2 ^ (h + 2 * W) / (32 * p * (4 * Q * P)) * 2 ^ W / (2 * L))
        (4 * (2 ^ (h + 2 * W) / (32 * p * (4 * Q * P)) * 2 ^ W / (2 * L)))).filter
          Nat.Prime).card ∧
      n ≤ ((Ioc (2 ^ (h + 4 * W) / (128 * p * P * Q * L))
        (4 * (2 ^ (h + 4 * W) / (128 * p * P * Q * L)))).filter Nat.Prime).card ∧
      2 ^ (h + 3 * W) / (32 * p * (4 * Q * P) * (4 * L)) * 2 ^ W ≤
        2 ^ (h + 4 * W) / (128 * p * P * Q * L) ∧
      4 * (2 ^ (h + 2 * W) / (32 * p * (4 * Q * P)) * 2 ^ W / (2 * L)) <
        2 ^ (h + 4 * W) / (128 * p * P * Q * L) ∧
      4 * (2 ^ (h + 4 * W) / (128 * p * P * Q * L)) + 1 ≤
        2 ^ (h + 3 * W) / (32 * p * (4 * Q * P) * (4 * L)) *
          (2 ^ (h + 3 * W) / (32 * p * (4 * Q * P) * (4 * L))) ∧
      2 ^ (h + 3 * W) / (32 * p * (4 * Q * P) * (4 * L)) ≤
        2 ^ (h + 2 * W) / (32 * p * (4 * Q * P)) * 2 ^ W / (2 * L) := by
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set A := 128 * p * P * Q * L with hA
  have hApos : 0 < A := by positivity
  have hD : 32 * p * (4 * Q * P) * (4 * L) = 4 * A := by rw [hA]; ring
  have hDpos : 0 < 32 * p * (4 * Q * P) := by positivity
  set C := max (N₀ + 1) (32 * 2 ^ W + 2) with hC
  refine ⟨4 * A * C + 32 * p * (4 * Q * P) * (2 * L) * C, fun h hh => ?_⟩
  have h2h : h < 2 ^ h := Nat.lt_two_pow_self
  rw [hD]
  set X0 := 2 ^ (h + 3 * W) / (4 * A) with hX0
  set X1 := 2 ^ (h + 4 * W) / A with hX1
  set Ys := 2 ^ (h + 2 * W) / (32 * p * (4 * Q * P)) * 2 ^ W / (2 * L) with hYs
  have hpw : ∀ k, 2 ^ h ≤ 2 ^ (h + k) := fun k => Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX0C : C ≤ X0 := by
    refine (Nat.le_div_iff_mul_le (by positivity)).2 ?_
    calc C * (4 * A) = 4 * A * C := by ring
      _ ≤ 2 ^ h := by omega
      _ ≤ _ := hpw _
  have hmul : X0 * 2 ^ W ≤ X1 := by
    have e : h + 3 * W + W = h + 4 * W := by ring
    have := X0_mul_le (4 * A) (h + 3 * W) W (by positivity)
    rw [e] at this
    refine le_trans this (Nat.div_le_div_left ?_ hApos)
    omega
  have hYsC : N₀ + 1 ≤ Ys := by
    refine (Nat.le_div_iff_mul_le (by positivity)).2 ?_
    have h1 : 2 * L * (N₀ + 1) ≤ 2 ^ (h + 2 * W) / (32 * p * (4 * Q * P)) := by
      refine (Nat.le_div_iff_mul_le hDpos).2 ?_
      calc 2 * L * (N₀ + 1) * (32 * p * (4 * Q * P)) =
          32 * p * (4 * Q * P) * (2 * L) * (N₀ + 1) := by ring
        _ ≤ 32 * p * (4 * Q * P) * (2 * L) * C :=
            Nat.mul_le_mul_left _ (le_max_left _ _)
        _ ≤ 2 ^ h := by omega
        _ ≤ _ := hpw _
    calc (N₀ + 1) * (2 * L) = 2 * L * (N₀ + 1) := by ring
      _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hX1C : N₀ ≤ X1 :=
    le_trans (by omega : N₀ ≤ C) (le_trans hX0C (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hmul))
  have hXY : X0 ≤ Ys := by
    set a := 2 ^ (h + 2 * W) / (32 * p * (4 * Q * P)) with ha
    have ha1 : 1 ≤ a := by
      refine (Nat.le_div_iff_mul_le hDpos).2 ?_
      have hDA : 32 * p * (4 * Q * P) ≤ A := by
        rw [hA]
        calc 32 * p * (4 * Q * P) = 128 * p * P * Q * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hL
      have : A ≤ 4 * A * C := by
        have : 1 ≤ C := by omega
        nlinarith
      calc 1 * (32 * p * (4 * Q * P)) ≤ A := by omega
        _ ≤ h := by omega
        _ ≤ 2 ^ h := h2h.le
        _ ≤ _ := hpw _
    have hlt : 2 ^ (h + 2 * W) < (a + 1) * (32 * p * (4 * Q * P)) := (div_bounds _ _ hDpos).2
    have e4A : 4 * A = 32 * p * (4 * Q * P) * (4 * L) := by rw [hA]; ring
    have e3 : 2 ^ (h + 3 * W) = 2 ^ (h + 2 * W) * 2 ^ W := by rw [← pow_add]; ring_nf
    have h1 : X0 ≤ ((a + 1) * 2 ^ W) / (4 * L) := by
      rw [hX0, e4A]
      calc 2 ^ (h + 3 * W) / (32 * p * (4 * Q * P) * (4 * L))
          ≤ ((a + 1) * 2 ^ W * (32 * p * (4 * Q * P))) / (32 * p * (4 * Q * P) * (4 * L)) := by
            refine Nat.div_le_div_right ?_
            rw [e3]
            calc 2 ^ (h + 2 * W) * 2 ^ W ≤ (a + 1) * (32 * p * (4 * Q * P)) * 2 ^ W :=
                Nat.mul_le_mul_right _ hlt.le
              _ = _ := by ring
        _ = ((a + 1) * 2 ^ W) / (4 * L) := by
            rw [mul_comm (32 * p * (4 * Q * P)) (4 * L)]
            exact Nat.mul_div_mul_right _ _ hDpos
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
    have hY1 : Ys * (2 * L) ≤ 2 ^ (h + 2 * W) / (32 * p * (4 * Q * P)) * 2 ^ W :=
      Nat.div_mul_le_self _ _
    have hY2 : 2 ^ (h + 2 * W) / (32 * p * (4 * Q * P)) * (32 * p * (4 * Q * P)) ≤ 2 ^ (h + 2 * W) :=
      Nat.div_mul_le_self _ _
    have hY3 : Ys * (2 * L) * (32 * p * (4 * Q * P)) ≤ 2 ^ (h + 3 * W) := by
      calc Ys * (2 * L) * (32 * p * (4 * Q * P))
          ≤ 2 ^ (h + 2 * W) / (32 * p * (4 * Q * P)) * 2 ^ W * (32 * p * (4 * Q * P)) :=
            Nat.mul_le_mul_right _ hY1
        _ = (2 ^ (h + 2 * W) / (32 * p * (4 * Q * P)) * (32 * p * (4 * Q * P))) * 2 ^ W := by ring
        _ ≤ 2 ^ (h + 2 * W) * 2 ^ W := Nat.mul_le_mul_right _ hY2
        _ = 2 ^ (h + 3 * W) := by rw [← pow_add]; ring_nf
    have hAeq : 2 * L * (32 * p * (4 * Q * P)) = 2 * A := by rw [hA]; ring
    have hY4 : Ys * (2 * A) ≤ 2 ^ (h + 3 * W) := by
      calc Ys * (2 * A) = Ys * (2 * L * (32 * p * (4 * Q * P))) := by rw [hAeq]
        _ = _ := by ring
        _ ≤ _ := hY3
    have hYpos : 1 ≤ Ys := by omega
    have hW8 : 8 ≤ 2 ^ W := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW3
    have e : 2 ^ (h + 4 * W) = 2 ^ (h + 3 * W) * 2 ^ W := by rw [← pow_add]; ring_nf
    have hAle : A ≤ 2 ^ (h + 3 * W) := by
      have : 1 ≤ C := by omega
      have h5 : A ≤ 4 * A * C := by nlinarith
      exact le_trans (le_trans (by omega) h2h.le) (le_trans (hpw _) le_rfl) |>.trans' (by omega)
    show 4 * Ys + 1 ≤ X1
    rw [hX1]
    refine (Nat.le_div_iff_mul_le hApos).2 ?_
    rw [e]
    have h6 : (4 * Ys + 1) * A ≤ 3 * 2 ^ (h + 3 * W) := by
      have : (4 * Ys + 1) * A = 2 * (Ys * (2 * A)) + A := by ring
      omega
    calc (4 * Ys + 1) * A ≤ 3 * 2 ^ (h + 3 * W) := h6
      _ ≤ 8 * 2 ^ (h + 3 * W) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 2 ^ W * 2 ^ (h + 3 * W) := Nat.mul_le_mul_right _ hW8
      _ = _ := by ring
  · -- the size condition
    have hup : 2 ^ (h + 3 * W) < (X0 + 1) * (4 * A) := (div_bounds _ _ (by positivity)).2
    have hX1b : X1 * A ≤ 2 ^ (h + 4 * W) := Nat.div_mul_le_self _ _
    have e : 2 ^ (h + 4 * W) = 2 ^ (h + 3 * W) * 2 ^ W := by rw [← pow_add]; ring_nf
    have hX1lt : X1 ≤ 2 ^ W * (4 * (X0 + 1)) := by
      refine (Nat.le_of_mul_le_mul_right ?_ hApos)
      calc X1 * A ≤ 2 ^ (h + 3 * W) * 2 ^ W := by rw [← e]; exact hX1b
        _ ≤ (X0 + 1) * (4 * A) * 2 ^ W := Nat.mul_le_mul_right _ hup.le
        _ = 2 ^ W * (4 * (X0 + 1)) * A := by ring
    have hC2 : 32 * 2 ^ W + 2 ≤ X0 := le_trans (le_max_right _ _) hX0C
    nlinarith

/-- The secondary label points of the stage with two labels: the points `3n + σ` of `𝔽_L²`. -/
def secPts (n L : ℕ) : ℕ → ℕ := fun σ => ptPack L (labelPt (((3 * n + σ : ℕ)) : ZMod L))

theorem secPts_lt (n L S : ℕ) [Fact L.Prime] : ∀ i < S, 2 * secPts n L i < 4 * L ^ 2 := by
  intro i _
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  exact ptPack_double_lt _

theorem secPts_dec (n L S : ℕ) [Fact L.Prime] (hL : 3 ≤ L) (hLS : 6 * n + 2 * S ≤ L) :
    ∀ i < S, ∀ j < S, ∀ k < S, ∀ l < S, secPts n L i + secPts n L j = secPts n L k + secPts n L l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  have h2L : (2 : ZMod L) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod L) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hinjf : Set.InjOn (fun σ : ℕ => ((3 * n + σ : ℕ) : ZMod L)) {σ | σ < S} := by
    intro i hi j hj hij
    have hi' : 3 * n + i < L := by have : i < S := hi; omega
    have hj' : 3 * n + j < L := by have : j < S := hj; omega
    have := (ZMod.natCast_eq_natCast_iff' (3 * n + i) (3 * n + j) L).1 hij
    rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
    omega
  intro i hi j hj k hk l hl h
  exact labelPt_decode h2L (fun σ : ℕ => ((3 * n + σ : ℕ) : ZMod L)) {σ | σ < S} hinjf
    hi hj hk hl (ptPack_add_decode h)

end CillerueloQuasiSidon
