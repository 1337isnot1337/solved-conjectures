import Conjectures.CillerueloQuasiSidon.StageAppendAuto
import Conjectures.CillerueloQuasiSidon.ManyPrimes
import Mathlib.Tactic

/-!
# Arithmetic of the old stage of a consolidation

`auto_conds` turns the large-`h` conditions of `Stage.appendAuto` into one inequality
`D (N₀ + 1) ≤ 2^h`; `dd_arith` is the inequality `hDD` for the three appended positions
(an option and up to two lines) with the single constant `c = 200000 K`.
-/

open Finset

namespace CillerueloQuasiSidon

lemma auto_conds (s : Stage) (cA R N₀ D' : ℕ) (hD'pos : 0 < D')
    (hDD' : D' ≤ cA * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R))
    (hX0 : s.X0 = 2 ^ s.h / D')
    (hbig : cA * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) * (N₀ + 1) ≤ 2 ^ s.h)
    (hN₀ : ∀ N, N₀ ≤ N → s.n ≤ ((Ioc N (4 * N)).filter Nat.Prime).card) :
    cA * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) ≤ 2 ^ s.h ∧
    Stage.autoX s cA R ≤ s.X0 ∧
    s.n ≤ ((Ioc (Stage.autoX s cA R) (4 * Stage.autoX s cA R)).filter Nat.Prime).card := by
  set D := cA * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) with hD
  have hDpos : 0 < D := lt_of_lt_of_le hD'pos hDD'
  refine ⟨le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hbig, ?_, ?_⟩
  · rw [hX0]
    exact Nat.div_le_div_left hDD' hD'pos
  · refine hN₀ _ ?_
    exact (Nat.le_div_iff_mul_le hDpos).2 (by
      rw [mul_comm]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hbig)

lemma dd_arith (p n K R q cA Z j P : ℕ) (hj : j ≤ 2) (hp : p ≤ K * n)
    (hq : q ≤ 2000000 * R ^ 2) (hcA : cA = 200000 * K) :
    10 * (16 * p ^ 2 * P ^ 2 * (2 * q * 4 ^ j * Z ^ 2)) ≤ (cA * n * 1 * P * (R * Z)) ^ 2 := by
  have h4 : 4 ^ j ≤ 16 := by
    interval_cases j <;> norm_num
  have hp2 : p ^ 2 ≤ K ^ 2 * n ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hp 2
  subst hcA
  calc 10 * (16 * p ^ 2 * P ^ 2 * (2 * q * 4 ^ j * Z ^ 2))
      = 320 * (4 ^ j * (p ^ 2 * q)) * (P ^ 2 * Z ^ 2) := by ring
    _ ≤ 320 * (16 * ((K ^ 2 * n ^ 2) * (2000000 * R ^ 2))) * (P ^ 2 * Z ^ 2) := by
        gcongr
    _ ≤ (200000 * K * n * 1 * P * (R * Z)) ^ 2 := by
        have : (200000 * K * n * 1 * P * (R * Z)) ^ 2 =
            40000000000 * (K ^ 2 * n ^ 2 * R ^ 2) * (P ^ 2 * Z ^ 2) := by ring
        rw [this]
        have : 320 * (16 * ((K ^ 2 * n ^ 2) * (2000000 * R ^ 2))) * (P ^ 2 * Z ^ 2) =
            10240000000 * (K ^ 2 * n ^ 2 * R ^ 2) * (P ^ 2 * Z ^ 2) := by ring
        rw [this]
        gcongr
        norm_num

lemma prodb_append (s t : Stage) (R : ℕ) (hb : ∀ k, t.b k = if k = s.T then R else s.b k)
    (hT : t.T = s.T + 1) : ∏ k ∈ range t.T, t.b k = (∏ k ∈ range s.T, s.b k) * R := by
  rw [hT, prod_range_succ, hb s.T, ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun k hk => by
    rw [hb k, ite_eq_right (by rw [mem_range] at hk; omega)]

end CillerueloQuasiSidon
