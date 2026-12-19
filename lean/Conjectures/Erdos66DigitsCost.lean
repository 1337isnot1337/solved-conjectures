module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsCost.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsDictionary

/-! Dictionary labels contribute a prescribed small multiple of log Q.
Everything else in the record has bounded cost apart from the two
appended hash labels per realized entry. -/

@[expose] public section
open Finset Real Filter
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime] {Q K H f : ℕ}
    {E : Encoding m p} {θ δ C : ℝ}

theorem alphabet_sum (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i) :
    (∑ i, (capacity m i:ℝ) * log #(E.alphabet i)) =
      2^35 * ∑ i, (depth m i:ℝ) * log #(E.A i).labels := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h₀ : (#(E.A i).labels:ℝ) ≠ 0 := (Nat.cast_pos.mpr (labels_pos hA hm i)).ne'
  rw [capacity, Nat.cast_mul, alphabet, card_product, Nat.cast_mul, log_mul h₀ h₀]
  norm_num
  ring

theorem alphabet_bound (hA : ∀ i, (E.A i).Good θ) (hm : ∀ i, 2 ≤ m i)
    (hδ : 0 < δ) (hQ : p ≤ Q)
    (hs : (∑ i, (depth m i:ℝ) * log #(E.A i).labels) ≤ δ / 2^36 * log p) :
    (∑ i, (capacity m i:ℝ) * log #(E.alphabet i)) ≤ δ/2 * log Q := by
  rw [alphabet_sum hA hm]
  refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  have hl := log_le_log (Nat.cast_pos.mpr hp.out.pos) (Nat.cast_le.mpr hQ)
  linarith [mul_le_mul_of_nonneg_left hl hδ.le]

def fixed (m : Fin 16 → ℕ) (f K : ℕ) := I m * f^33 * K * 2

theorem aux_card (m : Fin 16 → ℕ) (f K H : ℕ) :
    Fintype.card (Aux m f K H) = fixed m f K * H := by
  simp only [Aux, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, fixed, Nat.mul_assoc]

theorem aux_cost (hm : ∀ i, 2 ≤ m i) (hf : 0 < f) (hk : 0 < K)
    (hδ : 0 < δ) (hc : 1 ≤ C) :
    ∀ᶠ Q : ℕ in atTop,
    C*(1 + log (Fintype.card (Aux m f K (hashSize Q ^ 2)))) ≤ δ/2 * log Q := by
  have hc₀ := zero_lt_one.trans_le hc
  have hI : 0 < I m := Finset.prod_pos fun i _ ↦ lt_of_lt_of_le (by decide) (hm i)
  have hfix : 0 < fixed m f K := by unfold fixed; positivity
  have hh := eventually_hash_cost (show 0 < δ/(8*C) by positivity)
  have hg := log_nat_atTop.eventually_ge_atTop (C*(1+log (fixed m f K))/(δ/4))
  filter_upwards [hh,hg] with Q hQ hQ'
  have hterm : C*(1+log (fixed m f K)) ≤ log Q * (δ/4) :=
    (div_le_iff₀ (by positivity : 0 < δ/4)).mp hQ'
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hQ
  have hp' : (0:ℝ) < hashSize Q := Nat.cast_pos.mpr (hashSize_pos Q)
  rw [aux_card, Nat.cast_mul, Nat.cast_pow, log_mul
    (Nat.cast_pos.mpr hfix).ne' (by positivity), log_pow]
  norm_num
  linarith

end Erdos66.Digit.Encoding
