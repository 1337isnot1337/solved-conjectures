import Conjectures.MauldinMatrixSubrings.ClassDecay
import Conjectures.MauldinMatrixSubrings.Selection
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# One estimate for a long range of frequencies

For a class of samples whose masses decay below two suitable levels, some product of a bounded number
of independent samples has small characteristic function at each frequency of a long range. The
number of factors depends on the frequency.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory
open scoped ENNReal NNReal

noncomputable section

theorem class_uniform {S h G k₀ K T₁ T₂ a b n : ℕ} (hS : 3 ≤ S) (hh : 0 < h) (hn : 0 < n)
    (hG : G = 48 * S ^ 2 * h) (hT₁ : T₁ = (48 * S ^ 2 + k₀ + 1) * G + 4 * S * h)
    (hT₂ : T₂ ≤ K * (12 * S * h)) (ha : 12 * S * h ≤ a) (hab : a + h ≤ b) (hba : b ≤ a + 4 * S * h)
    (hbG : b ≤ G) {η τ δ₀ : ℝ} (hη : 0 ≤ η) (hτ : 0 < τ)
    (hD : ∀ k, k₀ ≤ k → k ≤ K → DecayAt (2 / S) k η τ δ₀)
    (hn1 : ((2 : ℝ) ^ (4 * S * h * n))⁻¹ ≤ δ₀)
    (hn2 : 6 * ((2 : ℝ) ^ n * 2 ^ n) ≤ (2 ^ (4 * S * h * n)) ^ η)
    {κ μ : FiniteMeasure ℝ} (hκ : κ.mass = 1) (hle : (μ : Measure ℝ) ≤ κ) {E : Set ℝ}
    (hE : (μ : Measure ℝ) Eᶜ = 0)
    (hgood : ∀ x ∈ E, ∀ g, g = a ∨ g = b → ∀ p ≤ 12 * S * h * n, (κ : Measure ℝ) (cell (g * n + p) x) ≤
      ENNReal.ofReal (2 ^ n * 2 ^ (-(2 / S * p) : ℝ)) * (κ : Measure ℝ) (cell (g * n) x))
    {U : ℝ} (hU : U ≤ 2 ^ (4 * S * h * n)) {c : ℝ} (hc1 : 2 * Real.pi * 2 ^ (T₁ * n) ≤ |c|)
    (hc2 : |c| ≤ 2 * Real.pi * 2 ^ (T₂ * n)) :
    ∃ k ≤ K, ∀ u ∈ Icc 1 U, ‖charP (List.replicate k μ) (c * u)‖ ≤
      K * (2 ^ n)⁻¹ + ((2 ^ (4 * S * h * n))⁻¹ : ℝ) ^ (τ / 2 ^ K) := by
  have hS0 : 0 < S := by omega
  have hπ := Real.pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hSr : (3 : ℝ) ≤ S := by exact_mod_cast hS
  set z : ℝ := |c| / (2 * Real.pi) with hz
  have hz1 : (2 : ℝ) ^ (T₁ * n) ≤ z := by rw [hz, le_div_iff₀ (by positivity)]; linarith
  have hz2 : z ≤ (2 : ℝ) ^ (T₂ * n) := by rw [hz, div_le_iff₀ (by positivity)]; linarith
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz1
  set T : ℝ := Real.logb 2 z / n with hT
  have hTz : (2 : ℝ) ^ (T * n) = z := by
    rw [hT, div_mul_cancel₀ _ hn'.ne', Real.rpow_logb two_pos (by norm_num) hz0]
  have hpow : ∀ m : ℕ, (2 : ℝ) ^ (m * n) = 2 ^ ((m : ℝ) * n) := fun m => by
    rw [← Real.rpow_natCast]; push_cast; rfl
  have hT1 : (T₁ : ℝ) ≤ T := by
    rw [hpow, ← hTz, Real.rpow_le_rpow_left_iff one_lt_two] at hz1
    exact le_of_mul_le_mul_right hz1 hn'
  have hT2 : T ≤ T₂ := by
    rw [hpow, ← hTz, Real.rpow_le_rpow_left_iff one_lt_two] at hz2
    exact le_of_mul_le_mul_right hz2 hn'
  obtain ⟨p, q, hk1, hk2, hs1, hs2⟩ := exists_sum (k₀ := k₀) hS0 hh hG ha hab hba hbG (T := T) (by
    refine le_trans (le_of_eq ?_) hT1
    rw [hT₁]; push_cast; ring)
  have hSh0 : (0 : ℝ) < 12 * S * h := by
    have : (0 : ℝ) < h := by exact_mod_cast hh
    positivity
  have hkK : p + q ≤ K := by
    have h1 : ((p + q : ℕ) : ℝ) * (12 * S * h) ≤ K * (12 * S * h) := by
      refine hk2.trans (hT2.trans ?_)
      have : (T₂ : ℝ) ≤ ((K * (12 * S * h) : ℕ) : ℝ) := by exact_mod_cast hT₂
      push_cast at this; linarith
    exact_mod_cast le_of_mul_le_mul_right h1 hSh0
  refine ⟨p + q, hkK, fun u hu => ?_⟩
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu.1
  set l : List ℕ := List.replicate p (a * n) ++ List.replicate q (b * n) with hl
  have hlen : l.length = p + q := by simp [hl]
  have hlsum : l.sum = (p * a + q * b) * n := by simp [hl]; ring
  have hmem : ∀ ℓ ∈ l, ∃ g, (g = a ∨ g = b) ∧ ℓ = g * n := by
    intro ℓ hℓ
    rcases List.mem_append.1 hℓ with h | h
    · exact ⟨a, Or.inl rfl, List.eq_of_mem_replicate h⟩
    · exact ⟨b, Or.inr rfl, List.eq_of_mem_replicate h⟩
  have hrep : List.replicate (p + q) μ = l.map fun _ => μ := by
    rw [List.map_const', hlen]
  set δ : ℝ := 2 ^ l.sum / (z * u) with hδ
  have hsumpow : (2 : ℝ) ^ l.sum = 2 ^ (((p : ℝ) * a + q * b) * n) := by
    rw [hlsum, hpow]; push_cast; rfl
  have hupper : δ ≤ (2 ^ (4 * S * h * n))⁻¹ := by
    rw [hδ, div_le_iff₀ (by positivity), ← hTz, hsumpow, hpow, ← Real.rpow_neg two_pos.le,
      ← mul_assoc, ← Real.rpow_add two_pos]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      (le_mul_of_one_le_right (by positivity) hu.1)
    push_cast; nlinarith
  have hlower : ((2 : ℝ) ^ (12 * S * h * n))⁻¹ ≤ δ := by
    rw [hδ, le_div_iff₀ (by positivity)]
    calc ((2 : ℝ) ^ (12 * S * h * n))⁻¹ * (z * u) ≤
          (2 ^ (12 * S * h * n))⁻¹ * (2 ^ (T * n) * 2 ^ (4 * S * h * n)) := by
          rw [hTz]; gcongr; exact hu.2.trans hU
      _ ≤ _ := by
          rw [hsumpow, hpow, hpow, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos,
            ← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast; nlinarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hlower
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have ht1 : (2 : ℝ) / S < 1 := by rw [div_lt_one (by linarith)]; linarith
  have key := class_decay (t := 2 / S) (η := η) (τ := τ) (δ₀ := δ₀) (by positivity) ht1 l
    (by intro h0; rw [h0] at hlen; simp at hlen; omega)
    (by rw [hlen]; exact hD _ (by omega) hkK) hκ hle hE (W := 12 * S * h * n) (H := 2 ^ n)
    (β := (2 ^ n)⁻¹) (δ := δ) (one_le_pow₀ one_le_two) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)) (fun x hx ℓ hℓ p hp => by
      obtain ⟨g, hg, rfl⟩ := hmem ℓ hℓ
      exact hgood x hx g hg p hp) hlower (hupper.trans hn1) (by
      rw [div_inv_eq_mul]
      refine hn2.trans ?_
      rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hη
      exact (le_inv_comm₀ hδ0 (by positivity)).1 hupper) (c := c * u) (by
      rw [abs_mul, abs_of_pos hu0, hδ, show |c| = z * (2 * Real.pi) by rw [hz]; field_simp]
      field_simp)
  rw [hrep]
  refine key.trans ?_
  rw [hlen]
  have hx1 : ((2 : ℝ) ^ (4 * S * h * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  gcongr ?_ + ?_
  · gcongr
  · refine (Real.rpow_le_rpow hδ0.le hupper (by positivity)).trans ?_
    refine Real.rpow_le_rpow_of_exponent_ge (by positivity) hx1 ?_
    gcongr
    exact one_le_two

end

end MauldinMatrixSubrings
