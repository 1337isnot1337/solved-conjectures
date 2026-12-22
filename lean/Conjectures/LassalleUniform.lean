/-
Adapted from pmaster's Lean proof of the Lassalle refinement (Apache-2.0).
https://github.com/lefttosolve2/open-math-agents/blob/7d1633914c8c93173906c5541d67d887a6c3c6d7/proofs/arxiv-1809.01340.lean
See lean/LICENSE-formalpedia for the Apache 2.0 terms.
Ported to Lean 4.35. Uses the existing catalogue definitions and certificates.
The Bernstein stencil, box coverage and finite-row framework are due to
Cinna Davis, solved-conjectures #466 (MIT).
-/

import Conjectures.LassalleInverseEstimate
import Conjectures.LassalleLayerBounds
import Conjectures.LassalleQuotientStencil

-- Module: Conjectures.LassalleBesselFreeReduction
namespace LassalleRefinement

theorem bessel_certificate_error_budget_two :
    2 * weight 15 * (8 / 7) + 32 / 2 ^ 40 * (∑ i ∈ Finset.range 15, weight i) < (1 / 1000000 : ℚ) := by
  decide +kernel

theorem certificateWeight_real_budget_two :
    2 * (8 / 7 : ℝ) * certificateWeight 15 +
      (32 / 2 ^ 40 : ℝ) * (∑ m ∈ Finset.range 15, certificateWeight m) < 1 / 1000000 := by
  have hb :
      ((2 * weight 15 * (8 / 7) + 32 / 2 ^ 40 * (∑ m ∈ Finset.range 15, weight m) : ℚ) : ℝ) <
        ((1 / 1000000 : ℚ) : ℝ) := by exact_mod_cast bessel_certificate_error_budget_two
  push_cast at hb
  simp_rw [certificateWeight_cast] at hb
  linarith

theorem lassalle_truncation_bound_two (n : ℕ) (f g : ℕ → ℝ)
    (hprefix : ∀ i < 15, |f i - g i| ≤ (32 / 2 ^ 40 : ℝ) * certificateWeight i)
    (htail : ∀ i < n, |f (15 + i)| ≤ 2 * certificateWeight (15 + i)) :
    |(∑ i ∈ Finset.range (15 + n), f i) - (∑ i ∈ Finset.range 15, g i)| ≤ 1 / 1000000 := by
  rw [Finset.sum_range_add]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  have h₁ :
      |∑ i ∈ Finset.range 15, (f i - g i)| ≤
        (32 / 2 ^ 40 : ℝ) * (∑ i ∈ Finset.range 15, certificateWeight i) := by
    calc
      _ ≤ ∑ i ∈ Finset.range 15, |f i - g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range 15, (32 / 2 ^ 40 : ℝ) * certificateWeight i :=
        Finset.sum_le_sum (fun i hi => hprefix i (Finset.mem_range.mp hi))
      _ = _ := by rw [Finset.mul_sum]
  have h₂ : |∑ i ∈ Finset.range n, f (15 + i)| ≤ 2 * (8 / 7 : ℝ) * certificateWeight 15 := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, |f (15 + i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, 2 * certificateWeight (15 + i) :=
        Finset.sum_le_sum (fun i hi => htail i (Finset.mem_range.mp hi))
      _ = 2 * ∑ i ∈ Finset.range n, certificateWeight (15 + i) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ((8 / 7 : ℝ) * certificateWeight 15) :=
        mul_le_mul_of_nonneg_left (certificateWeight_tail n) (by norm_num)
      _ = _ := by ring
  refine (abs_add_le _ _).trans ?_
  have hb := add_le_add h₁ h₂
  have hc := certificateWeight_real_budget_two
  linarith

theorem normalizedInverse_eq_uSeq_div (R M : ℝ) (m : ℕ) :
    normalizedInverse R M m = uSeq R m / M := by
  unfold normalizedInverse uSeq
  ring

/-- Unconditional Bessel-free proof of `UniformLassalleEstimate`. -/
theorem uniform_estimate_unconditional : UniformLassalleEstimate := by
  obtain ⟨R, M, hlo, hhi, hM, hInv⟩ := bessel_free_inverse_bounds
  refine ⟨R, M, hlo, hhi, hM, ?_⟩
  intro k a hk ha hak c
  have hR₀ : 0 ≤ R := (by norm_num [rootLo] : (0 : ℝ) ≤ (rootLo : ℝ)).trans hlo
  have hab : a < 2 * k := by omega
  have hn : 0 < 2 * k := by omega
  have hx : c.offset ≤ a := by cases c <;> simp [Component.offset] <;> omega
  have hy : c.degree - c.offset ≤ 2 * k - a := by
    cases c <;> simp [Component.offset, Component.degree] <;> omega
  let A := bernsteinLayer R ((a : ℝ) / (2 * k : ℝ)) (1 / (2 * k : ℝ)) c
  let f (m : ℕ) : ℝ := normalizedInverse R M (k - m) * A m
  rw [scaledQuotientStencil_grouped R M k a ha hab hM.ne' c, approximant_eq_grouped]
  change |(∑ m ∈ Finset.range (k + 1), f m) - (∑ m ∈ Finset.range 15, A m)| ≤ 1 / 1000000
  rw [show k + 1 = 15 + (k - 14) by omega]
  apply lassalle_truncation_bound_two
  · intro m hm
    have hD := abs_bernsteinLayer_le hR₀ hhi hn (by omega : a ≤ 2 * k) c hx hy m (by omega)
    push_cast at hD
    have hE : |normalizedInverse R M (k - m) - 1| ≤ 32 * (1 / 2 : ℝ) ^ (k - m) := by
      rw [normalizedInverse_eq_uSeq_div]; exact (hInv (k - m)).2
    have hp : (1 / 2 : ℝ) ^ (k - m) ≤ (1 / 2 : ℝ) ^ 40 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have he : |normalizedInverse R M (k - m) - 1| ≤ 32 / 2 ^ 40 := by
      have hpow := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 32 by norm_num)
      refine hE.trans (hpow.trans_eq ?_)
      norm_num
    have hf : f m - A m = (normalizedInverse R M (k - m) - 1) * A m := by dsimp [f]; ring
    rw [hf, abs_mul]
    exact mul_le_mul he hD (abs_nonneg _) (by positivity)
  · intro m hm
    have hD := abs_bernsteinLayer_le hR₀ hhi hn (by omega : a ≤ 2 * k) c hx hy (15 + m) (by omega)
    push_cast at hD
    have hθ : |normalizedInverse R M (k - (15 + m))| ≤ 2 := by
      rw [normalizedInverse_eq_uSeq_div]; exact (hInv (k - (15 + m))).1
    unfold f
    rw [abs_mul]
    exact mul_le_mul hθ hD (abs_nonneg _) (by norm_num)

end LassalleRefinement
