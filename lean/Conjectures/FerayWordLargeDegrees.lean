import Conjectures.FerayWordColumnEnergy

/-! Discard the entire high-degree tail of Féray's signed remainder
using only the column energies of the two typical permutations. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- Cauchy–Schwarz for the two columns used in the actual product. -/
theorem typical_column_product (hn : 2 ≤ n) {c : S n} (hc : c ∈ typical n) :
    (∑ i : IrredChar (S n), ‖i.val (c^2)‖ * ‖i.val c‖) ≤
      (n : ℝ) ^ (6 * Real.logb 2 n) := by
  have he : (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n := by
    simpa [typical, exceptional] using hc
  have hs : (cycleCount (c ^ 2) : ℝ) ≤ 2 * cycleCount c := by exact_mod_cast cycleCount_square_le c
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < (n : ℝ) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : IrredChar (S n) => ‖i.val (c^2)‖) (fun i => ‖i.val c‖)).trans
  apply (mul_le_mul (column_energy_le (c^2)) (column_energy_le c)
    (by positivity) (by positivity)).trans
  rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul_natCast hp.le]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)

/-- Above this dimension, neither asymptotic character growth nor
a reciprocal-dimension estimate is needed. -/
def largeCutoff (n : ℕ) : ℝ := (n : ℝ) ^ (6 * Real.logb 2 n) * (n : ℝ)^2

private theorem large_product (hn : 2 ≤ n) {c : S n} (hc : c ∈ typical n)
    (s : Finset (IrredChar (S n)))
    (hs : ∀ i ∈ s, largeCutoff n ≤ (Module.finrank ℂ i.rep : ℝ)) :
    (∑ i ∈ s, ‖i.val (c^2)‖ * ‖i.val c‖ / (Module.finrank ℂ i.rep : ℝ)) ≤
      1 / (n : ℝ)^2 := by
  have hd : 0 < largeCutoff n := by unfold largeCutoff; positivity
  calc
    _ ≤ ∑ i ∈ s, ‖i.val (c^2)‖ * ‖i.val c‖ / largeCutoff n :=
      Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_left (by positivity) hd (hs i hi)
    _ ≤ (n : ℝ) ^ (6 * Real.logb 2 n) / largeCutoff n := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; positivity)).trans (typical_column_product hn hc)) hd.le
    _ = _ := by
      have hx : 0 < (n : ℝ) ^ (6 * Real.logb 2 n) := by positivity
      unfold largeCutoff
      field_simp

theorem large_moment_sum (hn : 2 ≤ n) (s : Finset (IrredChar (S n)))
    (hh : ∀ i ∈ s, higherMode i) (hs : ∀ i ∈ s, largeCutoff n ≤ (Module.finrank ℂ i.rep : ℝ)) :
    (∑ i ∈ s, ‖characterMoment typicalResidual i‖) ≤ 1 / (n : ℝ)^2 := by
  apply (Finset.sum_le_sum (fun i hi =>
    moment_norm_le_average hn (hh i hi).2.1 (hh i hi).1)).trans
  rw [← Finset.sum_div, Finset.sum_comm]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (S n))).mpr
  have hcard : ((typical n).card : ℝ) ≤ Fintype.card (S n) := by
    exact_mod_cast (Finset.card_le_univ (typical n))
  calc
    _ ≤ ∑ _ ∈ typical n, 1 / (n : ℝ)^2 := Finset.sum_le_sum fun _ hc => large_product hn hc s hs
    _ = 1 / (n : ℝ)^2 * (typical n).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)


end
end FerayConjugatePowerWord.Mixture
