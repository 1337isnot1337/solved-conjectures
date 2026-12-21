import Conjectures.CageLogPoint

/-! Summing the majorant and its outlier term against the given moments. -/
namespace MooreGap.Cage.Log
open Roots Finset Real
noncomputable section

variable {V : Type} [Fintype V] {x : V → ℝ} {m : ℕ} {z : ℝ}

theorem poly_sum
    (tr : ∀ i : ℕ, 2*i ≤ m →
      (∑ v, p (2*i) (x v)) = (Fintype.card V:ℝ) * (z⁻¹)^i)
    {a : ℕ → ℝ} {M : ℕ} (hM : 2*M ≤ m)
    (cost : (∑ i ∈ range M, a i * (z⁻¹)^i) ≤ 1/16) :
    ∑ v, poly a M (x v) ≤ (Fintype.card V:ℝ) * (1/16) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _))
  unfold poly
  rw [sum_comm,mul_sum]
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  rw [← mul_sum,tr i (by have := mem_range.mp hi; omega)]
  ring

theorem square_sum (hz : 2 ≤ z)
    (tr : ∀ i : ℕ, 2*i ≤ m →
      (∑ v, p (2*i) (x v)) = (Fintype.card V:ℝ) * (z⁻¹)^i)
    {j : ℕ} (hj : 2*j ≤ m) :
    ∑ v, p j (x v) ^ 2 ≤ (Fintype.card V:ℝ) * 2 := by
  have hp : 0 < z := by linarith
  have h := geom_le (by positivity : 0 ≤ z⁻¹)
    (by rw [inv_eq_one_div]; gcongr) (j+1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  simp_rw [← even_sum]
  rw [sum_comm,mul_sum]
  exact le_of_eq (sum_congr rfl fun i hi => tr i (by have := mem_range.mp hi; omega))

theorem zero_budget {C N Z : ℝ} (hc : 0 ≤ C) (hZ : 0 ≤ Z)
    (hm : 100000 * (C+1) ≤ (m:ℝ)) (small : Z*((m:ℝ)+1) ≤ N) :
    Z*C ≤ N / 1000 := by
  have h : 1000*C ≤ (m:ℝ)+1 := by linarith
  linarith [mul_le_mul_of_nonneg_left h hZ]

theorem saving_large {N B : ℝ} (hz : 2 ≤ z) (hn : 0 < N)
    (large : 256.5*N ≤ ((m:ℝ)+1)*B) :
    N*(128*log z) + N*(1/16) + N*2/1000 + N/1000 < B*saving m z := by
  have h := log_lower hz
  unfold saving
  linarith [mul_le_mul_of_nonneg_right large (show 0 ≤ log z by linarith),
    mul_le_mul_of_nonneg_left h hn.le]

end
end MooreGap.Cage.Log
