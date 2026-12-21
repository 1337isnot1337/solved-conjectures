import Conjectures.MooreKernelLarge

namespace MooreGap.Kernel
open Finset Real
noncomputable section

theorem total {V : Type} [Fintype V] {M : ℝ} {L : ℕ} (x : V → ℝ)
    (upper : ∀ i, |x i| ≤ M)
    (prod : 1 ≤ ∏ i ∈ univ.filter (fun i => x i ≠ 0), |x i|)
    (hm : 1 ≤ M) (hL : (2*M)^8 ≤ (L:ℝ)) :
    3/4*(1 - exp (-4))*((univ.filter (fun i => x i ≠ 0)).card:ℝ) ≤
      ∑ i, weight M L (x i) := by
  let S := univ.filter fun i => x i ≠ 0
  let T := S.filter fun i => delta M ≤ |x i|
  have h : 3*(S.card:ℝ) ≤ 4*T.card := by
    exact_mod_cast count_large S x hm (fun i _ => upper i) prod
  calc
    _ = 3*S.card/4 * (1 - exp (-4)) := by unfold S; ring
    _ ≤ (T.card:ℝ) * (1 - exp (-4)) := mul_le_mul_of_nonneg_right
      (by linarith only [h]) (by linarith only [exp_small])
    _ = ∑ _i ∈ T, (1 - exp (-4)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, weight M L (x i) := sum_le_sum fun i hi =>
      weight_large hm hL (upper i) (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ T)
      fun i _ _ => (weight_bounds hm L (upper i)).1

end
end MooreGap.Kernel
