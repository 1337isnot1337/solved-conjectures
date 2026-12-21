import Conjectures.MooreKernelBasic

/-! Counting eigenvalues above the threshold by comparison of powers. -/

namespace MooreGap.Kernel
open Finset
noncomputable section

def delta (M : ℝ) := ((2*M)^3)⁻¹

theorem count_large {V : Type} (S : Finset V) (x : V → ℝ)
    {M : ℝ} (hm : 1 ≤ M) (upper : ∀ i ∈ S, |x i| ≤ M)
    (prod : 1 ≤ ∏ i ∈ S, |x i|) :
    3*S.card ≤ 4*(S.filter (fun i => delta M ≤ |x i|)).card := by
  let T := S.filter fun i => delta M ≤ |x i|
  let B := S.filter fun i => ¬ delta M ≤ |x i|
  have hm' : 1 < 2*M := by linarith
  have pos : 0 < 2*M := by linarith
  have t : (∏ i ∈ T, |x i|) ≤ (2*M)^T.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun i hi => (upper i (mem_filter.mp hi).1).trans (by linarith)
  have b : (∏ i ∈ B, |x i|) ≤ delta M ^ B.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun _ hi => (lt_of_not_ge (mem_filter.mp hi).2).le
  have p : 1 ≤ (2*M)^T.card * delta M ^ B.card := by
    rw [← prod_filter_mul_prod_filter_not S (fun i => delta M ≤ |x i|)] at prod
    exact prod.trans (mul_le_mul t b (prod_nonneg fun _ _ => abs_nonneg _)
      (pow_nonneg pos.le _))
  rw [delta,inv_pow,← pow_mul,← div_eq_mul_inv,one_le_div (pow_pos pos _)] at p
  have h := (pow_le_pow_iff_right₀ hm').mp p
  have cnt : T.card + B.card = S.card := card_filter_add_card_filter_not _
  change 3 * S.card ≤ 4*T.card
  omega

end
end MooreGap.Kernel
