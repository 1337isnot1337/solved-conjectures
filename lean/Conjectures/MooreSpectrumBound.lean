import Conjectures.MooreSpectrumBasic

namespace MooreGap.Spectrum
open Finset Matrix
noncomputable section

variable {V : Type} [Fintype V] [Nonempty V]

theorem row_bound {W : Matrix V V ℝ} {a r : ℝ} {x : V → ℝ}
    (hrow : ∀ u, ∑ v, |W u v - 1| = r)
    (ev : W *ᵥ x = a • x) (zero : ∑ v, x v = 0) (ne : x ≠ 0) : |a| ≤ r := by
  obtain ⟨u,_,top⟩ := exists_max_image univ (fun v => |x v|) univ_nonempty
  have pos : 0 < |x u| := by
    by_contra! bad
    exact ne (funext fun j => abs_nonpos_iff.mp ((top j (mem_univ _)).trans bad))
  have eq : a * x u = ∑ v, (W u v - 1) * x v := by
    simp only [sub_mul,one_mul,sum_sub_distrib,zero,sub_zero]
    exact (congrFun ev u).symm
  apply le_of_mul_le_mul_right _ pos
  rw [← abs_mul,eq]
  calc
    _ ≤ ∑ v, |(W u v - 1) * x v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, |W u v - 1| * |x u| := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (top j hj) (abs_nonneg _)
    _ = _ := by rw [← sum_mul,hrow]

end
end MooreGap.Spectrum
