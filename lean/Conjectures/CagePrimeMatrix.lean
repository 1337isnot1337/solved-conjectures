import Conjectures.CageGraphBasic
import Conjectures.MooreJointMatrix
import Conjectures.MooreKernelTrace

/-! Principal and residual bounds for the full adjacency spectrum.
Only one copy of the regular degree is singled out. -/

namespace MooreGap.Cage.Prime
open Finset Matrix Spectrum
noncomputable section

variable {V : Type} [Fintype V]

private theorem residual {W : Matrix V V ℝ} {a r b : ℝ} {x : V → ℝ}
    (rows : ∀ u, ∑ v, |b - W u v| ≤ r)
    (ev : W *ᵥ x = a • x) (zero : ∑ v, x v = 0) (ne : x ≠ 0) :
    |a| ≤ r := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  obtain ⟨u,_,top⟩ := exists_max_image univ (fun v => |x v|) ⟨i,mem_univ _⟩
  have pos : 0 < |x u| := (abs_pos.mpr hi).trans_le (top i (mem_univ i))
  have eq : a * x u = ∑ v, (W u v - b) * x v := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,zero,mul_zero,sub_zero]
    exact (congrFun ev u).symm
  apply le_of_mul_le_mul_right _ pos
  rw [← abs_mul,eq]
  calc
    _ ≤ ∑ v, |(W u v - b) * x v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, |b - W u v| * |x u| := by
      refine sum_le_sum fun v hv => ?_
      rw [abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (top v hv) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (rows u) pos.le

variable [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d m : ℕ}

theorem rows (hg : Graph.Data G d m) (u : V) :
    ∑ v, G.adjMatrix ℝ u v = (d:ℝ) := by
  simpa only [Matrix.mulVec_apply_eq_sum,Function.const_apply,mul_one] using
    SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (v := u) (a := (1:ℝ)) hg.regular

theorem eig_bound (hg : Graph.Data G d m) (h : (G.adjMatrix ℝ).IsHermitian)
    (i : V) : |h.eigenvalues i| ≤ (d:ℝ) := by
  refine Kernel.eigen_bound h (fun u => ?_) i
  rw [← rows hg u]
  refine sum_le_sum fun v _ => ?_
  simp only [SimpleGraph.adjMatrix_apply]
  split <;> simp

theorem other (hg : Graph.Data G d m) (h : (G.adjMatrix ℝ).IsHermitian)
    {a v : V} (ha : mass h a ≠ 0) (ne : v ≠ a) :
    |((d:ℝ) + h.eigenvalues v) * Roots.P ((d:ℝ)-1) m (h.eigenvalues v)| ≤
      d * Graph.slack d m := by
  obtain ⟨x,ev,zero,nx⟩ := zero_sum h (rows hg) ha ne
  refine residual hg.error ?_ zero nx
  rw [← mulVec_mulVec,mul_walk ev,mulVec_smul,add_mulVec,smul_mulVec,
    one_mulVec,ev,← add_smul,smul_smul,mul_comm]

theorem moment (hg : Graph.Data G d m) (h : (G.adjMatrix ℝ).IsHermitian)
    (j : ℕ) (le : j ≤ m) :
    ∑ i, Roots.P ((d:ℝ)-1) j (h.eigenvalues i) =
      (Fintype.card V:ℝ) * (if Even j then 1 else 0) := by
  have ev (i : V) := mul_walk (eigen h i) ((d:ℝ)-1) j
  rw [← Joint.trace h ev]
  simp only [Matrix.trace,diag_apply,hg.diag j le,sum_const,card_univ,nsmul_eq_mul]

end
end MooreGap.Cage.Prime
