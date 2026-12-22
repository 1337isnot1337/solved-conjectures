import Conjectures.MooreKernelWeights
import Conjectures.MooreKernelProduct

namespace MooreGap.Kernel
open Finset Matrix Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ} {M : ℝ} {L : ℕ}

theorem trace_H (hC : C.IsHermitian) (M : ℝ) (L : ℕ) :
    Matrix.trace (H C M L) = ∑ i, weight M L (hC.eigenvalues i) := by
  let U : Matrix V V ℝ := hC.eigenvectorUnitary
  let D := diagonal (fun i => weight M L (hC.eigenvalues i))
  have calcU : H C M L * U = U * D := by
    ext v i
    have eq := congrFun (mul_H (Spectrum.eigen hC i) M L) v
    unfold D
    rw [mul_diagonal,mul_comm (U v i)]
    exact eq
  have uu : U * star U = 1 := Unitary.coe_mul_star_self _
  have uu' : star U * U = 1 := Unitary.coe_star_mul_self _
  calc
    _ = Matrix.trace (H C M L * U * star U) := by rw [Matrix.mul_assoc,uu,Matrix.mul_one]
    _ = Matrix.trace (star U * (U * D)) := by rw [calcU,trace_mul_comm]
    _ = Matrix.trace D := by rw [← Matrix.mul_assoc,uu',Matrix.one_mul]
    _ = _ := trace_diagonal _

theorem eigen_bound (hC : C.IsHermitian) (rows : ∀ i, ∑ j, |C i j| ≤ M)
    (i : V) : |hC.eigenvalues i| ≤ M := by
  let x := Spectrum.column hC i
  have ne : x ≠ 0 := by
    intro h
    apply hC.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun h j
  obtain ⟨u,_,top⟩ := exists_max_image univ (fun v => |x v|) ⟨i,mem_univ _⟩
  have pos : 0 < |x u| := by
    by_contra! bad
    exact ne (funext fun j => abs_nonpos_iff.mp ((top j (mem_univ _)).trans bad))
  have eq : hC.eigenvalues i * x u = ∑ v, C u v * x v :=
    (congrFun (Spectrum.eigen hC i) u).symm
  apply le_of_mul_le_mul_right _ pos
  rw [← abs_mul,eq]
  calc
    _ ≤ ∑ v, |C u v * x v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, |C u v| * |x u| := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (top j hj) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (rows u) pos.le

theorem trace_strong (hC : C.IsHermitian) (integ : ∀ i j, ∃ n : ℤ, C i j = (n:ℝ))
    (rows : ∀ i, ∑ j, |C i j| ≤ M) (hm : 1 ≤ M) (hL : (2*M)^8 ≤ (L:ℝ)) :
    3/4*(1 - exp (-4))*(C.rank:ℝ) ≤ Matrix.trace (H C M L) := by
  rw [trace_H hC,hC.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  exact total _ (eigen_bound hC rows) (eigen_product hC integ) hm hL

theorem trace_lower (hC : C.IsHermitian) (integ : ∀ i j, ∃ n : ℤ, C i j = (n:ℝ))
    (rows : ∀ i, ∑ j, |C i j| ≤ M) (hm : 1 ≤ M) (hL : (2*M)^8 ≤ (L:ℝ)) :
    73/100*(C.rank:ℝ) ≤ Matrix.trace (H C M L) :=
  (mul_le_mul_of_nonneg_right (by linarith only [exp_small]) (Nat.cast_nonneg _)).trans
    (trace_strong hC integ rows hm hL)

theorem trace_strict (hC : C.IsHermitian) (integ : ∀ i j, ∃ n : ℤ, C i j = (n:ℝ))
    (rows : ∀ i, ∑ j, |C i j| ≤ M) (hm : 1 ≤ M) (hL : (2*M)^8 ≤ (L:ℝ))
    (hr : 0 < C.rank) : 73/100*(C.rank:ℝ) < Matrix.trace (H C M L) :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith only [exp_small])
    (Nat.cast_pos.mpr hr)) (trace_strong hC integ rows hm hL)

end
end MooreGap.Kernel
