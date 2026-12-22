import Conjectures.MooreKernelTrace
import Conjectures.MooreKernelBound

namespace MooreGap.Kernel
open Finset Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ} {M b : ℝ}

theorem trace_error (rows : ∀ i, ∑ j, |C i j| ≤ M) (hm : 1 ≤ M) (L : ℕ)
    (T : Matrix V V ℝ) (bound : ∀ i j, |T i j| ≤ b) :
    |Matrix.trace (T * H C M L)| ≤ Fintype.card V * b * (1 + 2^L) := by
  rw [trace_mul_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  calc
    _ ≤ ∑ i, |∑ j, H C M L i j * T j i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : V, (1 + 2^L)*b := by
      refine sum_le_sum fun i _ => ?_
      have hb : 0 ≤ b := (abs_nonneg _).trans (bound i i)
      calc
        _ ≤ ∑ j, |H C M L i j * T j i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |H C M L i j| * b := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (bound j i) (abs_nonneg _)
        _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row_bound rows hm L i) hb
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

end
end MooreGap.Kernel
