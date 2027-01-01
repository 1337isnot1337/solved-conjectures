import HookFiveDivisors

/-! # Transferring the weighted convolution estimate to coefficients -/

namespace HookAudit.Forms.Window
open Finset Formula

variable {p K : ℕ}

private theorem rich_scalar {u v x k w : ℤ} (hp : 0 < u) (hk : 0 ≤ k)
    (cap : 20*k ≤ u*u) (loss : u*x ≤ 6*v^2) (gain : 6*u*v^2 ≤ 5*w) :
    4*k*x ≤ w := by
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [mul_le_mul_of_nonneg_left loss hk,
    mul_le_mul_of_nonneg_right cap (sq_nonneg v),mul_le_mul_of_nonneg_left gain hp.le]

theorem rich_test (n d : ℕ) (big : 71 ≤ p) (side : d = 0 ∨ 142 ≤ p)
    (scale : 20*K ≤ p*p) (i : ℕ) :
    (4*(K:ℤ)) * (2*rich p d i - 4*kernelLog n p d i) ≤ conv (rich p d) (rich p d) i := by
  rcases le_or_gt i p with le|lt
  · refine (mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ 4*(K:ℤ))
      (rich_low n d le)).trans ?_
    exact sum_nonneg fun j _ => mul_nonneg (rich_nonneg p d j) (rich_nonneg p d _)
  exact rich_scalar (u := (p:ℤ)) (v := (i:ℤ)) (by omega) (by omega)
    (by exact_mod_cast scale) (rich_high n d (by omega) lt) (rich_square big side lt)

theorem rich_positive (n d : ℕ) (big : 71 ≤ p) (side : d = 0 ∨ 142 ≤ p)
    (scale : 20*K ≤ p*p) :
    ∃ A : Seq, factors (second p d) A = factors ((numbers n).drop p) HookAudit.start ∧
      ∀ i ≤ K, 0 ≤ A i := by
  have pd : ∀ j ∈ second p d, 0 < j :=
    fun j m => numbers_pos _ _ (List.erase_subset (List.erase_subset m))
  have pn : ∀ j ∈ (numbers n).drop p, 0 < j :=
    fun j m => numbers_pos _ _ (List.mem_of_mem_drop m)
  obtain ⟨A,product⟩ := divide_factors pd (factors ((numbers n).drop p) HookAudit.start)
  obtain ⟨const,step⟩ := recurrence pd pn product
  have h := conv_induction (a := A) (b := rich p d) (c := kernelLog n p d)
    (by omega) (rich_nonneg p d) (by simp [rich,logSum_zero])
    (by simp [kernelLog,logSum_zero]) (fun i _ => congrFun step i)
    (fun i _ => rich_test n d big side scale i)
  exact ⟨A,product,fun i m => (h i m).1⟩

end HookAudit.Forms.Window
