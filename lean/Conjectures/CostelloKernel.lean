import Conjectures.CostelloCharacters
import Conjectures.CostelloTests

namespace Costello
open Finset
noncomputable section

open scoped ComplexConjugate
variable {q p : ℕ} [NeZero q] [NeZero p] {s : Finset (ZMod q)} (F : s → ZMod p)

/-- A positive coupling of uniform measures on the two groups. -/
def kernel (x : ZMod q) (y : ZMod p) :=
  ‖∑ u : s, chi (-u.val) x * chi (F u) y‖^2 / s.card

theorem kernel_nonneg (x : ZMod q) (y : ZMod p) : 0 ≤ kernel F x y := by
  unfold kernel;positivity

def leftFreq (u : s × s) := u.1.val - u.2.val
def rightFreq (u : s × s) := F u.1 - F u.2

theorem kernel_cast (x : ZMod q) (y : ZMod p) :
    (kernel F x y:ℂ) =
    (∑ u : s × s, chi (-leftFreq u) x * chi (rightFreq F u) y) / (s.card:ℂ) := by
  rw [kernel,Complex.ofReal_div,Complex.ofReal_natCast,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,map_sum,sum_mul,Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [leftFreq,rightFreq,neg_add,sub_eq_add_neg,chi_add,map_mul,chi_star,neg_neg]
  ring

theorem kernel_out (hs : s.Nonempty) (hf : Function.Injective F) (x : ZMod q) :
    avg (kernel F x) = 1 := by
  apply Complex.ofReal_injective
  rw [avg_cast,Complex.ofReal_one]
  simp only [kernel_cast,div_eq_mul_inv,mean_mul',mean_sum,mean_mul,mean_chi]
  have h (u v : s) :
      chi (-leftFreq (u,v)) x * (if rightFreq F (u,v) = 0 then (1:ℂ) else 0) =
        if u = v then 1 else 0 := by
    simp only [leftFreq,rightFreq,sub_eq_zero,hf.eq_iff]
    split
    · rename_i e;subst v;simp
    · simp
  rw [Fintype.sum_prod_type]
  simp only [h,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_coe,
    nsmul_eq_mul,mul_one]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne')

theorem kernel_in (hs : s.Nonempty) (y : ZMod p) :
    avg (fun x => kernel F x y) = 1 := by
  apply Complex.ofReal_injective
  rw [avg_cast,Complex.ofReal_one]
  simp only [kernel_cast,div_eq_mul_inv,mean_mul',mean_sum,mean_chi]
  have h (u v : s) :
      (if -leftFreq (u,v) = 0 then (1:ℂ) else 0) * chi (rightFreq F (u,v)) y =
        if u = v then 1 else 0 := by
    simp only [leftFreq,rightFreq,neg_eq_zero,sub_eq_zero,Subtype.val_inj]
    split
    · rename_i e;subst v;simp
    · simp
  rw [Fintype.sum_prod_type]
  simp only [h,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_coe,
    nsmul_eq_mul,mul_one]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne')

end
end Costello
