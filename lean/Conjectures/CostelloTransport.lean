import Conjectures.CostelloKernel

namespace Costello
open Finset
noncomputable section

open scoped ComplexConjugate
variable {q p : ℕ} [NeZero q] [NeZero p] {s : Finset (ZMod q)} (F : s → ZMod p)

def transport (f : ZMod q → ℝ) (y : ZMod p) := avg fun x => f x * kernel F x y

theorem transport_add (f g : ZMod q → ℝ) :
    transport F (fun x => f x + g x) = fun y => transport F f y + transport F g y := by
  funext y
  simp only [transport,add_mul,avg_add]

theorem transport_unit (hs : s.Nonempty) {f : ZMod q → ℝ} (hf : UnitRange f) :
    UnitRange (transport F f) := by
  intro y
  refine ⟨avg_nonneg fun x => mul_nonneg (hf x).1 (kernel_nonneg _ _ _),?_⟩
  exact (avg_mono fun x => mul_le_of_le_one_left (kernel_nonneg F x y) (hf x).2).trans
    (kernel_in F hs y).le

theorem transport_cast (f : ZMod q → ℝ) (y : ZMod p) :
    (transport F f y:ℂ) =
      (∑ u : s × s, hat f (leftFreq u) * chi (rightFreq F u) y)/(s.card:ℂ) := by
  rw [transport,avg_cast]
  simp only [Complex.ofReal_mul,kernel_cast,div_eq_mul_inv,← mul_assoc,mul_sum,
    mean_mul',mean_sum]
  rfl

theorem transport_hat (f : ZMod q → ℝ) (t : ZMod p) :
    hat (transport F f) t =
      (∑ u : s × s, if rightFreq F u = t then hat f (leftFreq u) else 0) / (s.card:ℂ) := by
  rw [hat]
  simp only [transport_cast,div_mul_eq_mul_div,sum_mul]
  simp only [div_eq_mul_inv,mean_mul',mean_sum]
  congr 1
  apply sum_congr rfl
  intro u _
  simp_rw [mul_assoc]
  rw [mean_mul,ortho,mul_ite,mul_one,mul_zero]

end
end Costello
