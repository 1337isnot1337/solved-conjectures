import Conjectures.CostelloCharacters

namespace Costello
open Finset
noncomputable section

open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

theorem inversion (f : ZMod q → ℝ) (x : ZMod q) :
    (∑ t, hat f t * chi t x) = (f x:ℂ) := by
  simp only [hat,← mean_mul',← mean_sum]
  have h (y : ZMod q) :
      (∑ t, (f y:ℂ) * chi (-t) y * chi t x) = if y = x then (f y:ℂ)*q else 0 := by
    have he (t : ZMod q) : chi (-t) y * chi t x = chi (x-y) t := by
      rw [chi,neg_mul,chi,chi,sub_mul,mul_comm x,mul_comm y,sub_eq_neg_add,
        AddChar.map_add_eq_mul]
    simp_rw [mul_assoc,he]
    rw [← mul_sum,sum_chi]
    simp only [sub_eq_zero,eq_comm (a:=x),mul_ite,mul_zero]
  simp_rw [h]
  rw [mean,sum_ite_eq',ite_eq_left (mem_univ _),mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]

theorem parseval (f : ZMod q → ℝ) : ∑ t, ‖hat f t‖^2 = avg (fun x => f x ^ 2) := by
  apply Complex.ofReal_injective
  have h (t : ZMod q) : ((‖hat f t‖^2:ℝ):ℂ) = hat f t * conj (hat f t) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hstar (t : ZMod q) : conj (hat f t) = mean fun x => chi t x * (f x:ℂ) := by
    simp only [hat,mean,map_div₀,map_sum,map_mul,Complex.conj_ofReal,chi_star,neg_neg,
      map_natCast,mul_comm (chi _ _)]
  rw [Complex.ofReal_sum,avg_cast]
  simp_rw [h,hstar,← mean_mul,← mean_sum]
  apply congrArg mean
  funext x
  simp_rw [← mul_assoc]
  rw [← sum_mul,inversion,Complex.ofReal_pow,sq]

theorem energy_le {f : ZMod q → ℝ} (h : UnitRange f) : ∑ t, ‖hat f t‖^2 ≤ 1 := by
  rw [parseval]
  exact avg_le fun x => pow_le_one₀ (h x).1 (h x).2

end
end Costello
