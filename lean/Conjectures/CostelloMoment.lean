import Conjectures.CostelloTransport
import Conjectures.CostelloGrowth

namespace Costello
open Finset
noncomputable section

open scoped ComplexConjugate
variable {q p : ℕ} [NeZero q] [NeZero p] {s : Finset (ZMod q)} (F : s → ZMod p)

theorem factor_mean (u : ZMod q) (v : ZMod p) :
    mean (fun x => mean fun y =>
      (chi (-u) x * chi v y)*(chi 1 x * chi (-1) y)) =
      if u = 1 ∧ v = 1 then (1:ℂ) else 0 := by
  have h (x : ZMod q) (y : ZMod p) :
      (chi (-u) x * chi v y)*(chi 1 x * chi (-1) y) =
        chi 1 x * chi (-u) x * (chi v y * chi (-1) y) := by ring
  simp_rw [h,mean_mul,ortho]
  rw [mean_mul',ortho]
  by_cases hu : u = 1 <;> by_cases hv : v = 1 <;> simp [hu,hv,Ne.symm]

theorem kernel_moment {I : Type} {a : I → ℤ} (hp : Preserves a s F) :
    mean (fun x => mean fun y =>
      (kernel F x y:ℂ)*(chi 1 x * chi (-1) y)) = (corr s 1:ℂ) := by
  simp only [kernel_cast,div_mul_eq_mul_div,sum_mul]
  simp only [div_eq_mul_inv,mean_mul',mean_sum,factor_mean]
  have h (u : s × s) : leftFreq u = 1 ∧ rightFreq F u = 1 ↔ leftFreq u = 1 :=
    ⟨And.left,fun hu => ⟨hu,hp.one _ _ hu⟩⟩
  rw [corr,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp only [h,sum_boole,div_eq_mul_inv]
  rfl

theorem mean_star (f : ZMod q → ℂ) : mean (fun x => conj (f x)) = conj (mean f) := by
  simp [mean]

theorem chord (x : ZMod q) (y : ZMod p) :
    ((‖chi 1 x - chi 1 y‖^2:ℝ):ℂ) =
      2 - chi 1 x * chi (-1) y - conj (chi 1 x * chi (-1) y) := by
  have h (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hx : chi 1 x * conj (chi 1 x) = 1 := by rw [← h,chi_norm];norm_num
  have hy : chi 1 y * conj (chi 1 y) = 1 := by rw [← h,chi_norm];norm_num
  rw [h,map_sub,← chi_star,map_mul,starRingEnd_self_apply]
  linear_combination hx + hy

theorem distance_mean {I : Type} {a : I → ℤ} (hs : s.Nonempty) (hp : Preserves a s F) :
    avg (fun x => avg fun y => kernel F x y * ‖chi 1 x - chi 1 y‖^2) = 2 - 2*corr s 1 := by
  apply Complex.ofReal_injective
  have ht (x : ZMod q) : mean (fun y => (kernel F x y:ℂ)) = 1 := by
    rw [← avg_cast,kernel_out F hs hp.injective,Complex.ofReal_one]
  have h (x : ZMod q) (y : ZMod p) (z : ℂ) :
      (kernel F x y:ℂ) * (2-z-conj z) =
      (kernel F x y:ℂ)*2 - (kernel F x y:ℂ)*z - conj ((kernel F x y:ℂ)*z) := by
    rw [map_mul,Complex.conj_ofReal];ring
  simp only [avg_cast,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_ofNat,chord,h,mean_sub,mean_star,mean_mul',ht,
    one_mul,mean_const,kernel_moment F hp,Complex.conj_ofReal]
  ring

end
end Costello
