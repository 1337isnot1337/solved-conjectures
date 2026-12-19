import Conjectures.CostelloEmbedding

namespace Costello
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def displacement (a : I → ℤ) (p : I) (z : I → Fin m) (i : I) :=
  a p * ((z i).val+1:ℤ) - if i = p then OddEquation.value a z else 0

theorem displacement_kernel (a : I → ℤ) (p : I) (z : I → Fin m) :
    ∑ i, a i * displacement a p z i = 0 := by
  simp only [displacement,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true]
  rw [OddEquation.value,mul_sum,← sum_sub_distrib]
  exact sum_eq_zero fun i _ => by ring

theorem displacement_bound (a : I → ℤ) (p : I) (z : I → Fin m) (i : I) :
    |displacement a p z i| ≤ 2 * (mass a:ℤ) * m := by
  have hh : |a p| ≤ (mass a:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast coeff_le a p
  have hu : |a p * ((z i).val+1:ℤ)| ≤ (mass a:ℤ)*m := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((z i).val+1:ℤ))]
    exact mul_le_mul hh (by exact_mod_cast (z i).isLt) (by positivity) (by positivity)
  unfold displacement
  refine (abs_sub _ _).trans ?_
  split
  · linarith [value_bound a z]
  · rw [abs_zero];linarith [abs_nonneg (a p * ((z i).val+1:ℤ))]

def stretch (a : I → ℤ) (n : ℕ) := (2*mass a+1)*(n+1)

def point (a : I → ℤ) (p : I) (x : I → Fin n) (z : I → Fin m) (i : I) : ℤ :=
  (2*(mass a:ℤ)+1)*m*((x i).val+1:ℤ) + displacement a p z i

theorem point_valid (a : I → ℤ) (p : I) (x : I → Fin n) (z : I → Fin m) (i : I) :
    1 ≤ point a p x z i ∧ point a p x z i ≤ ((stretch a n * m:ℕ):ℤ) := by
  have hm : (1:ℤ) ≤ m := by have := (z i).isLt;omega
  have hi : (1:ℤ) ≤ (x i).val+1 := by omega
  have hj : (x i).val+1 ≤ (n:ℤ) := by have := (x i).isLt;omega
  have hp : 0 ≤ (2*(mass a:ℤ)+1)*m := by positivity
  obtain ⟨hl,hu⟩ := abs_le.mp (displacement_bound a p z i)
  unfold point stretch
  push_cast
  constructor
  · linarith [mul_le_mul_of_nonneg_left hi hp]
  · linarith [mul_le_mul_of_nonneg_left hj hp]

end
end Costello
