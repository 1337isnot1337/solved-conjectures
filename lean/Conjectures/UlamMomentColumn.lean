import Conjectures.UlamMomentUnits

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

def costExp (k : ℕ) (j i : Fin K) : ℝ := if i = j then -a k else 2*b k

def colCost (k n m : ℕ) (j i : Fin K) := 1000000 * (n:ℝ)^costExp k j i / B n m

theorem cost_le (hk : 4 ≤ k) (j i : Fin K) : costExp k j i ≤ 1/8 := by
  obtain ⟨ha,ha',_,hb,_⟩ := exponents hk
  unfold costExp
  split <;> linarith

theorem costExp_sum (hk : 4 ≤ k) (hK : K+1=k) (j : Fin K) :
    ∑ i, costExp k j i ≤ -(a k/2) := by
  have e (i : Fin K) :
      costExp k j i = 2*b k - (if i = j then 2*b k+a k else 0) := by
    unfold costExp
    split <;> ring
  simp only [e,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,sum_ite_eq',mem_univ,↓reduceIte]
  have kk : (K:ℝ)+1 = k := by exact_mod_cast hK
  obtain ⟨_,_,bp,_,z⟩ := exponents hk
  rw [← kk] at z
  linarith

theorem Units.target_small (u : Units k n m r) (hK : K+1=k) (j i : Fin K) :
    4*((K:ℝ)+1)*r^2*colCost k n m j i ≤ 1 := by
  have bp := u.bp
  have np := u.np
  have lp := u.lp
  have kk : (K:ℝ)+1 = k := by exact_mod_cast hK
  rw [kk,colCost,← mul_div_assoc,div_le_one bp]
  calc
    _ ≤ 4*(k:ℝ)*(20*log n)^2*(1000000*(n:ℝ)^(1/8:ℝ)) := by
      gcongr
      · exact u.order
      · exact u.big.le
      · exact cost_le u.km _ _
    _ = (4*(k:ℝ)*20^2*1000000)*(log n)^2*(n:ℝ)^(1/8:ℝ) := by ring
    _ ≤ (n:ℝ)^(1/8:ℝ)*(n:ℝ)^(1/8:ℝ) := mul_le_mul_of_nonneg_right u.target (by positivity)
    _ ≤ _ := by rw [← rpow_add np,show (1:ℝ)/8+1/8=1/4 by norm_num]; exact u.base

end
end Ulam.Moment
