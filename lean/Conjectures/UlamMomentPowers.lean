import Conjectures.UlamMomentInitial
import Conjectures.UlamMomentColumn

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

theorem Units.row_formula (u : Units k n m r) (hK : K+1=k) (A : Link n) :
    (n:ℝ)^(2*K)*(A.card:ℝ)⁻¹*(∏ _i : Fin K, 1000000/(B n m)^2) =
      (1000000:ℝ)^K / (density A m * μ k n m) := by
  have sp := u.sp
  have np := u.np
  have dp : 0 < p n m := by have := u.positive; unfold p; positivity
  rw [prod_const,card_univ,Fintype.card_fin,B_sq,div_pow,mul_pow,pow_mul,μ,
    show k-1 = K by omega,density,← mul_assoc,div_mul_cancel₀ _ (sq_pos_of_pos sp).ne']
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_inv]
  field_simp

theorem Units.single_formula (u : Units k n m r) (hK : K+1=k) (A : Link n) (j : Fin K) :
    ((n:ℝ)^K * (3*log n*(density A m)⁻¹/s m) * (∏ i, colCost k n m j i))^2 =
      (3*1000000^K)^2*(log n)^2*((density A m)⁻¹)^2*(μ k n m)⁻¹ *
        ((n:ℝ)^(∑ i, costExp k j i))^2 := by
  have sp := u.sp
  have np := u.np
  have dp : 0 < p n m := by have := u.positive; unfold p; positivity
  simp only [colCost,prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← rpow_sum_of_pos np]
  rw [mul_pow,mul_pow,div_pow,div_pow,pow_right_comm (B n m),pow_right_comm (n:ℝ),B_sq,
    mul_pow ((n:ℝ)^2),μ,show k-1 = K by omega]
  field_simp

theorem Units.product_decay (u : Units k n m r) (hK : K+1=k) (j : Fin K) :
    ((n:ℝ)^(∑ i, costExp k j i))^2 ≤ (n:ℝ)^(-a k) := by
  rw [← rpow_mul_natCast u.np.le]
  apply rpow_le_rpow_of_exponent_le u.big.le
  push_cast
  linarith [costExp_sum u.km hK j]

end
end Ulam.Moment
