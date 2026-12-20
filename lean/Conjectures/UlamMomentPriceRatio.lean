import Conjectures.UlamMomentPowers

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

theorem Regime.cost_budget (h : Regime k m A R) (u : Units k n m r) (hK : K+1=k) :
    (1000000:ℝ)^K/(density A m * μ k n m) ≤ (n:ℝ)^(a k/6) := by
  have dp := h.density_pos u
  have mp := u.mp
  have lp := u.lp
  rw [div_eq_mul_inv,mul_inv]
  calc
    _ ≤ 1000000^K * (1000000*log n * (log n)^(2*k)) := by
      gcongr
      · exact h.density_inverse u
      · exact u.inv_mu
    _ = (1000000^(k-1)*1000000)*(log n)^(2*k+1) := by
      rw [show k-1=K by omega,pow_succ]
      ring
    _ ≤ _ := u.U

theorem Regime.single_budget (h : Regime k m A R) (u : Units k n m r) (hK : K+1=k) :
    (3*1000000^K)^2*(log n)^2*((density A m)⁻¹)^2*(μ k n m)⁻¹ ≤
      (n:ℝ)^(a k/3) := by
  have dp := h.density_pos u
  have mp := u.mp
  have lp := u.lp
  calc
    _ ≤ (3*1000000^K)^2*(log n)^2*(1000000*log n)^2*(log n)^(2*k) := by
      gcongr
      · exact h.density_inverse u
      · exact u.inv_mu
    _ = ((3*1000000^(k-1))^2*1000000^2)*(log n)^(2*k+4) := by
      rw [show k-1=K by omega,pow_add]
      ring
    _ ≤ _ := u.V

theorem Regime.single_decay (h : Regime k m A R) (u : Units k n m r)
    (hK : K+1=k) (j : Fin K) :
    (n:ℝ)^K * (3*log n*(density A m)⁻¹/s m) * (∏ i, colCost k n m j i) ≤
      (n:ℝ)^(-a k/3) := by
  have pn := u.np
  have bp := u.bp
  have sp := u.sp
  have dp := h.density_pos u
  have lp := u.lp
  have pv : 0 ≤ ∏ i, colCost k n m j i :=
    prod_nonneg fun _ _ => by unfold colCost; positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [← rpow_mul_natCast pn.le,u.single_formula hK]
  refine (mul_le_mul (h.single_budget u hK) (u.product_decay hK j)
    (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [← rpow_add pn]
  congr 1
  push_cast
  ring

end
end Ulam.Moment
