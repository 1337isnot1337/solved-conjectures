import Conjectures.UlamMomentRows
import Conjectures.UlamMomentSpecial
import Conjectures.UlamMomentPriceRatio

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

theorem Regime.budget (h : Regime k m A R) (u : Units k n m r) (hK : K+1=k) :
    ∃ j : Fin K, Budget A R r (A.card:ℝ)⁻¹ (3*log n*(density A m)⁻¹/s m)
      (fun _ => 1000000/(B n m)^2) (colCost k n m j)
      ((n:ℝ)^(-(a k/2))) ((n:ℝ)^(-(a k/5))) := by
  obtain ⟨j,hj⟩ := h.regular u
  have np := u.np
  have ap := (exponents u.km).1
  exact ⟨j, Nat.cast_pos.mp np, u.fit, h.limits u, h.limit_small u hK, h.active u,
    hj, u.target_small hK j, by positivity, rpow_le_one_of_one_le_of_nonpos u.big.le
      (by linarith), by positivity, ⟨j,h.cross u j⟩, h.rare_rows u⟩

theorem Regime.double_decay (h : Regime k m A R) (u : Units k n m r) (hK : K+1=k) :
    ((n:ℝ)^(2*K)*(A.card:ℝ)⁻¹*(∏ _i : Fin K, 1000000/(B n m)^2)) *
      (n:ℝ)^(-(a k/2)) ≤ (n:ℝ)^(-a k/3) := by
  have np := u.np
  rw [u.row_formula hK]
  refine (mul_le_mul_of_nonneg_right (h.cost_budget u hK) (by positivity)).trans_eq ?_
  rw [← rpow_add np]
  congr 1
  ring

end
end Ulam.Moment
