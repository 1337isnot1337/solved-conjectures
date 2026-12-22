import Conjectures.CliqueFreePackingSharpPotential
import Conjectures.CliqueFreePackingSharpRarity
import Conjectures.CliqueFreePackingStopping

/-! The asymptotic slack for the sharp packing argument. Write
X = (log d)^(1/64). A cutoff of order X^56 lets the sum of the
counter losses tend to zero and costs o(log d) in log weight. -/

namespace CliqueFreePacking.Sharp
open Real Filter Asymptotics Drift
noncomputable section

structure Window (a : Rates) (X η : ℝ) (T : ℕ) : Prop extends a.Valid where
  large : 1000 ≤ X
  eta : X^(-1:ℤ) ≤ η
  small : η ≤ 1/30
  initial : X^(62:ℤ) ≤ a.R₀
  load_up : a.R ≤ X^(64:ℤ)
  load_close : a.R ≤ 2*a.R₀
  factor : a.α ≤ η^4/100000
  gain_lo : X^(16:ℤ) ≤ a.U
  limit : X^(56:ℤ) ≤ a.K
  limit_up : a.K ≤ X^(57:ℤ)
  excess : a.Z = (η*a.R₀)^2
  err_up : T*a.E ≤ X^(-760:ℤ)
  var_nn : 0 ≤ a.variance
  var_up : T*a.variance ≤ X^(115:ℤ)
  cost : a.exposure ≤ X^(-191:ℤ)

namespace Window
variable {a : Rates} {X η : ℝ} {T : ℕ} (h : Window a X η T)
include h

theorem pos : 0 < X := by linarith only [h.large]

theorem eta_pos : 0 < η := by
  have := h.pos
  exact lt_of_lt_of_le (by positivity) h.eta

theorem initial_ge : 1 ≤ a.R₀ :=
  (one_le_zpow₀ (by linarith only [h.large] : 1 ≤ X) (by decide : (0:ℤ) ≤ 62)).trans h.initial

theorem accumulated : PowerBound X (-760) (T*a.E) :=
  ⟨h.large,mul_nonneg (Nat.cast_nonneg _) h.toValid.err,h.err_up⟩

theorem error : T*a.E ≤ η/40 :=
  h.accumulated.lower (lower_div h.large h.eta (.constant h.large (by norm_num) (by norm_num))
    (by norm_num)) (by decide)

theorem load_bound : PowerBound X 64 a.R := ⟨h.large,h.load.le,h.load_up⟩

theorem count : 3*a.R/a.U + T*a.E ≤ a.K*(η/40) := by
  have three : PowerBound X 1 3 := .constant h.large (by norm_num) (by norm_num)
  have inv : PowerBound X (-16) a.U⁻¹ := by
    have := h.pos
    refine ⟨h.large,(inv_pos.mpr h.gain).le,?_⟩
    rw [zpow_neg]
    rw [← one_div,← one_div (X^(16:ℤ))]
    exact one_div_le_one_div_of_le (by positivity) h.gain_lo
  rw [div_eq_mul_inv (3*a.R)]
  exact (((three.mul h.load_bound).mul inv).add h.accumulated).lower
    (lower_mul h.large h.limit (lower_div h.large h.eta
      (.constant h.large (by norm_num) (by norm_num)) (by norm_num))) (by decide)

private theorem variance_tail :
    T*a.variance + a.exposure*(a.K*a.R₀ + T*a.E) + T*a.E ≤ a.Z*(η/80) := by
  have v : PowerBound X 115 (T*a.variance) :=
    ⟨h.large,mul_nonneg (Nat.cast_nonneg _) h.var_nn,h.var_up⟩
  have c : PowerBound X (-191) a.exposure := ⟨h.large,h.coeff,h.cost⟩
  have k : PowerBound X 57 a.K := ⟨h.large,h.counter.le,h.limit_up⟩
  have r : PowerBound X 64 a.R₀ :=
    ⟨h.large,zero_le_one.trans h.initial_ge,h.start.trans h.load_up⟩
  have z := lower_mul h.large h.eta h.initial
  rw [h.excess,sq]
  exact ((v.add (c.mul ((k.mul r).add h.accumulated))).add h.accumulated).lower
    (lower_mul h.large (lower_mul h.large z z)
      (lower_div h.large h.eta (.constant h.large (by norm_num) (by norm_num))
        (by norm_num))) (by decide)

private theorem variance_charge : 30*a.α*a.R^2 ≤ a.Z*(η/80) := by
  have m := pow_le_pow_left₀ h.load.le h.load_close 2
  have u : η^4 ≤ η^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg h.eta_pos.le _) (by linarith only [h.small])
  have h1 : 30*a.α ≤ 30*(η^3/100000) := by linarith only [h.factor,u]
  rw [h.excess]
  have ht := mul_le_mul h1 m (sq_nonneg _) (by have := h.eta_pos; positivity)
  linarith only [ht,mul_nonneg (pow_nonneg h.eta_pos.le 3) (sq_nonneg a.R₀)]

theorem margins : Margins a η T := by
  refine ⟨h.toValid,h.eta_pos,h.var_nn,?_,?_,h.error,h.count,?_⟩
  · linarith only [h.start,h.initial_ge,h.error,h.small]
  · have hv : η^4 ≤ η := pow_le_of_le_one h.eta_pos.le (by linarith only [h.small]) (by decide)
    linarith only [hv,h.factor,h.eta_pos]
  linarith only [h.variance_tail,h.variance_charge]

end Window
end
end CliqueFreePacking.Sharp
