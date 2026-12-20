import Conjectures.CliqueFreePackingSharpConstants

/-! Numerical hypotheses that hold for all sufficiently large degrees.
The order is rounded up, so it is important that both sides of its
estimate have slack. -/

namespace CliqueFreePacking.Sharp
open Real Filter Asymptotics Drift
noncomputable section

structure Level (C η α : ℝ) (B : ℕ) (d r X U μ θ : ℝ) (k : ℕ) : Prop
    extends Constants C η α B where
  high : 1000 ≤ d
  log_eq : log d = r
  log_large : 1 ≤ log r
  root : X = r^(1/64:ℝ)
  size : 1024 ≤ X
  log_le : log r ≤ X
  leading : C+1 ≤ X
  exponent_le : (B:ℝ) ≤ X
  eta_lo : 1/η ≤ X
  top : U = r^B
  upper : U ≤ d
  weight : μ = d^(-η)
  cap_le : μ ≤ U^(-6000:ℤ)
  step : θ = U^(-100:ℤ)
  order : k = ⌈C*d/r⌉₊
  room : 2*C ≤ r
  log_pos : 1000 ≤ r
  dist : Cutoff α (r^8) U (r^100)⁻¹ (levels α r)
  groups : ∀ R : ℝ, 0 ≤ R → R ≤ r → GroupScale r R

variable {C η α d r X U μ θ : ℝ} {B k : ℕ}

private theorem eventually_power (B : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ d : ℝ in atTop, (log d)^B ≤ d^e := by
  have h := isLittleO_log_rpow_rpow_atTop (B:ℝ) he
  filter_upwards [h.def zero_lt_one,eventually_gt_atTop (0:ℝ)] with d h hd
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hd _),
    rpow_natCast] at h
  exact (le_abs_self _).trans h

theorem Constants.eventually (c : Constants C η α B) :
    ∀ᶠ d : ℝ in atTop,
      let r := log d
      let U := r^B
      Level C η α B d r (r^(1/64:ℝ)) U (d^(-η)) (U^(-100:ℤ)) ⌈C*d/r⌉₊ := by
  have t := tendsto_log_atTop
  have tx := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).comp t
  have hl := isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/64)
  filter_upwards [eventually_ge_atTop (1000:ℝ),(t.comp t).eventually_ge_atTop 1,
    tx.eventually_ge_atTop 1024,t.eventually (hl.def zero_lt_one),
    tx.eventually_ge_atTop (C+1),tx.eventually_ge_atTop (B:ℝ),tx.eventually_ge_atTop (1/η),
    eventually_power B zero_lt_one,eventually_power (B*6000) c.pos,
    t.eventually_ge_atTop (2*C),t.eventually_ge_atTop 1000,t.eventually c.asymptotic]
    with d hd hlog hX hle hC hB hη hU hm hr hlarge hG
  have h : 0 < d := by linarith
  have hp : 0 < log d := by linarith only [hlarge]
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hp _)] at hle
  rw [rpow_one] at hU
  refine ⟨c,hd,rfl,hlog,rfl,hX,(le_abs_self _).trans hle,hC,hB,hη,rfl,hU,
    rfl,?_,rfl,rfl,hr,hlarge,hG.1,hG.2⟩
  rw [pow_mul] at hm
  rw [rpow_neg h.le,zpow_neg,← show ((6000:ℕ):ℤ) = 6000 by rfl,zpow_natCast,
    ← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) hm

namespace Level
variable (s : Level C η α B d r X U μ θ k)
include s

theorem degree : 0 < d := by linarith only [s.high]
theorem log_one : 1 ≤ r := by linarith only [s.log_pos]
theorem log_positive : 0 < r := zero_lt_one.trans_le s.log_one
theorem positive : 0 < X := by linarith only [s.size]

theorem multiplier : r ≤ U := by
  rw [s.top]
  exact le_self_pow₀ s.log_one (by have := s.toConstants.exponent;omega)

theorem base : 1000 ≤ U := s.log_pos.trans s.multiplier
theorem root_pow : X^(64:ℤ) = r := by
  rw [s.root,← rpow_intCast,← rpow_mul s.log_positive.le]
  norm_num

theorem reciprocal : X^(-1:ℤ) ≤ η := by
  rw [zpow_neg_one,← one_div,div_le_iff₀ s.positive,mul_comm]
  exact (div_le_iff₀ s.pos).mp s.eta_lo

theorem order_lo : C*d/r ≤ k := by rw [s.order];exact Nat.le_ceil _

theorem order_pos : 0 < (k:ℝ) :=
  lt_of_lt_of_le (div_pos (mul_pos s.toConstants.positive s.degree) s.log_positive) s.order_lo

theorem order_hi : (k:ℝ) < C*d/r+1 := by
  rw [s.order]
  exact Nat.ceil_lt_add_one (div_nonneg (mul_nonneg s.toConstants.positive.le s.degree.le)
    s.log_positive.le)

theorem order_le : (k:ℝ) ≤ d := by
  have hu : C*d/r ≤ d/2 := by
    rw [div_le_div_iff₀ s.log_positive (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right s.room s.degree.le]
  linarith only [s.high,s.order_hi,hu]

theorem rarity : Rarity d k U :=
  ⟨s.high,Nat.cast_nonneg _,s.order_le,s.log_eq.le.trans s.multiplier,s.upper⟩

theorem start : C*(d/k) ≤ r := by
  rw [← mul_div_assoc,div_le_iff₀ s.order_pos,mul_comm r]
  exact (div_le_iff₀ s.log_positive).mp s.order_lo

theorem initial : X^(62:ℤ) ≤ d/k := by
  have hX := s.positive
  have hp : 1 ≤ X := by linarith only [s.size]
  have hc : X^(62:ℤ)*(C+1) ≤ r := by
    rw [← s.root_pow]
    exact (mul_le_mul_of_nonneg_left s.leading (by positivity)).trans
      (by rw [← zpow_add_one₀ hX.ne']; exact zpow_le_zpow_right₀ hp (by decide))
  have h : (k:ℝ)*r ≤ (C+1)*d := by
    have t := mul_le_mul_of_nonneg_right s.order_hi.le s.log_positive.le
    rw [add_mul,div_mul_cancel₀ _ s.log_positive.ne'] at t
    linarith only [t,s.multiplier.trans s.upper]
  rw [le_div_iff₀ s.order_pos]
  apply le_of_mul_le_mul_right _ s.log_positive
  linarith only [mul_le_mul_of_nonneg_right hc s.degree.le,
    mul_le_mul_of_nonneg_left h (show 0 ≤ X^(62:ℤ) by positivity)]

end Level
end
end CliqueFreePacking.Sharp
