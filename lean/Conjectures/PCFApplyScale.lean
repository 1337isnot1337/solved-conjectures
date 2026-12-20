import Conjectures.PCFHighColor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Two estimates for the possible neighborhood cutoffs. One is uniform
in the logarithmic regime, the other in the linear regime. -/

namespace PCF

open Real Filter

structure LogScale (ξ K d : ℝ) : Prop where
  large : 1 ≤ d
  room : 16*(2*K*log d+1) ≤ d
  budget : (2*K*log d+1)^3 ≤ ξ*d

theorem log_scale {ξ K : ℝ} (hξ : 0 < ξ) (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, LogScale ξ K d := by
  have r : (0:ℝ) < 1/4 := by norm_num
  have growth := (tendsto_rpow_atTop r).eventually (eventually_ge_atTop (max 4 (1/ξ)))
  have bound := ((isLittleO_log_rpow_atTop r).const_mul_left (2*K)).bound
    (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop 1,growth,bound] with d hd big est
  let u := d^(1/4:ℝ)
  have pos : 0 < d := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos pos _)] at est
  have lo : 4 ≤ u := (le_max_left _ _).trans big
  have size : 1 ≤ ξ*u := by
    rw [mul_comm]
    exact (div_le_iff₀ hξ).mp ((le_max_right _ _).trans big)
  have le : 2*K*log d+1 ≤ u := by
    have : 2*K*log d ≤ 1/2*u := (le_abs_self _).trans est
    linarith
  have power : u^4 = d := by
    rw [show u = d^(1/4:ℝ) from rfl,← Real.rpow_mul_natCast pos.le]
    norm_num
  have up : 0 < u := by linarith
  refine ⟨hd,?_,?_⟩
  · have aux : (4:ℝ)^3 ≤ u^3 := pow_le_pow_left₀ (by norm_num) lo 3
    nlinarith only [up,le,mul_le_mul_of_nonneg_right aux up.le,power]
  · have cubed : (2*K*log d+1)^3 ≤ u^3 :=
      pow_le_pow_left₀ (by have := Real.log_nonneg hd; positivity) le 3
    nlinarith only [cubed,mul_le_mul_of_nonneg_right size (pow_nonneg up.le 3),
      congrArg (fun x => ξ*x) power]

structure LinearScale (γ ξ d h : ℝ) : Prop where
  small : 16*h ≤ d
  room : 16*((1+1/γ)*h) ≤ d
  budget : ((1+1/γ)*h)^3 ≤ ξ*d*h^2

theorem linear_scale {γ ξ : ℝ} (hg : 0 < γ) (hξ : 0 < ξ) :
    ∃ b : ℝ, 0 < b ∧ ∀ d h : ℝ, 0 ≤ d → h ≤ b*d → LinearScale γ ξ d h := by
  let a := 1+1/γ
  have ha : 0 < a := by unfold a; positivity
  let b := min (1/16) (min (1/(16*a)) (ξ/a^3))
  have pos : 0 < b := by unfold b; positivity
  have one : b ≤ 1/16 := min_le_left _ _
  have two : b ≤ 1/(16*a) := (min_le_right _ _).trans (min_le_left _ _)
  have three : b ≤ ξ/a^3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b,pos,fun d h hd hh => ?_⟩
  constructor
  · linarith only [hh,mul_le_mul_of_nonneg_right one hd]
  · have bd := (le_div_iff₀ (by positivity)).mp two
    change 16*(a*h) ≤ d
    nlinarith only [mul_le_mul_of_nonneg_right bd hd,mul_le_mul_of_nonneg_left hh ha.le]
  · have bd := (le_div_iff₀ (by positivity)).mp three
    have price : a^3*h ≤ ξ*d := by
      nlinarith only [mul_le_mul_of_nonneg_right bd hd,
        mul_le_mul_of_nonneg_left hh (pow_nonneg ha.le 3)]
    change (a*h)^3 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right price (sq_nonneg h)]

end PCF
