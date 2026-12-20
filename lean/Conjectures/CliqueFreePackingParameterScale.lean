import Conjectures.CliqueFreePackingRarity

/-!
# The common scale for large degrees

The board size is between X^7998 and X^8001. The extra slack
absorbs rounding, constants and logarithms. The support and
multiplier bounds follow from (log(8Λ))² = o(Λ).
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Filter Asymptotics
open scoped Classical
noncomputable section

variable {X A g d : ℝ}

def basePower (d : ℝ) := d ^ (1/8000:ℝ)

theorem basePower_zpow (hd : 0 < d) (i : ℤ) :
    basePower d ^ i = d ^ ((1/8000:ℝ)*i) := by
  rw [basePower,← rpow_intCast,← rpow_mul hd.le]

private theorem log_margin (A : ℝ) :
    ∀ᶠ Λ : ℝ in atTop, (A+41)*(log (8*Λ))^2 ≤ Λ/8000 := by
  have h := (isLittleO_log_rpow_rpow_atTop ((2:ℕ) : ℝ) zero_lt_one).const_mul_left (A+41)
  have tend : Tendsto (fun Λ : ℝ => 8*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [tend.eventually (h.def (by norm_num : (0:ℝ) < 1/64000)),
    eventually_gt_atTop (0:ℝ)] with Λ he hΛ
  simp only [rpow_natCast,rpow_one,Real.norm_eq_abs,abs_of_pos (show 0 < 8*Λ by positivity)] at he
  linarith only [(le_abs_self _).trans he]

private theorem adjust_scale {Λ : ℝ} (hA : 0 ≤ A) (hX : 1000 ≤ X) (hl : 1 ≤ log (8*Λ))
    (margin : (A+41)*(log (8*Λ))^2 ≤ log X) :
    1 ≤ upper A Λ ∧ upper A Λ ≤ X ∧ 1 ≤ supportCap Λ ∧ supportCap Λ ≤ X ∧
      (radius Λ:ℝ) ≤ X := by
  have hx : 0 < X := by linarith
  have hsq : 1 ≤ (log (8*Λ))^2 := one_le_pow₀ hl
  have h₀ := mul_nonneg hA (sq_nonneg (log (8*Λ)))
  have h₁ : 40*(log (8*Λ))^2+1 ≤ log X := by linarith
  have le : exp (40*(log (8*Λ))^2)*exp 1 ≤ X := by
    rw [← exp_add,← log_le_log_iff (exp_pos _) hx,log_exp]
    exact h₁
  have h₂ : 1 ≤ exp (40*(log (8*Λ))^2) := one_le_exp_iff.mpr (by positivity)
  refine ⟨one_le_exp_iff.mpr h₀,?_,h₂.trans (Nat.le_ceil _),?_,?_⟩
  · unfold upper
    rw [← log_le_log_iff (exp_pos _) hx,log_exp]
    linarith only [margin,hsq]
  · refine le_trans (Nat.ceil_lt_add_one (exp_pos _).le).le ?_
    linarith only [h₂,le,mul_le_mul_of_nonneg_left (add_one_le_exp 1)
      (exp_pos (40*(log (8*Λ))^2)).le]
  unfold radius
  push_cast
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4*log (8*Λ) by linarith only [hl])
  have hh : log (8*Λ) ≤ (log (8*Λ))^2 := le_self_pow₀ hl (by decide)
  linarith only [hc,hh,hsq,h₁,log_le_sub_one_of_pos hx]

structure ParameterScale (A g d : ℝ) : Prop where
  hd : 0 < d
  scale : 1000 ≤ basePower d
  load : 10 ≤ log d
  log_le : log d ≤ basePower d
  small : 1 ≤ upper A (log d)
  upper_le : upper A (log d) ≤ basePower d
  support : 1 ≤ supportCap (log d)
  support_le : supportCap (log d) ≤ basePower d
  radius_le : (radius (log d) : ℝ) ≤ basePower d
  k_lo : basePower d^(7998:ℤ) ≤ (orderAt g d:ℝ)
  k_hi : (orderAt g d:ℝ) ≤ basePower d^(8001:ℤ)
  count : 1 ≤ ⌈1+d^3⌉₊
  count_le : (⌈1+d^3⌉₊:ℝ) ≤ basePower d^(30000:ℤ)

private theorem order_envelope (hd : 0 < d) (hx : 1000 ≤ X) (he : X^(8000:ℤ) = d)
    {C : ℝ} (hC : 1 ≤ C) (hc : C ≤ log d) (hl : log d ≤ X) :
    X^(7998:ℤ) ≤ (⌈C*d/log d⌉₊:ℝ) ∧ (⌈C*d/log d⌉₊:ℝ) ≤ X^(8001:ℤ) := by
  have h₀ := zero_lt_one.trans_le (hC.trans hc)
  have base : 1 ≤ X := by linarith
  have hX : 0 < X := by linarith
  constructor
  · refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ h₀]
    have up : X^(7998:ℤ)*log d ≤ X^(7998+1:ℤ) := by
      rw [zpow_add₀ hX.ne',zpow_one]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    exact up.trans ((zpow_le_zpow_right₀ base (show (7998+1:ℤ) ≤ 8000 by decide)).trans
      (he.le.trans (le_mul_of_one_le_left hd.le hC)))
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have up : C*d/log d ≤ d := by
    rw [div_le_iff₀ h₀,mul_comm d]
    exact mul_le_mul_of_nonneg_right hc hd.le
  have hd' : 1 ≤ d := by
    rw [← he]
    simpa only [zpow_zero] using zpow_le_zpow_right₀ base (show (0:ℤ) ≤ 8000 by decide)
  have bound := Nat.ceil_lt_add_one (show 0 ≤ C*d/log d by positivity)
  have eq : X^(8001:ℤ) = d*X := by
    rw [show (8001:ℤ) = 8000+1 from rfl,zpow_add₀ hX.ne',he,zpow_one]
  rw [eq]
  linarith only [bound,up,hd',mul_le_mul_of_nonneg_left hx hd.le]

private theorem count_envelope (hd : 0 < d) (hx : 1000 ≤ X) (he : X^(8000:ℤ) = d) :
    (⌈1+d^3⌉₊:ℝ) ≤ X^(30000:ℤ) := by
  have hd' : PowerBound X 8000 d := ⟨hx,hd.le,he.ge⟩
  have one : PowerBound X 1 1 := .constant hx (by norm_num) (by norm_num)
  have up := Nat.ceil_lt_add_one (show 0 ≤ 1+d^3 by positivity)
  exact up.le.trans (((one.add (hd'.pow 3)).add one).raise (by decide)).le

theorem parameter_scale (hA : 0 ≤ A) (hg : 1 ≤ g) :
    ∀ᶠ d : ℝ in atTop, ParameterScale A g d := by
  have hlog := isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/8000)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8000)).eventually_ge_atTop 1000,
    tendsto_log_atTop.eventually_ge_atTop 10,tendsto_log_atTop.eventually_ge_atTop
      (1000*exp (2*(g+1))),tendsto_log_atTop.eventually (log_margin A),
    tendsto_log_atTop.eventually_ge_atTop (exp 1),hlog.def zero_lt_one]
    with d hd hx hl hc hm large he
  have up : log d ≤ basePower d := by
    rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hd _)] at he
    exact (le_abs_self _).trans he
  have hh : 1 ≤ log (8*log d) := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith only [large,hl]
  have h₁ : log (basePower d) = log d/8000 := by
    rw [basePower,log_rpow hd]
    ring
  rw [← h₁] at hm
  obtain ⟨a,b,c,e,f⟩ := adjust_scale hA hx hh hm
  have hp : basePower d ^ (8000:ℤ) = d := by rw [basePower_zpow hd]; norm_num
  have hC : 1 ≤ 1000*exp (2*(g+1)) := by
    linarith only [one_le_exp_iff.mpr (show 0 ≤ 2*(g+1) by linarith)]
  obtain ⟨lo,hi⟩ := order_envelope hd hx hp hC hc up
  exact ⟨hd,hx,hl,up,a,b,c,e,f,lo,hi,Nat.ceil_pos.mpr (by positivity),count_envelope hd hx hp⟩

end
end CliqueFreePacking.Drift
