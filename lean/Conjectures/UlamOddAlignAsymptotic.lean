import Conjectures.UlamOddAlignScale

namespace Ulam.Odd.Align
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {d K n : ℕ} {C t z N : ℝ}

theorem price_exp (m : Middle d n t) (hn : 0 < (n:ℝ)) (hl : 1 ≤ log n) (hz : 1 ≤ z) :
    exp (1-(denom d n t + 2*log z)) = t^(arity d)/((n:ℝ)*log n*z^2) := by
  have ht := lt_of_lt_of_le (by positivity) m.1
  have hp : 0 < log n := zero_lt_one.trans_le hl
  have h := log_nonneg ((one_le_div (by positivity : 0 < t^(arity d))).mpr m.2)
  have p : 0 < z := zero_lt_one.trans_le hz
  rw [denom,max_eq_right h,show 1-(1+log ((n:ℝ)*log n/t^(arity d))+2*log z) =
    -(log ((n:ℝ)*log n/t^(arity d))+2*log z) by ring,exp_neg,exp_add,exp_log (by positivity),
    two_mul,exp_add,exp_log p]
  field_simp

theorem alpha_pos (d : ℕ) : 0 < alpha d := by unfold alpha arity; positivity

theorem lower_estimates (m : Middle d n t) (hn : 1 ≤ (n:ℝ)) :
    ((n:ℝ)^(alpha d/1000:ℝ))^10000 ≤ t ∧
      (n:ℝ) ≤ (n:ℝ)^(alpha d/1000:ℝ) * t^(arity d) := by
  have pn := zero_lt_one.trans_le hn
  have pr : 1 ≤ (arity d:ℝ) := by unfold arity; simp
  have p := zero_lt_one.trans_le pr
  constructor
  · refine le_trans ?_ m.1
    rw [← rpow_mul_natCast pn.le]
    apply rpow_le_rpow_of_exponent_le hn
    unfold eps alpha
    norm_num
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) m.1 (arity d)) (by positivity))
  rw [← rpow_mul_natCast pn.le,← rpow_add pn,eps,
    show alpha d/1000 + (1/(arity d:ℝ) - alpha d/(1000*(arity d:ℝ))) * (arity d:ℝ) = 1
      by field_simp; ring,rpow_one]

theorem height_bound (hl : 1 ≤ log n) (ht : 1 ≤ t) (g : (log n)^(2*(d+1)) ≤ N)
    (ll : 2 ≤ log n) {j : ℕ} (hj : j ≤ d+1) :
    (height n t:ℝ)^j ≤ N*t^j := by
  have u : (height n t:ℝ) ≤ (log n)^2*t := by
    have one := one_le_mul_of_one_le_of_one_le ht hl
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ t*log n)).le.trans ?_
    linarith only [one,mul_le_mul_of_nonneg_left ll (by positivity : 0 ≤ t*log n)]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) u j).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hl
    (Nat.mul_le_mul_left 2 hj)).trans g) (by positivity)

theorem split_scale (hd : 2 ≤ d) (K : ℕ) (hc : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ {t z : ℝ}, Middle d n t → 1 ≤ z → z ≤ (log n)^K →
      Scale d K n C t z ((n:ℝ)^(alpha d/1000:ℝ)) := by
  have p := div_pos (alpha_pos d) (by norm_num : (0:ℝ) < 1000)
  have root : Tendsto (fun n : ℕ => (n:ℝ)^(alpha d/1000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop p).comp tendsto_natCast_atTop_atTop
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have thin (b : ℕ) : ∀ᶠ n : ℕ in atTop, (log n)^b ≤ (n:ℝ)^(alpha d/1000:ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (isLittleO_log_rpow_rpow_atTop (b:ℝ) p).eventuallyLE,
      logs.eventually (eventually_ge_atTop 1)] with n e l
    simpa only [Real.rpow_natCast,Real.norm_of_nonneg (show 0 ≤ (log n)^b by positivity),
      Real.norm_of_nonneg (show 0 ≤ (n:ℝ)^(alpha d/1000:ℝ) by positivity)] using e
  filter_upwards [root.eventually (eventually_ge_atTop 100),
    root.eventually (eventually_ge_atTop C),
    root.eventually (eventually_ge_atTop (((d:ℝ)+1)^d)),
    logs.eventually (eventually_ge_atTop 2),thin 1,thin (2*(d+1)),thin K,
    eventually_ge_atTop 1] with n b c u l a h k gn
  intro t z m w v
  rw [pow_one] at a
  have ge : (1:ℝ) ≤ n := by exact_mod_cast gn
  have pos := zero_lt_one.trans_le ge
  have ll : 1 ≤ log n := by linarith
  obtain ⟨t₀,t₁⟩ := lower_estimates m ge
  have ht := (one_le_pow₀ (by linarith only [b] : 1 ≤ (n:ℝ)^(alpha d/1000:ℝ))).trans t₀
  exact ⟨hd,b,pos,t₀,t₁,m.2.trans (mul_le_mul_of_nonneg_left a pos.le),
    hc,c,u,ll,a,fun _ e => height_bound ll ht h l e,w,v,k,price_exp m pos ll w,
    by rw [Real.rpow_def_of_pos pos,mul_comm]⟩

end
end Ulam.Odd.Align
