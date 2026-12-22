import Conjectures.UlamEmbedParameters

namespace Ulam.Embed
open Real Filter
open scoped Classical
noncomputable section

variable {n : ℕ} {N t z b : ℝ}

theorem price_exp (m : Middle n t) (hn : 0 < (n:ℝ)) (hl : 1 ≤ log n) (hz : 1 ≤ z) :
    exp (1-(denom n t + 2*log z)) = t^3/((n:ℝ)*log n*z^2) := by
  have ht := lt_of_lt_of_le (by positivity) m.1
  have hp : 0 < log n := zero_lt_one.trans_le hl
  have h := log_nonneg ((one_le_div (by positivity : 0 < t^3)).mpr m.2)
  have p : 0 < z := zero_lt_one.trans_le hz
  rw [denom,max_eq_right h,show 1-(1+log ((n:ℝ)*log n/t^3)+2*log z) =
    -(log ((n:ℝ)*log n/t^3)+2*log z) by ring,exp_neg,exp_add,exp_log (by positivity),
    two_mul,exp_add,exp_log p]
  field_simp

theorem scale (hb : 0 < b) (small : b ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ t z : ℝ, Middle n t → 1 ≤ z → z ≤ (log n)^4 →
      Scale (Fin n) ((n:ℝ)^(1/1000:ℝ)) t (log n) z (denom n t+2*log z) b := by
  have root : Tendsto (fun n : ℕ => (n:ℝ)^(1/1000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).comp tendsto_natCast_atTop_atTop
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have thin := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/1000)).eventuallyLE
  filter_upwards [root.eventually (eventually_ge_atTop (max 100 (1/b))),
    logs.eventually (eventually_ge_atTop 1),tendsto_natCast_atTop_atTop.eventually thin,
    eventually_ge_atTop 1] with n high loglo thin hn
  intro t z m zlo zhi
  let N := (n:ℝ)^(1/1000:ℝ)
  have big : 100 ≤ N := (le_max_left _ _).trans high
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have p : 1 ≤ N := by linarith only [big]
  have card : (n:ℝ) = N^1000 := by
    unfold N
    rw [← rpow_mul_natCast pn.le]
    norm_num
  have loghi : (log n)^4 ≤ N := by
    simpa only [Real.rpow_natCast,Real.norm_of_nonneg (show 0 ≤ (log n)^4 by positivity),
      Real.norm_of_nonneg (show 0 ≤ (n:ℝ)^(1/1000:ℝ) by positivity)] using thin
  have low : N^332 ≤ t := by
    refine le_trans ?_ m.1
    unfold N
    rw [← rpow_mul_natCast pn.le]
    exact rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have upper : t ≤ N^334 := by
    have h : (log n) ≤ N^2 := by
      refine le_trans ?_ (pow_le_pow_right₀ p (by decide : 1 ≤ 2))
      rw [pow_one]
      exact le_trans (by simpa using pow_le_pow_right₀ loglo (by decide : 1 ≤ 4)) loghi
    refine le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) (m.2.trans ?_)
    exact (mul_le_mul_of_nonneg_left h pn.le).trans_eq (by rw [card]; ring)
  refine ⟨big,by rw [Fintype.card_fin]; exact card,low,upper,loglo,loghi,zlo,zhi.trans loghi,
    ?_,?_,?_,small⟩
  · exact (denom_one _ _).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (log_nonneg zlo)))
  · rw [price_exp m pn loglo zlo,← card]
  · have h : 1/b ≤ N := (le_max_right _ _).trans high
    exact (div_le_iff₀ (by positivity)).mpr (((div_le_iff₀ hb).mp h).trans_eq (mul_comm N b))

end
end Ulam.Embed
