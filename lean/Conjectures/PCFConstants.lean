import Conjectures.PCFUpper

/-! One positive lower bound for the finite list of exponential rates.
The cubic degree factor also covers the number of touched blocks. -/

namespace PCF
open Real
noncomputable section

theorem tail_constants {R : ℕ} {a ε c d : ℝ}
    (hr : 0 < R) (ha : 0 < a) (he : 0 < ε) (hc : 0 < c) (hd : 0 < d) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ d' : ℝ, 0 < d' ∧ ∀ Q s : ℕ, 0 < Q → s ≤ Q →
      d*(Q:ℝ)^3*exp (-c*s) + perCost a ε R Q s + exp (-(ε*log 2/2)*s) ≤
        d'*(Q:ℝ)^3*exp (-c'*s) := by
  let b := (ε/(100*(R:ℝ)))^2/16
  let t := min c (min b (min (1/10000000) (min (a^2/10) (ε*log 2/2))))
  have ht : 0 < t := by
    have hl := log_pos (by norm_num : (1:ℝ) < 2)
    unfold t b
    positivity
  refine ⟨t,ht,d+5*R+6,by positivity,?_⟩
  intro Q s hq hs
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hS : (s:ℝ) ≤ Q := by exact_mod_cast hs
  have h₂ : (Q:ℝ) ≤ (Q:ℝ)^2 := by nlinarith
  have h₃ : (Q:ℝ)^2 ≤ (Q:ℝ)^3 := by
    rw [pow_succ _ 2]
    exact le_mul_of_one_le_right (sq_nonneg _) hQ
  have h₄ := hQ.trans (h₂.trans h₃)
  let E := exp (-t*s)
  have bound {u : ℝ} (h : t ≤ u) : exp (-u*s) ≤ E := by
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))
  have h₀ := bound (u:=c) (min_le_left _ _)
  have hb := bound (u:=b) ((min_le_right _ _).trans (min_le_left _ _))
  have hz : exp (-(s:ℝ)/10000000) ≤ E := by
    rw [show -(s:ℝ)/10000000 = -(1/10000000)*(s:ℝ) by ring]
    exact bound ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsmall : t ≤ min (a^2/10) (ε*log 2/2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have he' := bound (hsmall.trans (min_le_right _ _))
  have ha' : exp (-(a^2)*Q/10) ≤ E := by
    rw [show -(a^2)*Q/10 = -(a^2/10)*(Q:ℝ) by ring]
    refine le_trans (exp_le_exp.mpr ?_) (bound (hsmall.trans (min_le_left _ _)))
    exact mul_le_mul_of_nonpos_left hS (neg_nonpos.mpr (by positivity))
  have hcost : (s:ℝ)*(2*(Q:ℝ)+1) ≤ 3*(Q:ℝ)^3 := by
    refine le_trans (mul_le_mul_of_nonneg_right hS (by positivity)) ?_
    linarith only [h₂,h₃]
  unfold perCost
  change _ ≤ (d+5*(R:ℝ)+6)*(Q:ℝ)^3*E
  have hp : 0 ≤ E := (exp_pos _).le
  have hp' : 0 ≤ (R:ℝ)*E := by positivity
  unfold b at hb
  linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ d*(Q:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) R),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(Q:ℝ)*R by positivity),hz,he',
    mul_le_mul hcost ha' (exp_pos _).le (by positivity),
    mul_le_mul_of_nonneg_right h₄ hp',mul_le_mul_of_nonneg_right h₄ hp,
    mul_le_mul_of_nonneg_right (h₂.trans h₃) hp']

end
end PCF
