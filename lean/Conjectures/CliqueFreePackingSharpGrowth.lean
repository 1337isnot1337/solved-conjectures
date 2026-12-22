import Conjectures.CliqueFreePackingSharpSurvival

/-! Bound each positive weight by the cost of its marked multipliers
and the total conflict rate. -/

namespace CliqueFreePacking.Sharp
open Finset Real Drift Iteration
noncomputable section

def cost (η R : ℝ) := (1+η)/(1-η)*R

def Controlled (k : ℕ) (p U η R w n : ℝ) : Prop :=
  k*w ≤ exp (n*log U + cost η R*(1-p))

variable {k : ℕ} {η R θ p U w n m w' P : ℝ}

theorem controlled_start (k : ℕ) (U η R : ℝ) (hk : 0 < (k:ℝ)) :
    Controlled k 1 U η R (1/k) 0 := by
  simp [Controlled,hk.ne']

theorem Controlled.next (h : Controlled k p U η R w n) (hw : 0 ≤ w)
    (hU : 1 ≤ U) (hp : 0 < P) (hP : 1 ≤ P*exp (cost η R*(θ*p)))
    (M : ℝ) (hm : m = 0 ∨ m = 1) (unmarked : m = 0 → M ≤ 1)
    (cap : M ≤ U) (step : w' ≤ w*M/P) :
    Controlled k (p*(1-θ)) U η R w' (n+m) := by
  have he : M ≤ exp (m*log U) := by
    rcases hm with rfl|rfl
    · simpa only [zero_mul,exp_zero] using unmarked rfl
    simpa only [one_mul,exp_log (zero_lt_one.trans_le hU)] using cap
  have hc : (n+m)*log U + cost η R*(1-p*(1-θ)) =
      n*log U + cost η R*(1-p) + m*log U + cost η R*(θ*p) := by ring
  have hi : 1/P ≤ exp (cost η R*(θ*p)) := (div_le_iff₀ hp).mpr (by rwa [mul_comm])
  unfold Controlled
  rw [hc,exp_add,exp_add]
  refine (mul_le_mul_of_nonneg_left step (Nat.cast_nonneg k)).trans ?_
  rw [← mul_div_assoc,← mul_assoc,div_eq_mul_one_div]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ k*w)) (by positivity : 0 ≤ 1/P)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right h (exp_pos _).le) hi (by positivity)
    (by positivity)

theorem idle_growth {I : Type} {q : I → ℝ} {S : Finset I} (hη : 0 < η) (hs : η ≤ 1/30)
    (hR : 0 ≤ R) (ht : 0 ≤ θ) (hp : 0 ≤ p) (hq : ∀ i, 0 ≤ q i) (hl : ∀ i, q i ≤ 1)
    (small : ∑ i ∈ S, q i ≤ η/10)
    (bound : ∑ i ∈ S, q i ≤ ((1+η/100)^2)/(1-η)*R*(θ*p)) :
    1 ≤ idleMass q S * exp (cost η R*(θ*p)) := by
  have rem : 0 < 1-η := by linarith
  have hv : ((1+η/100)^2)/(1-η) ≤ (1-η/10)*((1+η)/(1-η)) := by
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right rem]
    nlinarith only [hη,mul_le_mul_of_nonneg_left hs hη.le]
  have f := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hR)
    (mul_nonneg ht hp)
  have pos : 0 ≤ cost η R*(θ*p) := by unfold cost;positivity
  have lo := (idle_bounds hq hl S).1
  have high : 0 ≤ idleMass q S := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) high)
  have ha := mul_le_mul_of_nonneg_right small pos
  have hb := mul_le_mul_of_nonneg_right lo pos
  unfold cost at *
  linarith only [ha,hb,lo,bound,f]

end
end CliqueFreePacking.Sharp
