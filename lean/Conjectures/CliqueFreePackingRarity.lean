import Conjectures.CliqueFreePackingTailErrors

/-!
# Rarity relative to the dependence degree

The logarithms of the polynomial prefactor and of the dependence
degree are bounded by X³ and X⁴, respectively. The remaining loss
is exp(-X^5000).
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {X a : ℝ} {R Δ k : ℕ}

private theorem logarithm (h : 1000 ≤ X) {v : ℝ} (hv : 0 < v)
    (hv' : v ≤ X^(33000:ℤ)) : log v ≤ X^3 := by
  refine (log_le_log hv hv').trans ?_
  rw [log_zpow]
  have hp : 0 < X := by linarith
  have hh : (33000:ℝ) ≤ X^2 := by nlinarith
  push_cast
  exact le_trans (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hp).trans
    (sub_le_self _ zero_le_one)) (by norm_num))
    (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hh hp.le)

private theorem dominates (h : 1000 ≤ X) : X+X^4+X^3 ≤ X^(5000:ℤ) := by
  have hx : 1 ≤ X := by linarith
  have h₁ : X ≤ X^4 := le_self_pow₀ hx (by decide)
  have h₂ : X^3 ≤ X^4 := pow_le_pow_right₀ hx (by decide)
  have h₃ : X^5 ≤ X^(5000:ℤ) := by
    exact le_trans (le_of_eq (zpow_natCast X 5).symm) (zpow_le_zpow_right₀ hx (by decide))
  refine le_trans ?_ h₃
  rw [pow_succ X 4]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h (show 0 ≤ X^4 by positivity),
    show 0 ≤ X^4 by positivity]

theorem Tiny.unit (b : Tiny X 33000 a) : a ≤ 1 := by
  have h := b.base
  have hp : 0 < X := by linarith
  have up : X^(33000:ℤ) ≤ exp (X^3) :=
    (log_le_iff_le_exp (by positivity)).mp (logarithm h (by positivity) le_rfl)
  refine b.le.trans ((mul_le_mul_of_nonneg_right up (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_one_iff]
  linarith only [dominates h,h,show 0 ≤ X^4 by positivity]

private theorem degree_bound (h : 1000 ≤ X) (hr : (R:ℝ) ≤ X)
    (hd : 1 ≤ Δ) (hd' : (Δ:ℝ) ≤ X^(30000:ℤ)) :
    4*(((Δ^(R+2+(R+2)) : ℕ):ℝ)+1) ≤ exp (X^4)*exp X := by
  have hp : 0 < X := by linarith
  have ht : 1 ≤ (Δ:ℝ) := by exact_mod_cast hd
  have hl := log_le_log (zero_lt_one.trans_le ht) hd'
  rw [log_zpow] at hl
  push_cast at hl
  have hv : log Δ ≤ 30000*X := hl.trans
    (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one))
      (by norm_num))
  let n := R+2+(R+2)
  have hn : (n:ℝ) ≤ 3*X := by unfold n; push_cast; linarith
  have bound : (Δ:ℝ)^n ≤ exp (X^4) := by
    rw [← log_le_iff_le_exp (pow_pos (zero_lt_one.trans_le ht) _),log_pow]
    refine (mul_le_mul hn hv (log_natCast_nonneg _) (by positivity)).trans ?_
    have h₀ : (90000:ℝ) ≤ X^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg X)]
  have h₈ : 8 ≤ exp X := by linarith only [add_one_le_exp X,h]
  push_cast
  change 4*((Δ:ℝ)^n+1) ≤ _
  exact le_trans (by linarith only [one_le_pow₀ ht (n:=n)] :
    4*((Δ:ℝ)^n+1) ≤ (Δ:ℝ)^n*8) (mul_le_mul bound h₈ (by norm_num) (exp_pos _).le)

theorem Tiny.rare (b : Tiny X 33000 a) (hr : (R:ℝ) ≤ X)
    (hd : 1 ≤ Δ) (hd' : (Δ:ℝ) ≤ X^(30000:ℤ)) :
    4*(((Δ^(R+2+(R+2)) : ℕ):ℝ)+1)*a ≤ 1 := by
  have h := b.base
  have hp : 0 < X := by linarith
  have up : X^(33000:ℤ) ≤ exp (X^3) :=
    (log_le_iff_le_exp (by positivity)).mp (logarithm h (by positivity) le_rfl)
  have ha := b.le.trans (mul_le_mul_of_nonneg_right up (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (degree_bound h hr hd hd') (by positivity)).trans ?_
  rw [← exp_add,← exp_add,← exp_add,exp_le_one_iff]
  linarith only [dominates h]

theorem StepScale.numerical {θ p Λ μ U L P H E : ℝ} (s : StepScale X k θ p Λ μ U L P H E)
    (hr : (R:ℝ) ≤ X) (hd : 1 ≤ Δ) (hd' : (Δ:ℝ) ≤ X^(30000:ℤ)) :
    NumericalStep k R Δ θ p Λ μ U L P H (X^(-310:ℤ)) (X^(-330:ℤ)) (X^(5990:ℤ))
      E (X^(7660:ℤ)) (X^(7660:ℤ)) 1 := by
  have hx := s.pos
  have hk := lt_of_lt_of_le (by positivity : 0 < X^(7998:ℤ)) s.k_lo
  have h₄ : PowerBound X 1 4 := .constant s.base (by norm_num) (by norm_num)
  refine ⟨by exact_mod_cast hk,by rw [s.weight]; positivity,s.support,
    (s.weight_bound.unit (by decide)).trans s.support,s.multiplier,s.rate,s.theta_small,
    (s.tau_bound.mul s.weight_bound).fraction (by decide) |>.trans_lt (by norm_num),
    ((s.tau_bound.mul s.load_bound).fraction (by decide)).trans (by norm_num),
    ((h₄.mul s.upper_bound).mul (s.tau_bound.mul s.rate_bound)).unit (by decide),
    by linarith only [s.load],s.entropy,s.room,?_,?_⟩
  · intro c hc
    refine s.test_bounds hc ?_
    exact ((Tiny.mul ((s.line_bound hc).pow 2) s.rectangle_tail_bound).raise (j:=33000)
      (by decide)).unit
  exact fun _ hc => (s.board_tail_bound hc).rare hr hd hd'

end
end CliqueFreePacking.Drift
