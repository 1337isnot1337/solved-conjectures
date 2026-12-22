import Conjectures.PCFFine

/-! One common exponential rate pays for any individual initial test
at scale s or larger. This lets us union bound over the touched blocks. -/

namespace PCF.Fine
open Finset Real
noncomputable section

def rate (α ε : ℝ) (R : ℕ) :=
  min (α^2/16) (min ((α/4)^2/16) (min ((α^3)^2/16) ((ε^2/(2*R))^2/16)))

def price (α ε : ℝ) (R Q s : ℕ) :=
  (4+2*(R:ℝ))*Q*exp (-(rate α ε R)*s)

variable {α ε : ℝ} {R Q s n : ℕ}

theorem rate_pos [NeZero R] (ha : 0 < α) (he : 0 < ε) :
    0 < rate α ε R := by
  have hr := NeZero.pos R
  unfold rate
  positivity

theorem price_nonneg : 0 ≤ price α ε R Q s := by unfold price; positivity

private theorem cheaper (hs : s ≤ n) {c : ℝ} (hc : rate α ε R ≤ c) :
    exp (-c*n) ≤ exp (-(rate α ε R)*s) := by
  have h : 0 ≤ rate α ε R := by unfold rate; positivity
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul hc (Nat.cast_le.mpr hs) (by positivity) (h.trans hc)

private theorem scale_bound (hq : 1 ≤ Q) :
    Q + 2 + 2*(R:ℝ) ≤ (4+2*(R:ℝ))*Q := by
  have h : (1:ℝ) ≤ Q := by exact_mod_cast hq
  linarith only [h,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) R)]

theorem price_attempt (hq : 1 ≤ Q) (hs : s ≤ n) :
    exp (-(α^2/16)*n) ≤ price α ε R Q s := by
  have he := cheaper (ε:=ε) (α:=α) (R:=R) hs (min_le_left _ _)
  unfold price
  refine he.trans (le_mul_of_one_le_left (exp_pos _).le ?_)
  exact le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) Q,Nat.cast_nonneg (α:=ℝ) R])
    (scale_bound hq)

theorem price_singles (hq : 1 ≤ Q) (hs : s ≤ Q) :
    s * exp (-(α^2/16)*Q) + exp (-((α/4)^2/16)*s) ≤ price α ε R Q s := by
  let b := exp (-(rate α ε R)*s)
  have he : exp (-(α^2/16)*Q) ≤ b := cheaper hs (min_le_left _ _)
  have he' : exp (-((α/4)^2/16)*s) ≤ b :=
    cheaper le_rfl ((min_le_right _ _).trans (min_le_left _ _))
  have hh : (s:ℝ) + 1 ≤ (4+2*(R:ℝ))*Q := by
    refine le_trans ?_ (scale_bound hq)
    linarith only [show (s:ℝ) ≤ Q by exact_mod_cast hs,Nat.cast_nonneg (α:=ℝ) R]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) he').trans ?_
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right hh (exp_pos _).le

theorem price_schedule (hq : 1 ≤ Q) (hs : s ≤ n) :
    2*R*exp (-((ε^2/(2*R))^2/16)*n) ≤ price α ε R Q s := by
  have he : rate α ε R ≤ (ε^2/(2*R))^2/16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  unfold price
  exact mul_le_mul (le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) Q]) (scale_bound hq))
    (cheaper hs he) (by positivity) (by positivity)

theorem price_initial (hq : 1 ≤ Q) (hs : s ≤ Q) :
    initialCost Q R α ε ≤ price α ε R Q s := by
  let b := exp (-(rate α ε R)*s)
  have he : exp (-(α^2/16)*Q) ≤ b := cheaper hs (min_le_left _ _)
  have he' : exp (-((α^3)^2/16)*Q) ≤ b :=
    cheaper hs ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he'' : exp (-((ε^2/(2*R))^2/16)*Q) ≤ b :=
    cheaper hs ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  unfold initialCost price
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) he')
    (mul_le_mul_of_nonneg_left he'' (by positivity))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (scale_bound hq) (exp_pos _).le)
  unfold b
  ring

end
end PCF.Fine
