import Conjectures.PCFSurviveLog

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}

def factor (R i j : ℕ) (b : ℝ) := exp (b*(log (remain R j)-log (remain R i)))

theorem factor_chain (R l i j : ℕ) (b : ℝ) :
    factor R l j b = factor R i j b * factor R l i b := by
  unfold factor
  rw [← exp_add]
  congr 1
  ring

theorem factor_le (z : Scale a α ε R q m r J) {b : ℝ} (hb : 0 ≤ b)
    (h : i ≤ j) (h' : j ≤ r) : factor R i j b ≤ 1 := by
  have u := z.pos.trans_le (z.remain_ge h')
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonneg_of_nonpos hb
    (sub_nonpos.mpr (log_le_log u (remain_anti R h)))

def countAt (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (T : Finset V) (ω : Tape V C) (i : ℕ) : ℝ :=
  (singles (stage N A f σ ω i) T).card

theorem iterate_steps (z : Scale a α ε R q m r J) {b δ : ℝ} (hb : 0 ≤ b)
    (hd : 0 ≤ δ) (ok : ∀ l < r, stepOK N A f σ T δ l ω) (hi : i ≤ j) (hj : j ≤ r)
    (rate : ∀ l, i ≤ l → l < j → factor R l (l+1) b ≤
      1 - cost N A (stage N A f σ ω l) (slot f σ l T)) :
    factor R i j b * countAt N A f σ T ω i ≤
      countAt N A f σ T ω j + j*δ*T.card := by
  induction j, hi using Nat.le_induction with
  | base => simp [factor,mul_nonneg,hd]
  | succ j h ih =>
    have h' := ih (Nat.le_of_succ_le hj) (fun l m k => rate l m (Nat.lt_succ_of_lt k))
    have step : (1-cost N A (stage N A f σ ω j) (slot f σ j T)) *
        countAt N A f σ T ω j ≤ countAt N A f σ T ω (j+1) + δ*T.card := ok j hj
    rw [factor_chain R i j, mul_assoc]
    have nn : 0 ≤ factor R j (j+1) b := (exp_pos _).le
    refine (mul_le_mul_of_nonneg_left h' nn).trans ?_
    rw [mul_add]
    have a := (mul_le_mul_of_nonneg_right (rate j h (Nat.lt_succ_self _))
      (show 0 ≤ countAt N A f σ T ω j by unfold countAt; positivity)).trans step
    have d := mul_le_of_le_one_left (show 0 ≤ j*δ*T.card by positivity)
      (factor_le z hb (Nat.le_succ j) hj)
    push_cast
    linarith only [a,d]

end
end PCF
