import Conjectures.ErdosFaudreeOrdmanFiveHighCheck
import Conjectures.ErdosFaudreeOrdmanFiveEndpoint

/-! Bounds on the two endpoint amounts over an entire rectangle.
For the larger amount, compare the ratio to its value at the
largest first coordinate and smallest second coordinate. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
open Grid
noncomputable section

variable {s t : ℝ} {lo hi u r : ℕ} {k : Kind}

theorem finish_ge (hs : s ≤ 1) (ht : 0 ≤ t) : s ≤ finish s t := by
  unfold finish
  linarith only [hs,ht]

private theorem min_half (i j : ℕ) :
    ((min i ((i+j)/2) : ℕ) : ℝ) ≤ ((i:ℝ)+j)/2 := by
  have e := cast_div_le (i+j) 2
  push_cast at e
  have l : ((min i ((i+j)/2) : ℕ) : ℝ) ≤ (((i+j)/2 : ℕ):ℝ) :=
    by exact_mod_cast min_le_right i ((i+j)/2)
  linarith

private theorem min_whole (i j : ℕ) : ((min i ((i+j)/2) : ℕ) : ℝ) ≤ i :=
  by exact_mod_cast min_le_left i ((i+j)/2)

private theorem ratio_bound (sp : 0 ≤ s) (tp : 0 ≤ t)
    (hs : (Q:ℝ)*s ≤ hi) (ht : (u:ℝ) ≤ Q*t)
    (hr : (Q+hi)*Q^2 ≤ r^2*(Q+min hi ((hi+u)/2))) :
    (Q:ℝ) * Real.sqrt ((1+s) / min (finish s t) (1+s)) ≤ r := by
  have qp := q_pos
  have hp : 0 < min (finish s t) (1+s) := by unfold finish; positivity
  have qh : 0 < (Q:ℝ) + hi := by positivity
  have cert : ((Q:ℝ)+hi)*Q^2 ≤ (r:ℝ)^2*((Q:ℝ)+(min hi ((hi+u)/2):ℕ)) := by
    exact_mod_cast hr
  have cross : ((Q:ℝ)+(min hi ((hi+u)/2):ℕ)) * (1+s) ≤
      ((Q:ℝ)+hi) * min (finish s t) (1+s) := by
    rcases min_choice (finish s t) (1+s) with e|e
    · rw [e,finish]
      linarith only [mul_le_mul_of_nonneg_right (min_half hi u) (show 0 ≤ 1+s by positivity),
        mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+t by positivity),
        mul_le_mul_of_nonneg_right ht (show 0 ≤ 1+s by positivity)]
    rw [e]
    exact mul_le_mul_of_nonneg_right (add_le_add_right (min_whole hi u) _) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc]
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ qh
  linarith only [mul_le_mul_of_nonneg_left cross (sq_nonneg (r:ℝ)),
    mul_le_mul_of_nonneg_right cert (show 0 ≤ 1+s by positivity)]

theorem reward_hi (lh : 6000000 ≤ hi) (uh : hi ≤ Q) (hs : (Q:ℝ)*s ≤ hi) :
    (Q:ℝ)*reply k s ≤ reward k hi := by
  refine le_trans ?_ (reward_bounds k hi lh uh).2
  apply mul_le_mul_of_nonneg_left _ q_pos.le
  apply high_mono
  have le := (le_div_iff₀ q_pos).mpr ((mul_comm _ _).trans_le hs)
  linarith only [le]

theorem reward_lo (ll : 6000000 ≤ lo) (ul : lo ≤ Q) (hs : (lo:ℝ) ≤ Q*s)
    (gs : Good s (reply k s)) :
    ((reward k lo - 1 : ℕ):ℝ) ≤ Q*reply k s := by
  by_cases h : 1 ≤ reward k lo
  · rw [Nat.cast_sub h,Nat.cast_one]
    refine (reward_bounds k lo ll ul).1.trans (mul_le_mul_of_nonneg_left (high_mono k ?_) q_pos.le)
    have le := (div_le_iff₀ q_pos).mpr (hs.trans_eq (mul_comm _ _))
    linarith only [le]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
  exact mul_nonneg q_pos.le gs.pos.le

theorem small_bound (gs : Good s (reply k s)) (tp : 0 ≤ t)
    (ls : (lo:ℝ) ≤ Q*s) (lt : (u:ℝ) ≤ Q*t)
    (rh : (Q:ℝ)*reply k s ≤ reward k hi) :
    (Q:ℝ) * small s (reply k s) (finish s t) ≤ smallNum k lo hi u := by
  have qp := q_pos
  have rp := gs.pos
  have low : (Q:ℝ)+(min lo ((lo+u)/2):ℕ) ≤ Q * min (finish s t) (1+s) := by
    rcases min_choice (finish s t) (1+s) with e|e
    · rw [e,finish]
      linarith only [ls,lt,min_half lo u]
    rw [e]
    linarith only [ls,min_whole lo u]
  have den := gs.cap (finish_ge gs.hi tp)
  have cert := up_ge (reward k hi * reward k hi) (Q + min lo ((lo+u)/2))
    (Nat.add_pos_left (by decide) _)
  change (_:ℝ) ≤ (smallNum k lo hi u:ℝ) * _ at cert
  rw [Nat.cast_add,Nat.cast_mul] at cert
  rw [small,← mul_div_assoc]
  apply (div_le_iff₀ den).mpr
  apply le_of_mul_le_mul_left _ qp
  linarith only [cert,pow_le_pow_left₀ (by positivity) rh 2,
    mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ smallNum k lo hi u by positivity)]

theorem big_bound (gs : Good s (reply k s)) (tp : 0 ≤ t)
    (hs : (Q:ℝ)*s ≤ hi) (ht : (u:ℝ) ≤ Q*t)
    (rh : (Q:ℝ)*reply k s ≤ reward k hi)
    (hr : (Q+hi)*Q^2 ≤ r^2*(Q+min hi ((hi+u)/2))) :
    (Q:ℝ) * big s (reply k s) (finish s t) ≤ bigNum k hi u r := by
  have le := ratio_bound gs.param.le tp hs ht hr
  have qp := q_pos
  have cert := up_ge (reward k hi * r) Q (by decide)
  rw [Nat.cast_mul] at cert
  unfold bigNum big
  apply le_of_mul_le_mul_left _ qp
  linarith only [cert,mul_le_mul rh le (by positivity) (by positivity)]

end
end ErdosFaudreeOrdmanRectangle.Five.High
