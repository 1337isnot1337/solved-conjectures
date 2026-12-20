import Conjectures.ErdosFaudreeOrdmanFiveHighRatio

/-! Lower bounds on the selected slack and the simultaneous guarantees
of one side of a rectangle certificate. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
open Grid
noncomputable section

variable {s t : ℝ} {lo hi u : ℕ} {k : Kind} {w : Side}

private theorem rounded_lower (ls : (lo:ℝ) ≤ Q*s) :
    (((Q+lo)/2-Q/3 : ℕ):ℝ) ≤ Q*lower s := by
  have a : Q/3 ≤ (Q+lo)/2 := by unfold Q; omega
  rw [Nat.cast_sub a]
  have l := cast_div_le (Q+lo) 2
  rw [Nat.cast_add,Nat.cast_ofNat] at l
  have q : ((Q/3:ℕ):ℝ) = (Q:ℝ)/3 := by norm_num [Q]
  unfold lower
  linarith only [l,ls,q]

private theorem extra_bound {B z : ℕ} (ls : (lo:ℝ) ≤ Q*s)
    (bb : (Q:ℝ)*big s (reply k s) (finish s t) ≤ B)
    (rh : (Q:ℝ)*reply k s ≤ reward k hi)
    (le : reward k hi ≤ (Q+lo)/2-Q/3)
    (sq : (z+B)^2 ≤ (Q+lo)*((Q+lo)/2-Q/3)) :
    (z:ℝ) ≤ Q*bonus s (reply k s) (finish s t) := by
  have qm := rounded_lower ls
  have qp := q_pos
  have rl : (reward k hi : ℝ) ≤ (((Q+lo)/2-Q/3:ℕ):ℝ) := by exact_mod_cast le
  have g := le_of_mul_le_mul_left (rh.trans (rl.trans qm)) qp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bonus_extra g _) qp.le)
  rw [slack,mul_sub]
  have a : (Q:ℝ)+lo ≤ Q*(1+s) := by linarith only [ls]
  have cs : ((z:ℝ)+B)^2 ≤ ((Q:ℝ)+lo)*(((Q+lo)/2-Q/3:ℕ):ℝ) := by exact_mod_cast sq
  have root : (z:ℝ)+B ≤ Q * Real.sqrt ((1+s)*lower s) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine le_trans (cs.trans (mul_le_mul a qm (by positivity)
      (by linarith only [a,show 0 ≤ (Q:ℝ)+lo by positivity]))) ?_
    have n : 0 ≤ 1+s := nonneg_of_mul_nonneg_right
      ((show (0:ℝ) ≤ Q+lo by positivity).trans a) qp
    have m : 0 ≤ lower s := nonneg_of_mul_nonneg_right
      ((show (0:ℝ) ≤ (((Q+lo)/2-Q/3:ℕ):ℝ) by positivity).trans qm) qp
    rw [Real.sq_sqrt (mul_nonneg n m)]
    exact le_of_eq (by ring)
  linarith only [root,bb]

private theorem normal_bound {B z : ℕ} (gs : Good s (reply k s)) (tp : 0 ≤ t)
    (ls : (lo:ℝ) ≤ Q*s) (bb : (Q:ℝ)*big s (reply k s) (finish s t) ≤ B)
    (rl : ((reward k lo-1:ℕ):ℝ) ≤ Q*reply k s)
    (hz : z+B ≤ Q+lo) (hr : 2*z ≤ 3*(reward k lo-1)) :
    (z:ℝ) ≤ Q*bonus s (reply k s) (finish s t) := by
  have qp := q_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bonus_ge _ _ _) qp.le)
  rw [slack,mul_min_of_nonneg _ _ qp.le]
  have h₁ : (z:ℝ)+B ≤ (Q:ℝ)+lo := by exact_mod_cast hz
  have h₂ : 2*(z:ℝ) ≤ 3*((reward k lo-1:ℕ):ℝ) := by exact_mod_cast hr
  have h₃ : reply k s ≤ big s (reply k s) (finish s t) := by
    have sp := gs.param
    have hh : 0 < finish s t := by
      unfold finish
      linarith only [sp,tp]
    have le : 1 ≤ (1+s)/min (finish s t) (1+s) :=
      (one_le_div (by positivity)).mpr (min_le_right _ _)
    exact le_mul_of_one_le_right gs.pos.le (Real.one_le_sqrt.mpr le)
  exact le_min (by linarith only [ls,h₁,bb])
    (by linarith only [h₂,rl,mul_le_mul_of_nonneg_left h₃ qp.le])

theorem side_bound (gs : Good s (reply k s)) (tp : 0 ≤ t)
    (ll : 6000000 ≤ lo) (uh : hi ≤ Q) (ls : (lo:ℝ) ≤ Q*s) (hs : (Q:ℝ)*s ≤ hi)
    (lt : (u:ℝ) ≤ Q*t) (ok : Side.ok k lo hi u w = true) :
    (Q:ℝ)*small s (reply k s) (finish s t) ≤ smallNum k lo hi u ∧
    (Q:ℝ)*big s (reply k s) (finish s t) ≤ bigNum k hi u w.ratio ∧
    (w.z:ℝ) ≤ Q*bonus s (reply k s) (finish s t) := by
  have le : lo ≤ hi := by exact_mod_cast ls.trans hs
  have hl := reward_lo ll (le.trans uh) ls gs
  have hr := reward_hi (k:=k) (ll.trans le) uh hs
  unfold Side.ok at ok
  obtain ⟨r,z⟩ := of_decide_eq_true ok
  have b := big_bound gs tp hs lt hr r
  refine ⟨small_bound gs tp ls lt hr,b,?_⟩
  rcases z with e|⟨e,f⟩|⟨e,f⟩
  · rw [e,Nat.cast_zero]
    exact mul_nonneg q_pos.le (gs.bonus_nn (finish_ge gs.hi tp))
  · exact normal_bound gs tp ls b hl e f
  exact extra_bound ls b hr e f

end
end ErdosFaudreeOrdmanRectangle.Five.High
