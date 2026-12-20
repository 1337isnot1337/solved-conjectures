import Conjectures.ErdosFaudreeOrdmanFiveGrid

/-!
# Directed rewards on the integer grid

Interpolate in s = 2q - 1, using the same two segments and
integer ordinates as the five-cover checker. The upward rounding
loses less than one grid unit.
-/

namespace ErdosFaudreeOrdmanRectangle.Five.Grid

def first (k : Kind) : ℕ := if k = .triple then 211 else 0

def middle (k : Kind) : ℕ := if k = .triple then 2440 else 3580

def last (k : Kind) : ℕ :=
  if k = .triple then 9170 else if k = .cross then 14121 else 14140

def segment (a b l r s : ℕ) := up (((b-s)*l+(s-a)*r)*Q) (10000*(b-a))

def reward (k : Kind) (s : ℕ) :=
  if s ≤ 514800000 then segment 6000000 514800000 (first k) (middle k) s
  else segment 514800000 Q (middle k) (last k) s

private theorem segment_bounds {a b s : ℕ} (l r : ℕ) (ab : a < b) (lo : a ≤ s) (hi : s ≤ b) :
    (segment a b l r s : ℝ) - 1 ≤
      (((b:ℝ)-s)*l + ((s:ℝ)-a)*r)*Q/(10000*((b:ℝ)-a)) ∧
    (((b:ℝ)-s)*l + ((s:ℝ)-a)*r)*Q/(10000*((b:ℝ)-a)) ≤ segment a b l r s := by
  unfold segment
  have h := up_bounds (((b-s)*l+(s-a)*r)*Q) (10000*(b-a))
    (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt ab))
  push_cast [Nat.cast_sub hi,Nat.cast_sub lo,Nat.cast_sub ab.le] at h
  exact h

theorem reward_bounds (k : Kind) (s : ℕ) (lo : 6000000 ≤ s) (hi : s ≤ Q) :
    (reward k s : ℝ) - 1 ≤ Q * k.high ((1 + (s:ℝ)/Q)/2) ∧
      Q * k.high ((1 + (s:ℝ)/Q)/2) ≤ reward k s := by
  by_cases e : s ≤ 514800000
  · have h : (1 + (s:ℝ)/Q)/2 ≤ 5858/10000 := by
      have h' : (s:ℝ) ≤ 514800000 := by exact_mod_cast e
      norm_num [Q]
      linarith
    rw [reward,ite_eq_left e,Kind.high,ite_eq_left h]
    have z : (Q:ℝ)*(((5858/10000-((1 + (s:ℝ)/Q)/2))*k.init +
        (((1+(s:ℝ)/Q)/2)-501/1000)*k.mid) / (5858/10000-501/1000)) =
        (((514800000:ℝ)-s)*first k + ((s:ℝ)-6000000)*middle k)*Q/(10000*((514800000:ℝ)-6000000)) := by
      cases k <;> norm_num [Q,Kind.init,Kind.mid,first,middle] <;> ring
    rw [z]
    simpa only [Nat.cast_ofNat] using segment_bounds (first k) (middle k)
      (by decide : 6000000 < 514800000) lo e
  have h : ¬(1 + (s:ℝ)/Q)/2 ≤ 5858/10000 := by
    have h' : (514800000:ℝ) < s := by exact_mod_cast lt_of_not_ge e
    norm_num [Q]
    linarith
  rw [reward,ite_eq_right e,Kind.high,ite_eq_right h]
  have z : (Q:ℝ)*(((1-((1 + (s:ℝ)/Q)/2))*k.mid +
      (((1+(s:ℝ)/Q)/2)-5858/10000)*k.top) / (1-5858/10000)) =
      (((Q:ℝ)-s)*middle k + ((s:ℝ)-514800000)*last k)*Q/(10000*((Q:ℝ)-514800000)) := by
    cases k <;> norm_num [Q,Kind.mid,Kind.top,middle,last] <;> ring
  rw [z]
  simpa only [Nat.cast_ofNat] using segment_bounds (middle k) (last k)
    (by decide : 514800000 < Q) (le_of_not_ge e) hi

theorem high_mono (k : Kind) : Monotone k.high := by
  intro a b ab
  unfold Kind.high
  split_ifs <;> cases k <;> norm_num [Kind.init,Kind.mid,Kind.top] <;> linarith

end ErdosFaudreeOrdmanRectangle.Five.Grid
