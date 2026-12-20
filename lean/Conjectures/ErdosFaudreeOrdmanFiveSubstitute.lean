import Conjectures.ErdosFaudreeOrdmanFiveChoice
import Conjectures.ErdosFaudreeOrdmanFiveCurve
import Conjectures.ErdosFaudreeOrdmanFiveHighExtend

/-! Two substitutions at the fixed center penalty. Convexity extends
the tests at the two endpoints to the center in question. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
noncomputable section

structure Directed (s R h b J : ℝ) : Prop where
  good : Good s R
  center : max s (lower s) ≤ h
  neighbor : lower s ≤ J
  nn : 0 ≤ b
  within : b ≤ J
  upper : b ≤ big s R h
  square : b^2 ≤ small s R h * J

variable {s R t T A D h b J c K m n p u : ℝ}

theorem Directed.replace (g : Directed s R h b J)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (bound : ∀ a, selected s R u a →
      Real.sqrt (value s R h a)*m ≤ p+n*Real.sqrt (slack s R h a)) :
    Real.sqrt b*m ≤ p+n*Real.sqrt (J-b) := by
  have hs := (max_le_iff.mp g.center).1
  have gs := g.good
  have left := bound .small (.inl rfl)
  have right := bound _ (.inr rfl)
  simp only [value,ite_true,slack,Real.sqrt_zero,mul_zero,add_zero] at left
  unfold pick at right
  split at right
  · exact improved hp hn (gs.small_pos hs) g.nn g.within g.upper (gs.big_pos hs)
      (by linarith only [gs.param]) (by unfold lower; linarith only [gs.param])
      g.neighbor (gs.big_sq hs) g.square right
  exact standard hm hn (gs.small_pos hs) g.nn g.within g.upper (gs.big_le hs)
    (gs.big_sq hs) g.square left right

private theorem flip (e : fits A D n b J c K) : fits A D n c K b J := by
  unfold fits
  rw [mul_comm (Real.sqrt c),mul_comm (Real.sqrt K)]
  exact e

theorem Directed.both (g : Directed s R h b J) (f : Directed t T h c K)
    (pa : 3/2 ≤ A) (pd : 0 ≤ D)
    (right : ∀ a d, selected s R (finish s t) a → selected t T (finish s t) d →
      check s R t T A D (finish s t) a d) :
    fits A D (pay s t h) b (J-b) c (K-c) := by
  have la : 0 ≤ A := by linarith only [pa]
  have hl : start s t ≤ h := max_le g.center f.center
  have pp : 0 ≤ A * pay s t h :=
    mul_nonneg la (le_trans (by linarith only [g.good.param,f.good.param]) (le_max_left _ _))
  have step (a d : Shape) (ha : selected s R (finish s t) a)
      (hd : selected t T (finish s t) d) : check s R t T A D h a d :=
    extend g.good f.good (valid_of_selected ha) (valid_of_selected hd) la pd hl
      (start_check g.good f.good pa pd _ _) (right a d ha hd)
  have apply_one (a : Shape) (ha : selected s R (finish s t) a) :
      fits A D (pay s t h) (value s R h a) (slack s R h a) c (K-c) := by
    apply flip
    unfold fits
    rw [mul_comm (Real.sqrt (K-c)),← mul_assoc D]
    apply f.replace (u:=finish s t) pp (Real.sqrt_nonneg _)
      (mul_nonneg pd (Real.sqrt_nonneg _))
    intro d hd
    rw [mul_assoc D,mul_comm (Real.sqrt (slack s R h a))]
    exact flip (step a d ha hd)
  unfold fits
  rw [mul_comm (Real.sqrt (J-b)),← mul_assoc D]
  apply g.replace (u:=finish s t) pp (Real.sqrt_nonneg _) (mul_nonneg pd (Real.sqrt_nonneg _))
  intro a ha
  rw [mul_assoc D,mul_comm (Real.sqrt (K-c))]
  exact apply_one a ha

end
end ErdosFaudreeOrdmanRectangle.Five.High
