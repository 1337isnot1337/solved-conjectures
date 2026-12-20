import Conjectures.ErdosFaudreeOrdmanFourSquareScalar

/-! Adaptive residual estimates. They are homogeneous in the deficit
D, so the same inequalities include the case D = 0. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
noncomputable section

def adaptiveRow (D x : ℝ) := 1/7*(D+22/1000)-22/1000*x

private def a : ℝ := 1/7+22/1000
private def b : ℝ := 1/7-9/10*(22/1000)
private def c : ℝ := 1/7-4/10*(22/1000)

variable {D x y p g : ℝ}

private theorem inside (hx : x ≤ 1/7-D) : a*D ≤ adaptiveRow D x := by
  unfold a adaptiveRow
  linarith only [hx]

private theorem singleton_row (hx : x ≤ 1/7+9/10*D) : b*D ≤ adaptiveRow D x := by
  unfold b adaptiveRow
  linarith only [hx]

private theorem outside (hx : x ≤ 1/7+4/10*D) : c*D ≤ adaptiveRow D x := by
  unfold c adaptiveRow
  linarith only [hx]

theorem adaptive_nn (hd : 0 ≤ D) (hx : x ≤ 1/7+9/10*D) : 0 ≤ adaptiveRow D x :=
  (mul_nonneg (by norm_num [b] : 0 ≤ b) hd).trans (singleton_row hx)

theorem adaptive_square (hp : 0 < p) (hg : 1/2 ≤ g) (hd : 0 ≤ D)
    (hx : x ≤ 1/7-D) (hy : y ≤ 1/7+4/10*D) :
    Covers p g (adaptiveRow D x) (adaptiveRow D y) D := by
  apply cover_score (c:=2929/10000) hp hg hd (by norm_num) _ (.inr (.inl le_rfl))
  refine half_bound (a:=c) (b:=a) hd (by norm_num [c]) ?_ (outside hy) ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (by norm_num [a,c] : c ≤ a) hd).trans (inside hx)
  · rw [add_mul,add_comm]
    exact add_le_add (inside hx) (outside hy)
  · norm_num [a,c]

theorem adaptive_singleton (hp : 0 < p) (hg : 51627/100000 ≤ g) (hd : 0 ≤ D)
    (hx : x ≤ 1/7-D) (hy : y ≤ 1/7+9/10*D) :
    Covers p g (adaptiveRow D x) (adaptiveRow D y) D := by
  apply cover_score (c:=(1-51627/100000)*5858/10000) hp (by linarith) hd (by norm_num) _
    (.inr (.inr ⟨hg,le_rfl⟩))
  refine half_bound (a:=b) (b:=a) hd (by norm_num [b]) ?_ (singleton_row hy) ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (by norm_num [a,b] : b ≤ a) hd).trans (inside hx)
  · rw [add_mul,add_comm]
    exact add_le_add (inside hx) (singleton_row hy)
  · norm_num [a,b]

theorem adaptive_outside (hp : 0 < p) (hg : 1/2 ≤ g) (hd : 0 ≤ D)
    (hx : x ≤ 1/7+9/10*D) (hy : y ≤ 1/7+4/10*D)
    (mid : 51/100 ≤ p → x+y ≤ 2/7) (high : 56/100 ≤ p → x+y ≤ 2/7-45/100*D) :
    Covers p g (adaptiveRow D x) (adaptiveRow D y) D := by
  have hx' := singleton_row hx
  have hy' := (mul_le_mul_of_nonneg_right (by norm_num [b,c] : b ≤ c) hd).trans (outside hy)
  rcases le_total p (51/100) with h|h
  · apply cover_score (c:=255/1000) hp hg hd (by norm_num) _ (.inl (by linarith))
    apply half_bound (a:=b) (b:=c) hd (by norm_num [b]) hx' hy'
    · rw [add_mul]
      exact add_le_add hx' (outside hy)
    norm_num [b,c]
  rcases le_total p (56/100) with k|k
  · apply cover_score (c:=28/100) hp hg hd (by norm_num) _ (.inl (by linarith))
    apply half_bound (a:=b) (b:=2/7-b) hd (by norm_num [b]) hx' hy'
    · unfold adaptiveRow
      linarith only [mid h]
    norm_num [b]
  apply cover_score (c:=2929/10000) hp hg hd (by norm_num) _ (.inr (.inl le_rfl))
  apply half_bound (a:=b) (b:=2/7+45/100*(22/1000)-b) hd (by norm_num [b]) hx' hy'
  · unfold adaptiveRow
    linarith only [high k]
  norm_num [b]

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
