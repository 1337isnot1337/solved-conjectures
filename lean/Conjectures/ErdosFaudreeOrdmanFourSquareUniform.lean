import Conjectures.ErdosFaudreeOrdmanFourSquareScalar

/-! A uniform test vector of mass 1/20 at each of the four square
vertices gives three useful lower bounds on the residual expression. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
noncomputable section

def uniformRow (x : ℝ) := 1/7*(1+4/20)-x/20

theorem uniform_nn {x : ℝ} (hx : x ≤ 1) : 0 ≤ uniformRow x := by
  unfold uniformRow
  linarith only [hx]

private theorem estimate {x y M c : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (h : x+y ≤ M)
    (test : (c-(uniformRow 1+uniformRow (M-1))/2)^2 ≤ uniformRow 1 * uniformRow (M-1)) :
    1*c ≤ halfSum (uniformRow x) (uniformRow y) := by
  refine half_bound (a:=uniformRow 1) (b:=uniformRow (M-1)) zero_le_one
    (uniform_nn le_rfl) ?_ ?_ ?_ test
  all_goals unfold uniformRow; linarith only [hx,hy,h]

theorem uniform_pair {p g x y : ℝ} (hp : 0 < p) (hg : 1/2 ≤ g)
    (hx : x ≤ 1) (hy : y ≤ 1) (bound : x+y ≤ 93/100 ∨ x+y ≤ 1473/1000-p) :
    Covers p g (uniformRow x) (uniformRow y) 1 := by
  rcases le_total p (1/2) with hw|hw
  · have e : x+y ≤ 1473/1000 := by rcases bound with h|h <;> linarith
    exact cover_score (c:=1/4) hp hg zero_le_one le_rfl
      (estimate hx hy e (by norm_num [uniformRow])) (.inl (by linarith))
  rcases le_total p (543/1000) with hm|hm
  · have e : x+y ≤ 973/1000 := by rcases bound with h|h <;> linarith
    exact cover_score (c:=2715/10000) hp hg zero_le_one (by norm_num)
      (estimate hx hy e (by norm_num [uniformRow])) (.inl (by linarith))
  have e : x+y ≤ 93/100 := by rcases bound with h|h <;> linarith
  exact cover_score (c:=2929/10000) hp hg zero_le_one (by norm_num)
    (estimate hx hy e (by norm_num [uniformRow])) (.inr (.inl le_rfl))

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
