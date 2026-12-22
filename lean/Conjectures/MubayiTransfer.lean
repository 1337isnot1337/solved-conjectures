import Conjectures.MubayiDeriv

/-! Vary the split, with the parent root and both normalized child
weightings fixed. The two first-order equations agree after swapping
the children. -/
namespace LiuMubayiNonjump.Canopy

variable {t a b u v x y : ℝ}

theorem transfer_equation (ha : 0 < a) (hb : 0 < b)
    (opt : ∀ c d, 0 ≤ c → 0 ≤ d → c+d=a+b →
      joinVal t c d u v x y ≤ joinVal t a b u v x y) :
    (t/2-3*(a+b)*x)*(a-b) =
      2*t*(b*(v-1/2)^2-a*(u-1/2)^2) + 3*b^2*(x-y) := by
  apply sub_eq_zero.mp
  refine cubic_variation (c := t*(u*(1-u)+v*(1-v)-1)+3*a*x+3*b*y)
    (d := y-x) (r := min a b) (lt_min ha hb) ?_
  intro z hz hz'
  have h₁ := hz'.trans (min_le_left _ _)
  have h₂ := le_trans (neg_le_neg (min_le_right _ _)) hz
  have h := opt (a-z) (b+z) (by linarith) (by linarith) (by ring)
  unfold joinVal at h
  linarith only [h]

private theorem difference (ht : 45/100 < t) (ht' : t ≤ 1/2)
    (ha : 0 < a) (hb : 0 < b) (hs : t+a+b=1)
    (hv : 45/100 < v ∧ v ≤ 1/2) (hx : 48/1000 < x ∧ x < 57/1000)
    (hy : 48/1000 < y ∧ y < 57/1000)
    (opt : ∀ c d, 0 ≤ c → 0 ≤ d → c+d=a+b →
      joinVal t c d u v x y ≤ joinVal t a b u v x y) :
    a-b ≤ 4/100*(a+b) := by
  rcases le_total a b with he|he
  · linarith
  have hp : 0 < t := by linarith
  have eq := transfer_equation ha hb opt
  have h₁ : 130/1000 ≤ t/2-3*(a+b)*x := by
    linarith only [ht,hs,mul_le_mul_of_nonneg_left hx.2.le (add_pos ha hb).le]
  have h₂ : (v-1/2)^2 ≤ 25/10000 := by
    nlinarith only [hv.1,hv.2]
  have h₃ : 2*t*(b*(v-1/2)^2-a*(u-1/2)^2) ≤ b*(25/10000) := by
    have ht'' : 2*t ≤ 1 := by linarith
    have he₁ := mul_le_mul_of_nonneg_left h₂ hb.le
    have he₂ := mul_le_mul_of_nonneg_right ht'' (mul_nonneg hb.le (sq_nonneg (v-1/2)))
    linarith only [he₁,he₂,mul_nonneg hp.le (mul_nonneg ha.le (sq_nonneg (u-1/2)))]
  have h₄ : 3*b^2*(x-y) ≤ 3*b*(55/200)*(9/1000) := by
    have hx' : x-y ≤ 9/1000 := by linarith only [hx.2,hy.1]
    have hb' : b ≤ 55/200 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hx' (sq_nonneg b),
      mul_le_mul_of_nonneg_left hb' hb.le]
  linarith only [hb, he, eq, h₃, h₄, mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr he)]

theorem split_sharp (ht : 45/100 < t) (ht' : t ≤ 1/2)
    (ha : 0 < a) (hb : 0 < b) (hs : t+a+b=1)
    (hu : 45/100 < u ∧ u ≤ 1/2) (hv : 45/100 < v ∧ v ≤ 1/2)
    (hx : 48/1000 < x ∧ x < 57/1000) (hy : 48/1000 < y ∧ y < 57/1000)
    (opt : ∀ c d, 0 ≤ c → 0 ≤ d → c+d=a+b →
      joinVal t c d u v x y ≤ joinVal t a b u v x y) :
    24/100 ≤ a ∧ a ≤ 29/100 ∧ 24/100 ≤ b ∧ b ≤ 29/100 := by
  have h₁ := difference ht ht' ha hb hs hv hx hy opt
  have h₂ := difference (u := v) ht ht' hb ha (by linarith) hu hy hx (by
    intro c d hc hd e
    have o := opt d c hd hc (by linarith)
    unfold joinVal at o ⊢
    linarith only [o])
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

end LiuMubayiNonjump.Canopy
