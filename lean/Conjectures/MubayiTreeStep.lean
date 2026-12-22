import Conjectures.MubayiTree

/-! The parent interacts with each subtree only through its mass
and its root. A best weighting therefore restricts to best weightings. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {l r : Tree} {a b u v x y t p κ : ℝ}

theorem split_difference {u' v' x' y' : ℝ} (ha : 0 < a) (hb : 0 < b) :
    joinVal t a b u' v' x' y' - joinVal t a b u v x y =
      a^3 * ((x'+t/a*u'*(1-u')) - (x+t/a*u*(1-u))) +
      b^3 * ((y'+t/b*v'*(1-v')) - (y+t/b*v*(1-v))) := by
  unfold joinVal
  field_simp
  ring

theorem Split.children (s : Split l r t p a b u v x y) (h : Best (.node l r) κ t p)
    (ha : 0 < a) (hb : 0 < b) : Best l (t/a) u x ∧ Best r (t/b) v y := by
  have cmp {i j z w} (fl : Feasible l i z) (fr : Feasible r j w) :
      joinVal t a b i j z w - joinVal t a b u v x y ≤ 0 := by
    have g := h.2 _ _ (branch s.ht s.ha s.hb s.sum fl fr)
    rw [s.value] at g
    exact sub_nonpos.mpr (le_of_add_le_add_right g)
  refine ⟨⟨s.left,?_⟩,⟨s.right,?_⟩⟩
  · intro z w f
    have g := cmp f s.right
    rw [split_difference ha hb,sub_self,mul_zero,add_zero] at g
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right g (by positivity))
  intro z w f
  have g := cmp s.left f
  rw [split_difference ha hb,sub_self,mul_zero,zero_add] at g
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right g (by positivity))

theorem Split.reweight (s : Split l r t p a b u v x y) (h : Best (.node l r) κ t p)
    (z c d : ℝ) (hz : 0 ≤ z) (hc : 0 ≤ c) (hd : 0 ≤ d) (e : z+c+d=1) :
    joinVal z c d u v x y + κ*z*(1-z) ≤ p + κ*t*(1-t) :=
  h.2 _ _ (branch hz hc hd e s.left s.right)

theorem Split.root_test (s : Split l r t p a b u v x y) (h : Best (.node l r) κ t p)
    (ht : t < 1) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    joinVal z ((1-z)*(a/(1-t))) ((1-z)*(b/(1-t))) u v x y + κ*z*(1-z) ≤
      joinVal t a b u v x y + κ*t*(1-t) := by
  have ha := s.ha
  have hb := s.hb
  have h1 := sub_nonneg.mpr hz'
  have h2 := sub_pos.mpr ht
  rw [← s.value]
  apply s.reweight h _ _ _ hz (by positivity) (by positivity)
  field_simp
  linarith only [congrArg (fun w => (1-z)*w) s.sum]

theorem Split.move (s : Split l r t p a b u v x y) (h : Best (.node l r) κ t p)
    (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (e : c+d=a+b) :
    joinVal t c d u v x y ≤ joinVal t a b u v x y := by
  rw [← s.value]
  exact le_of_add_le_add_right
    (s.reweight h _ _ _ s.ht hc hd (by linarith only [e,s.sum]))

end
end LiuMubayiNonjump.Canopy
