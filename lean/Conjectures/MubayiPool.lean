import Conjectures.MubayiReplace

/-! A family of positions in a common tree. The lower estimate uses
all positions together, and the upper estimate uses one position. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

structure Pool (I : Type) (a b : ℝ) where
  plug : (I → Tree) → Tree
  gain : ∀ {f h : I → Tree} {d : ℝ}, 0 ≤ d → (∀ i, Lower (f i) (h i) d) →
    ∀ κ : ℝ, 3/4 ≤ κ → a*d ≤ W (plug h) κ - W (plug f) κ
  cost : ∀ {f h : I → Tree} {d : ℝ}, 0 ≤ d → ∀ j : I, (∀ i, i ≠ j → f i = h i) →
    Raise (f j) (h j) d → Step (b*d) (plug f) (plug h)

def initial : Pool Unit ((1/12)^3) 1 where
  plug f := .node (f ()) .stop
  gain := by
    intro f h d hd diff κ hk
    simpa using propagate (diff ()) (lower_same .stop) hd le_rfl hk
      (by norm_num : (0:ℝ) ≤ 1/12) (.inl le_rfl)
  cost := by
    intro f h d hd j _ diff κ hk
    cases j
    simpa using propagate_upper diff (raise_same .stop) hd le_rfl hk (.inl le_rfl)

variable {I : Type} {a b : ℝ}

def Pool.double (s : Pool I a b) : Pool (I × Bool) (a*(2*P)) (b*Q) where
  plug f := s.plug fun i => .node (f (i,false)) (f (i,true))
  gain := by
    intro f h d hd diff κ hk
    rw [show a*(2*P)*d=a*(P*(d+d)) by ring]
    exact s.gain (by unfold P; positivity) (fun i =>
      (diff (i,false)).pair (diff (i,true)) hd hd) κ hk
  cost := by
    rintro f h d hd ⟨i,j⟩ same diff
    rw [mul_assoc]
    apply s.cost (by unfold Q; positivity) i
    · intro k ne
      rw [same (k,false) (by simp [ne]),same (k,true) (by simp [ne])]
    cases j
    · rw [same (i,true) (by simp)]
      simpa using diff.pair (raise_same (h (i,true))) hd le_rfl
    rw [same (i,false) (by simp)]
    simpa using (raise_same (h (i,false))).pair diff le_rfl hd

end
end LiuMubayiNonjump.Canopy
