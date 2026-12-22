import Conjectures.MubayiTreeStep
import Conjectures.MubayiForce
import Conjectures.MubayiRatio

/-! From the finite tree optimum to uniform shape bounds. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {l r T : Tree} {a b u v x y t p κ : ℝ}

theorem Feasible.upper (h : Feasible T t p) : p ≤ A t := by
  induction T generalizing t p with
  | stop =>
    rw [Feasible] at h
    exact h.2.2.2.trans (H_le_A h.1 h.2.1)
  | node l r ih jh =>
    rw [Feasible] at h
    obtain ⟨_,_,_,_,_,_,ht,ha,hb,s,f,g,_,hp⟩ := h
    exact hp.trans (join_upper ht ha hb s (ih f) (jh g))

theorem Feasible.range (h : Feasible T t p) : 0 ≤ p ∧ p ≤ g :=
  ⟨h.basic.2,h.upper.trans (A_le_g _)⟩

theorem Best.stop (h : Best .stop κ t p) : p = H t := by
  have ht := h.1.basic.1
  have f := h.1
  rw [Feasible] at f
  exact f.2.2.2.antisymm (le_of_add_le_add_right (h.2 _ _ (terminal ht.1 ht.2)))

theorem Best.minimum (h : Best (.node l r) κ t p) : L t ≤ p := by
  have ht := h.1.basic.1
  exact le_of_add_le_add_right (h.2 _ _ (test _ _ ht.1 ht.2))

theorem Split.bounds (s : Split l r t p a b u v x y) (h : Best (.node l r) κ t p)
    (hk : 3/4 ≤ κ) : 43/100 < t ∧ t ≤ 1/2 ∧ (11/10 ≤ κ → 45/100 < t) ∧
      11/10 ≤ t/a ∧ 11/10 ≤ t/b ∧ 1/12 ≤ a ∧ a ≤ 1 ∧ 1/12 ≤ b ∧ b ≤ 1 := by
  have up := h.1.range.2
  rw [s.value] at up
  have test' (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :=
    (h.2 _ _ (test _ _ h0 h1)).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/100000))
  rw [s.value] at test'
  obtain ⟨ht,ht',ha,_,hb,_⟩ := force s.ht s.ha s.hb s.sum s.left.range.2 s.right.range.2
    up hk test'
  have m := h.minimum
  rw [s.value] at m
  obtain ⟨lo,hi,strong,p1,p2⟩ := join_sharp ht ht' ha hb s.sum s.left.basic.1
    s.right.basic.1 s.left.range s.right.range m hk (s.root_test h (by linarith))
  exact ⟨lo,hi,strong,p1,p2,by linarith,by linarith [s.sum],by linarith,by linarith [s.sum]⟩

theorem Best.cap (h : Best (.node l r) κ t p) (hk : 3/4 ≤ κ) : p ≤ V t := by
  obtain ⟨a,b,u,v,x,y,s⟩ := h.split
  have lo := (s.bounds h hk).1
  have h1 : 0 ≤ t/2-3*g*(1-t) := by unfold g; linarith
  rw [s.value]
  exact (split_upper s.ht s.ha s.hb s.sum s.left.range.2 s.right.range.2).trans
    (sub_le_self _ (by positivity))

end
end LiuMubayiNonjump.Canopy
