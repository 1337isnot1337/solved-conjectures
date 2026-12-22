import Conjectures.MubayiTreeOpt
import Conjectures.MubayiValues
import Conjectures.MubayiTransfer

/-! At a conditional optimum below the first level all the child masses
lie in [0.24,0.29] after normalization. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {l r T : Tree} {a b u v x y t p κ : ℝ}

theorem Best.deep (h : Best T κ t p) (hk : 11/10 ≤ κ) :
    (45/100 < t ∧ t ≤ 1/2) ∧ 48/1000 < p ∧ p < 57/1000 := by
  have hk' : 3/4 ≤ κ := by linarith
  cases T with
  | stop =>
    have z (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) := h.2 _ _ (terminal hq hq')
    rw [h.stop] at z
    obtain ⟨_,hi,m⟩ := stop_sharp h.1.basic.1.1 h.1.basic.1.2 hk' z
    exact ⟨⟨m hk,hi⟩,sharp_value (m hk) hi (.inl h.stop)⟩
  | node l r =>
    obtain ⟨a,b,u,v,x,y,s⟩ := h.split
    obtain ⟨_,hi,m,_⟩ := s.bounds h hk'
    exact ⟨⟨m hk,hi⟩,sharp_value (m hk) hi (.inr ⟨h.minimum,h.cap hk'⟩)⟩

theorem Split.deep (s : Split l r t p a b u v x y) (h : Best (.node l r) κ t p)
    (hk : 11/10 ≤ κ) :
    24/100 ≤ a ∧ a ≤ 29/100 ∧ 24/100 ≤ b ∧ b ≤ 29/100 := by
  obtain ⟨_,hi,m,p1,p2,ha,_,hb,_⟩ := s.bounds h (by linarith)
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  obtain ⟨f,g⟩ := s.children h ha' hb'
  obtain ⟨hu,hx⟩ := f.deep p1
  obtain ⟨hv,hy⟩ := g.deep p2
  exact split_sharp (m hk) hi ha' hb' s.sum hu hv hx hy (s.move h)

end
end LiuMubayiNonjump.Canopy
