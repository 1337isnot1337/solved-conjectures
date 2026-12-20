import Conjectures.MubayiChain

/-! At an optimal split, replacing the two subtrees changes their
contributions in proportion to the cubes of their masses. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {l r l' r' : Tree} {κ t p a b u v x y : ℝ}

theorem Split.compare (s : Split l r t p a b u v x y) (h : Best (.node l r) κ t p)
    (ha : 0 < a) (hb : 0 < b) (l' r' : Tree) :
    a^3 * (W l' (t/a) - W l (t/a)) + b^3 * (W r' (t/b) - W r (t/b)) ≤
      W (.node l' r') κ - W (.node l r) κ := by
  obtain ⟨u',x',fl,e⟩ := W_attained l' (t/a)
  obtain ⟨v',y',fr,f⟩ := W_attained r' (t/b)
  obtain ⟨gl,gr⟩ := s.children h ha hb
  rw [e,f,gl.eq,gr.eq,← split_difference ha hb,h.eq,s.value]
  linarith only [(branch s.ht s.ha s.hb s.sum fl fr).le κ]

def Lower (l r : Tree) (d : ℝ) : Prop :=
  ∀ κ : ℝ, 11/10 ≤ κ → d ≤ W r κ - W l κ

def Raise (l r : Tree) (d : ℝ) : Prop :=
  ∀ κ : ℝ, 11/10 ≤ κ → W r κ - W l κ ≤ d

theorem lower_same (l : Tree) : Lower l l 0 := fun _ _ => by rw [sub_self]
theorem raise_same (l : Tree) : Raise l l 0 := fun _ _ => by rw [sub_self]

def P : ℝ := (24/100)^3
def Q : ℝ := (29/100)^3

variable {d e : ℝ}

theorem propagate (hl : Lower l l' d) (hr : Lower r r' e) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hκ : 3/4 ≤ κ) {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1/12 ∨ (11/10 ≤ κ ∧ m ≤ 24/100)) :
    m^3*(d+e) ≤ W (.node l' r') κ - W (.node l r) κ := by
  obtain ⟨t,p,h⟩ := optimum (.node l r) κ
  have g : Best (.node l r) κ t p := h
  obtain ⟨a,b,u,v,x,y,s⟩ := g.split
  obtain ⟨_,_,_,h1,h2,ha,_,hb,_⟩ := s.bounds g hκ
  have small : m ≤ a ∧ m ≤ b := by
    rcases hm' with z|⟨k,z⟩
    · exact ⟨z.trans ha,z.trans hb⟩
    obtain ⟨ca,_,cb,_⟩ := s.deep g k
    exact ⟨z.trans ca,z.trans cb⟩
  rw [mul_add]
  refine le_trans ?_ (s.compare g (by linarith) (by linarith) l' r')
  exact add_le_add (mul_le_mul (pow_le_pow_left₀ hm small.1 3) (hl _ h1) hd (by positivity))
    (mul_le_mul (pow_le_pow_left₀ hm small.2 3) (hr _ h2) he (by positivity))

theorem propagate_upper (hl : Raise l l' d) (hr : Raise r r' e) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hκ : 3/4 ≤ κ) {m : ℝ} (hm : 1 ≤ m ∨ (11/10 ≤ κ ∧ 29/100 ≤ m)) :
    W (.node l' r') κ - W (.node l r) κ ≤ m^3*(d+e) := by
  obtain ⟨t,p,h⟩ := optimum (.node l' r') κ
  have g : Best (.node l' r') κ t p := h
  obtain ⟨a,b,u,v,x,y,s⟩ := g.split
  obtain ⟨_,_,_,h1,h2,ha,ha',hb,hb'⟩ := s.bounds g hκ
  have large : a ≤ m ∧ b ≤ m := by
    rcases hm with z|⟨k,z⟩
    · exact ⟨ha'.trans z,hb'.trans z⟩
    obtain ⟨_,ca,_,cb⟩ := s.deep g k
    exact ⟨ca.trans z,cb.trans z⟩
  have cmp := s.compare g (by linarith) (by linarith) l r
  have h3 := (mul_le_mul_of_nonneg_left (hl _ h1) (pow_nonneg s.ha 3)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.ha large.1 3) hd)
  have h4 := (mul_le_mul_of_nonneg_left (hr _ h2) (pow_nonneg s.hb 3)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.hb large.2 3) he)
  linarith only [cmp,h3,h4]

theorem Lower.pair (hl : Lower l l' d) (hr : Lower r r' e) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Lower (.node l r) (.node l' r') (P*(d+e)) :=
  fun _ k => propagate hl hr hd he (by linarith) (by norm_num) (.inr ⟨k,le_rfl⟩)

theorem Raise.pair (hl : Raise l l' d) (hr : Raise r r' e) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Raise (.node l r) (.node l' r') (Q*(d+e)) :=
  fun _ k => propagate_upper hl hr hd he (by linarith) (.inr ⟨k,le_rfl⟩)

end
end LiuMubayiNonjump.Canopy
