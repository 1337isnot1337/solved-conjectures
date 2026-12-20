import Conjectures.MubayiShapes

/-! Local variations at the root of a finite tree. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {l r T : Tree} {a b u v x y t p κ : ℝ}

def Best (T : Tree) (κ t p : ℝ) : Prop :=
  Feasible T t p ∧ ∀ z q, Feasible T z q → q + κ*z*(1-z) ≤ p + κ*t*(1-t)

theorem Feasible.basic (f : Feasible T t p) : (0 ≤ t ∧ t ≤ 1) ∧ 0 ≤ p := by
  cases T <;> rw [Feasible] at f
  · exact ⟨⟨f.1,f.2.1⟩,f.2.2.1⟩
  obtain ⟨a,b,_,_,_,_,ht,ha,hb,s,_,_,hp,_⟩ := f
  exact ⟨⟨ht,by linarith⟩,hp⟩

theorem terminal (ht : 0 ≤ t) (hu : t ≤ 1) : Feasible .stop t (H t) := by
  rw [Feasible]
  exact ⟨ht,hu,by unfold H; positivity,le_rfl⟩

theorem branch (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : t+a+b=1)
    (fl : Feasible l u x) (fr : Feasible r v y) :
    Feasible (.node l r) t (joinVal t a b u v x y) := by
  rw [Feasible]
  refine ⟨a,b,u,v,x,y,ht,ha,hb,sum,fl,fr,?_,le_rfl⟩
  obtain ⟨⟨hu,hu'⟩,hx⟩ := fl.basic
  obtain ⟨⟨hv,hv'⟩,hy⟩ := fr.basic
  have := sub_nonneg.mpr hu'
  have := sub_nonneg.mpr hv'
  unfold joinVal
  positivity

theorem basic_test (T : Tree) : Feasible T (1/2) (3/64) := by
  cases T with
  | stop => norm_num [Feasible,H]
  | node l r =>
    rw [Feasible]
    exact ⟨1/4,1/4,1/2,1/2,3/64,3/64,by norm_num,by norm_num,by norm_num,
      by norm_num,basic_test l,basic_test r,by norm_num,by norm_num [joinVal]⟩

theorem test (l r : Tree) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Feasible (.node l r) t (L t) := by
  have h := sub_nonneg.mpr ht'
  rw [Feasible]
  refine ⟨(1-t)/2,(1-t)/2,1/2,1/2,3/64,3/64,ht,by positivity,by positivity,
    by ring,basic_test l,basic_test r,by unfold L; positivity,?_⟩
  unfold L joinVal
  exact le_of_eq (by ring)

structure Split (l r : Tree) (t p a b u v x y : ℝ) : Prop where
  ht : 0 ≤ t
  ha : 0 ≤ a
  hb : 0 ≤ b
  sum : t+a+b = 1
  left : Feasible l u x
  right : Feasible r v y
  value : p = joinVal t a b u v x y

theorem Best.split (h : Best (.node l r) κ t p) : ∃ a b u v x y, Split l r t p a b u v x y := by
  have f := h.1
  rw [Feasible] at f
  obtain ⟨a,b,u,v,x,y,ht,ha,hb,s,fl,fr,_,hp⟩ := f
  exact ⟨a,b,u,v,x,y,ht,ha,hb,s,fl,fr,hp.antisymm
    (le_of_add_le_add_right (h.2 _ _ (branch ht ha hb s fl fr)))⟩

end
end LiuMubayiNonjump.Canopy
