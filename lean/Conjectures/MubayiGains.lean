import Conjectures.MubayiMax
import Conjectures.MubayiDepth

/-! Optima of conditional tree values. A switch from two terminal
children to a stop raises the conditional optimum uniformly. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {t p κ : ℝ} {T : Tree}

def W (T : Tree) (κ : ℝ) : ℝ :=
  sSup {z : ℝ | ∃ t p, Feasible T t p ∧ z = p + κ*t*(1-t)}

theorem Best.eq (h : Best T κ t p) : W T κ = p + κ*t*(1-t) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨t,p,h.1,rfl⟩,?_⟩
  rintro _ ⟨z,q,f,rfl⟩
  exact h.2 _ _ f

theorem W_attained (T : Tree) (κ : ℝ) :
    ∃ t p, Feasible T t p ∧ W T κ = p + κ*t*(1-t) := by
  obtain ⟨t,p,h⟩ := optimum T κ
  exact ⟨t,p,h.1,Best.eq h⟩

theorem Feasible.le (h : Feasible T t p) (κ : ℝ) : p + κ*t*(1-t) ≤ W T κ := by
  obtain ⟨z,q,g⟩ := optimum T κ
  exact (g.2 _ _ h).trans_eq (Best.eq g).symm

theorem W_le_iff (T : Tree) (κ z : ℝ) :
    W T κ ≤ z ↔ ∀ t p, Feasible T t p → p + κ*t*(1-t) ≤ z := by
  refine ⟨fun h _ _ f => (f.le κ).trans h,fun h => ?_⟩
  obtain ⟨t,p,f,e⟩ := W_attained T κ
  exact e.trans_le (h _ _ f)

def off := Tree.node .stop .stop

theorem switch_gain (hκ : 3/4 ≤ κ) : 1/500 ≤ W .stop κ - W off κ := by
  obtain ⟨z,q,f⟩ := optimum off κ
  have h : Best (.node .stop .stop) κ z q := f
  obtain ⟨_,_,_,_,_,_,s⟩ := h.split
  obtain ⟨lo,hi,_⟩ := s.bounds h hκ
  have a := stop_gain lo hi
  have b := (terminal h.1.basic.1.1 h.1.basic.1.2).le κ
  rw [Best.eq f]
  linarith only [a,b,h.cap hκ]

theorem switch_cap (hκ : 3/4 ≤ κ) : W .stop κ - W off κ ≤ g := by
  obtain ⟨t,p,h,e⟩ := W_attained .stop κ
  have h0 := (basic_test off).le κ
  rw [e]
  nlinarith only [h.range.2,h0,mul_nonneg (show 0 ≤ κ by linarith) (sq_nonneg (t-1/2))]

end
end LiuMubayiNonjump.Canopy
