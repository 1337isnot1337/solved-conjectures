import Conjectures.ErdosFaudreeOrdmanFourSquareTest1
import Conjectures.ErdosFaudreeOrdmanFourSquareTest2
import Conjectures.ErdosFaudreeOrdmanFourSquareTest3
import Conjectures.ErdosFaudreeOrdmanFourSquareTest4
import Conjectures.ErdosFaudreeOrdmanFourSquareTest5
import Conjectures.ErdosFaudreeOrdmanFourSquareTest6
import Conjectures.ErdosFaudreeOrdmanFourSquareTest7
import Conjectures.ErdosFaudreeOrdmanFourSquareTest8
import Conjectures.ErdosFaudreeOrdmanFourSquareTest9
import Conjectures.ErdosFaudreeOrdmanFourSquareTest10
import Conjectures.ErdosFaudreeOrdmanFourSquareTest11
import Conjectures.ErdosFaudreeOrdmanFourSquareTest12
import Conjectures.ErdosFaudreeOrdmanFourSquareTest13
import Conjectures.ErdosFaudreeOrdmanFourSquareTest14
import Conjectures.ErdosFaudreeOrdmanFourSquareOrient

/-! Apply the exact simplex inequalities to an oriented high square. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

variable {Y : Face → Face → ℝ} {x : Face → ℝ} {i j k : Face} {v : Vec} {m : ℝ}

namespace Frame
variable (f : Frame Y x)

theorem amounts (h : Dual (masks 4) Y) :
    mass f.board.matrix 1 0 = f.A f.a ∧ mass f.board.matrix 1 1 = f.A f.b ∧
    mass f.board.matrix 1 2 = f.A f.c ∧ mass f.board.matrix 1 3 = f.A f.d := by
  have id (k) (i : Face) (eq : f.row i = f.board.matrix k) :
      mass f.board.matrix 1 k = f.A i := by
    rw [← f.unit,Q,eq]
    simp [weight,mass]
  exact ⟨id _ _ (f.row_a h),id _ _ (f.row_b h),id _ _ (f.row_c h),id _ _ (f.row_d h)⟩

theorem tests (h : Dual (masks 4) Y) (hot : f.Hot) :
    ∃ e, Trigger f.board e ∧ SingleTest true e 27 ∧
      PairTest true 510 e 9 ∧ PairTest true 560 e 0 := by
  obtain ⟨a,b,c,d⟩ := f.amounts h
  rcases hot with ac|ad|bc|bd
  · refine ⟨some (0,2),?_,outside_test_1,outside_test_7,outside_test_11⟩
    rwa [Trigger,a,c]
  · refine ⟨some (0,3),?_,outside_test_2,outside_test_8,outside_test_12⟩
    rwa [Trigger,a,d]
  · refine ⟨some (1,2),?_,outside_test_3,outside_test_9,outside_test_13⟩
    rwa [Trigger,b,c]
  · refine ⟨some (1,3),?_,outside_test_4,outside_test_10,outside_test_14⟩
    rwa [Trigger,b,d]

theorem leaf_cost (h : Dual (masks 4) Y) (hot : f.Hot) (e : Equilibrium f.board v m)
    (one : i.card = 1) : f.Q v i ≤ 1/7 + 9/10 * (1/7-m) := by
  have nz : i ≠ ∅ := by rintro rfl; simp at one
  obtain ⟨g,w,r,a,c⟩ := f.orient v nz
  obtain ⟨_,tr,test,_⟩ := g.tests h (r.hot hot)
  have b := test.bound (g.good h) (r.eq e) (g.outside h (g.single one a c)) tr
  rw [r.value]
  unfold Q
  push_cast at b
  linarith only [b]

theorem other_cost (h : Dual (masks 4) Y) (tr : 93/100 ≤ f.A f.a + f.A f.c)
    (e : Equilibrium f.board v m) (out : ¬ f.inside i) (big : i.card ≠ 1) :
    f.Q v i ≤ 1/7 + 4/10 * (1/7-m) := by
  by_cases nz : i = ∅
  · have empty (k : Face) : score Y k ∅ = 0 := by
      by_cases hk : k = ∅
      · subst k
        have z : Y ∅ ∅ = 0 := by
          by_contra no
          have := h.present _ _ no
          simp [meet,masks] at this
        simp [score,diag,z]
      simp [score,hk,h.clipped_zero (i:=k) (j:=∅) (by simp [meet,masks])]
    have hz : f.Q v i = 0 := by simp [nz,Q,row,weight,Fin.sum_univ_succ,empty]
    linarith only [hz,square_max (f.good h) e]
  have test : Trigger f.board (some (0,2)) := by
    rwa [Trigger,(f.amounts h).1,(f.amounts h).2.2.1]
  have b := outside_test_5.bound (f.good h) e (f.outside h (f.full out nz big)) test
  unfold Q
  push_cast at b
  linarith only [b]

theorem nonempty (h : Dual (masks 4) Y) (hp : 0 < Y i j) : i ≠ ∅ ∧ j ≠ ∅ := by
  have a := h.present i j hp.ne'
  constructor <;> rintro rfl <;> simp [meet,masks] at a

theorem other_pair (h : Dual (masks 4) Y) (e : Equilibrium f.board v m)
    (oi : ¬ f.inside i) (oj : ¬ f.inside j) (bi : i.card ≠ 1) (bj : j.card ≠ 1)
    (above : 51/100 ≤ Y i j) : f.Q v i + f.Q v j ≤ 2/7 - 45/100 * (1/7-m) := by
  have hp : 0 < Y i j := by linarith
  obtain ⟨a,b⟩ := nonempty h hp
  have t := f.together (floor:=510) h (f.full oi a bi) (f.full oj b bj) (by push_cast; linarith) hp
  have pay := outside_test_6.bound (f.good h) e t trivial
  unfold Q
  push_cast at pay
  linarith only [pay]

theorem mixed_pair (h : Dual (masks 4) Y) (hot : f.Hot) (e : Equilibrium f.board v m)
    (oj : ¬ f.inside j) (one : i.card = 1) (bj : j.card ≠ 1)
    (above : 51/100 ≤ Y i j) : f.Q v i + f.Q v j ≤ 2/7 := by
  have hp : 0 < Y i j := by linarith
  obtain ⟨u,z⟩ := nonempty h hp
  obtain ⟨g,w,r,a,c⟩ := f.orient v u
  obtain ⟨_,tr,_,test,_⟩ := g.tests h (r.hot hot)
  have t := g.together (floor:=510) h (g.single one a c) (g.full (mt (r.same j).mpr oj) z bj)
    (by push_cast; linarith) hp
  have pay := test.bound (g.good h) (r.eq e) t tr
  rw [r.value,r.value]
  unfold Q
  push_cast at pay
  linarith only [pay]

theorem mixed_large (h : Dual (masks 4) Y) (hot : f.Hot) (e : Equilibrium f.board v m)
    (oj : ¬ f.inside j) (one : i.card = 1) (bj : j.card ≠ 1)
    (above : 56/100 ≤ Y i j) : f.Q v i + f.Q v j ≤ 2/7 - 45/100 * (1/7-m) := by
  have hp : 0 < Y i j := by linarith
  obtain ⟨u,z⟩ := nonempty h hp
  obtain ⟨g,w,r,a,c⟩ := f.orient v u
  obtain ⟨_,tr,_,_,test⟩ := g.tests h (r.hot hot)
  have t := g.together (floor:=560) h (g.single one a c) (g.full (mt (r.same j).mpr oj) z bj)
    (by push_cast; linarith) hp
  have pay := test.bound (g.good h) (r.eq e) t tr
  rw [r.value,r.value]
  unfold Q
  push_cast at pay
  linarith only [pay]

end Frame

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
