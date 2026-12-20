import Conjectures.ErdosFaudreeOrdmanFourSquareMasks
import Conjectures.ErdosFaudreeOrdmanFourSquareRules

/-! Permuting the two opposite pairs preserves equilibrium.
This permits the first outside singleton to meet vertices 0 and 2. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

variable {Y : Face → Face → ℝ} {x : Face → ℝ} {i j k : Face} {v : Vec} {m : ℝ}

namespace Frame
variable (f : Frame Y x)

def Hot : Prop :=
  93/100 ≤ f.A f.a + f.A f.c ∨ 93/100 ≤ f.A f.a + f.A f.d ∨
  93/100 ≤ f.A f.b + f.A f.c ∨ 93/100 ≤ f.A f.b + f.A f.d

structure Related (v : Vec) (g : Frame Y x) (w : Vec) : Prop where
  same : ∀ i, f.inside i ↔ g.inside i
  total : ∀ i, f.A i = g.A i
  value : ∀ i, f.Q v i = g.Q w i
  hot : f.Hot → g.Hot
  eq : ∀ {m}, Equilibrium f.board v m → Equilibrium g.board w m

variable {f} {g k : Frame Y x} {w u : Vec}

theorem Related.refl (f : Frame Y x) (v : Vec) : f.Related v f v :=
  ⟨fun _ => Iff.rfl,fun _ => rfl,fun _ => rfl,id,fun h => h⟩

theorem Related.trans (a : f.Related v g w) (b : g.Related w k u) : f.Related v k u :=
  ⟨fun i => (a.same i).trans (b.same i),fun i => (a.total i).trans (b.total i),
    fun i => (a.value i).trans (b.value i),fun h => b.hot (a.hot h),fun h => b.eq (a.eq h)⟩

variable (f)

def wa (v : Vec) : Vec := ![v 1,v 0,v 2,v 3]
def wb (v : Vec) : Vec := ![v 0,v 1,v 3,v 2]

theorem relatedA (v : Vec) : f.Related v f.swapA (wa v) := by
  have a (i) : f.A i = f.swapA.A i := by
    simp only [A,swapA]
    ring
  refine ⟨fun i => by simp only [inside,swapA]; tauto,a,fun i => ?_,?_,?_⟩
  · simp [Q,weight,row,swapA,wa,Fin.sum_univ_succ]
    ring
  · simp only [Hot,← a]
    simp only [swapA]
    tauto
  intro m e
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [wa] <;> apply e.nn
  · have h := e.one
    simp [wa,Fin.sum_univ_succ] at h ⊢
    linarith only [h]
  intro i
  have h0 := e.row 0
  have h1 := e.row 1
  have h2 := e.row 2
  have h3 := e.row 3
  simp [mass,board,Board.matrix,Fin.sum_univ_succ] at h0 h1 h2 h3
  fin_cases i <;> simp [mass,board,Board.matrix,Fin.sum_univ_succ,wa,swapA] <;>
    linarith only [h0,h1,h2,h3]

theorem relatedB (v : Vec) : f.Related v f.swapB (wb v) := by
  have a (i) : f.A i = f.swapB.A i := by
    simp only [A,swapB]
    ring
  refine ⟨fun i => by simp only [inside,swapB]; tauto,a,fun i => ?_,?_,?_⟩
  · simp [Q,weight,row,swapB,wb,Fin.sum_univ_succ]
    ring
  · simp only [Hot,← a]
    simp only [swapB]
    tauto
  intro m e
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [wb] <;> apply e.nn
  · have h := e.one
    simp [wb,Fin.sum_univ_succ] at h ⊢
    linarith only [h]
  intro i
  have h0 := e.row 0
  have h1 := e.row 1
  have h2 := e.row 2
  have h3 := e.row 3
  simp [mass,board,Board.matrix,Fin.sum_univ_succ] at h0 h1 h2 h3
  fin_cases i <;> simp [mass,board,Board.matrix,Fin.sum_univ_succ,wb,swapB] <;>
    linarith only [h0,h1,h2,h3]

theorem orient (v : Vec) (nz : i ≠ ∅) :
    ∃ (g : Frame Y x) (w : Vec), f.Related v g w ∧ Sees g.a i ∧ Sees g.c i := by
  rcases f.ab.hit nz with a|b <;> rcases f.cd.hit nz with c|d
  · exact ⟨f,v,.refl f v,meet_symm a,meet_symm c⟩
  · exact ⟨f.swapB,wb v,f.relatedB v,meet_symm a,meet_symm d⟩
  · exact ⟨f.swapA,wa v,f.relatedA v,meet_symm b,meet_symm c⟩
  exact ⟨f.swapA.swapB,wb (wa v),(f.relatedA v).trans (f.swapA.relatedB _),
    meet_symm b,meet_symm d⟩

theorem hot_frame (hot : f.Hot) : ∃ g : Frame Y x, 93/100 ≤ g.A g.a + g.A g.c := by
  rcases hot with ac|ad|bc|bd
  · exact ⟨f,ac⟩
  · refine ⟨f.swapB,?_⟩
    rw [← (f.relatedB 0).total,← (f.relatedB 0).total]
    exact ad
  · refine ⟨f.swapA,?_⟩
    rw [← (f.relatedA 0).total,← (f.relatedA 0).total]
    exact bc
  refine ⟨f.swapA.swapB,?_⟩
  have e := (f.relatedA 0).trans (f.swapA.relatedB _)
  rw [← e.total,← e.total]
  exact bd

end Frame

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
