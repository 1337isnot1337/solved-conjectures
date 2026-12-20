import Conjectures.ErdosFaudreeOrdmanFourTypes
import Conjectures.ErdosFaudreeOrdmanCappedProfile
import Conjectures.ErdosFaudreeOrdmanTwoDual

/-! Scores on a square edge. Raising a diagonal below −2 to −2
preserves all the displayed two-type estimates. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

structure Edge (u v p : ℝ) : Prop where
  high : 527/1000 ≤ p
  one : p ≤ 1
  left : u + 2*p ≤ 1
  right : v + 2*p ≤ 1
  threeLeft : 3*u + 3*p ≤ 1
  threeRight : 3*v + 3*p ≤ 1
  both : u+v+4*p ≤ 1
  fiveLeft : 3*u+v+6*p ≤ 1
  fiveRight : u+3*v+6*p ≤ 1
  nine : 3*u+3*v+9*p ≤ 1
  sixteen : 6*u+6*v+16*p ≤ 1

def diag (Y : Face → Face → ℝ) (i : Face) := max (-2) (Y i i)

variable {Y : Face → Face → ℝ} {i j k l : Face} {u v p : ℝ}

theorem Edge.symm (e : Edge u v p) : Edge v u p :=
  ⟨e.high,e.one,e.right,e.left,e.threeRight,e.threeLeft,
    by linarith only [e.both],by linarith only [e.fiveRight],
    by linarith only [e.fiveLeft],by linarith only [e.nine],
    by linarith only [e.sixteen]⟩

theorem Edge.halve (e : Edge u v p) : Edge (max (-2) u) v p := by
  rcases le_total (-2) u with h|h
  · rwa [max_eq_right h]
  rw [max_eq_left h]
  have hi := e.one
  have hv := e.right
  have hw := e.threeRight
  exact ⟨e.high,hi,by linarith,hv,by linarith,hw,by linarith,by linarith,
    by linarith,by linarith,by linarith⟩

theorem edge (h : Dual (masks 4) Y) (a : 527/1000 ≤ Y i j) :
    Edge (diag Y i) (diag Y j) (Y i j) := by
  have m := Two.mixed h (h.present i j (by linarith))
  have e : Edge (Y i i) (Y j j) (Y i j) := by
    refine ⟨a,h.entry i j,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have z := m 2 1
      norm_num at z
      linarith only [z]
    · have z := m 1 2
      norm_num at z
      linarith only [z]
    · have z := m 3 1
      norm_num at z
      linarith only [z]
    · have z := m 1 3
      norm_num at z
      linarith only [z]
    · have z := m 2 2
      norm_num at z
      linarith only [z]
    · have z := m 3 2
      norm_num at z
      linarith only [z]
    · have z := m 2 3
      norm_num at z
      linarith only [z]
    · have z := m 3 3
      norm_num at z
      linarith only [z]
    · have z := m 4 4
      norm_num at z
      linarith only [z]
  exact e.halve.symm.halve.symm

theorem meet_symm (h : meet (masks 4) i j) : meet (masks 4) j i := by
  obtain ⟨c,a,b⟩ := h
  exact ⟨c,b,a⟩

theorem self (h : meet (masks 4) i j) : meet (masks 4) i i := by
  obtain ⟨c,a,_⟩ := h
  exact ⟨c,a,a⟩

theorem clip_edge (a : 527/1000 ≤ Y i j) : clipped Y i j = Y i j :=
  max_eq_right (by linarith)

theorem triangle (h : Dual (masks 4) Y) (ab : meet (masks 4) i j)
    (ac : meet (masks 4) i k) (bc : meet (masks 4) j k) :
    clipped Y i j + clipped Y i k + clipped Y j k ≤ 1 := by
  have t := h.clipped_profile (by decide : 3 ≤ 5) ![i,j,k] (by
    intro a b ne
    fin_cases a <;> fin_cases b <;> first | exact (ne rfl).elim | exact ab | exact ac | exact bc | exact meet_symm ab | exact meet_symm ac | exact meet_symm bc)
  simp [Fin.sum_univ_succ] at t
  linarith only [t,h.clipped_sym j i,h.clipped_sym k i,h.clipped_sym k j]

theorem quartet (h : Dual (masks 4) Y) (ab : meet (masks 4) i j)
    (ac : meet (masks 4) i k) (ad : meet (masks 4) i l)
    (bc : meet (masks 4) j k) (bd : meet (masks 4) j l) (cd : meet (masks 4) k l) :
    clipped Y i j + clipped Y i k + clipped Y i l + clipped Y j k +
      clipped Y j l + clipped Y k l ≤ 1 := by
  have t := h.clipped_profile (by decide : 4 ≤ 5) ![i,j,k,l] (by
    intro a b ne
    fin_cases a <;> fin_cases b <;> first
      | exact (ne rfl).elim
      | assumption
      | apply meet_symm; assumption)
  simp [Fin.sum_univ_succ] at t
  linarith only [t,h.clipped_sym j i,h.clipped_sym k i,h.clipped_sym k j,
    h.clipped_sym l i,h.clipped_sym l j,h.clipped_sym l k]

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
