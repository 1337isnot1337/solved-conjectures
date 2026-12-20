import Conjectures.ErdosFaudreeOrdmanFourSquareInput

/-! Append an outside mask to an edge it sees. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

structure Extra (u v p r s : ℝ) : Prop where
  tri : p+r+s ≤ 1
  left : u+2*p+2*r+s ≤ 1
  right : v+2*p+r+2*s ≤ 1
  both : u+v+4*p+2*r+2*s ≤ 1
  threeLeft : 3*u+3*p+3*r+s ≤ 1
  threeRight : 3*v+3*p+r+3*s ≤ 1

variable {Y : Face → Face → ℝ} {i j k : Face} {u v p r s : ℝ}

theorem Extra.symm (a : Extra u v p r s) : Extra v u p s r :=
  ⟨by linarith only [a.tri],by linarith only [a.right],by linarith only [a.left],
    by linarith only [a.both],by linarith only [a.threeRight],by linarith only [a.threeLeft]⟩

theorem Extra.raise (a : Extra u v p r s) (hr : r ≤ 1)
    (hp : p ≤ 1) (hv : v+2*p ≤ 1) :
    Extra (max (-2) u) v p r s := by
  rcases le_total (-2) u with h|h
  · rwa [max_eq_right h]
  rw [max_eq_left h]
  have ht := a.tri
  exact ⟨ht,by linarith,a.right,by linarith,by linarith,a.threeRight⟩

private theorem initial (h : Dual (masks 4) Y) (hp : 527/1000 ≤ Y i j)
    (ac : meet (masks 4) i k) (bc : meet (masks 4) j k) :
    clipped Y i i + 2*Y i j + 2*clipped Y i k + clipped Y j k ≤ 1 ∧
      3*clipped Y i i + 3*Y i j + 3*clipped Y i k + clipped Y j k ≤ 1 := by
  have ab := h.present i j (by linarith)
  have aa := self ab
  have t := quartet h aa ab ac ab ac bc
  rw [clip_edge hp] at t
  have q := h.clipped_profile (by decide : 5 ≤ 5) ![i,i,i,j,k] (by
    intro a b ne
    fin_cases a <;> fin_cases b <;> first
      | exact (ne rfl).elim
      | assumption
      | apply meet_symm; assumption)
  simp [Fin.sum_univ_succ,h.clipped_sym j i,h.clipped_sym k i,h.clipped_sym k j,clip_edge hp] at q
  exact ⟨by linarith only [t],by linarith only [q]⟩

theorem extra (h : Dual (masks 4) Y) (hp : 527/1000 ≤ Y i j)
    (ac : meet (masks 4) i k) (bc : meet (masks 4) j k) :
    Extra (diag Y i) (diag Y j) (Y i j) (clipped Y i k) (clipped Y j k) := by
  have ab := h.present i j (by linarith)
  have aa := self ab
  have bb := self (meet_symm ab)
  have p := triangle h ab ac bc
  rw [clip_edge hp] at p
  have l := initial h hp ac bc
  have r := initial h (show 527/1000 ≤ Y j i by rwa [h.sym]) bc ac
  rw [h.sym j i] at r
  have q := h.clipped_profile (by decide : 5 ≤ 5) ![i,i,j,j,k] (by
    intro a b ne
    fin_cases a <;> fin_cases b <;> first
      | exact (ne rfl).elim
      | assumption
      | apply meet_symm; assumption)
  simp [Fin.sum_univ_succ,h.clipped_sym j i,h.clipped_sym k i,h.clipped_sym k j,clip_edge hp] at q
  have a : Extra (clipped Y i i) (clipped Y j j) (Y i j) (clipped Y i k) (clipped Y j k) :=
    ⟨p,l.1,by linarith only [r.1],by linarith only [q],l.2,by linarith only [r.2]⟩
  have e := edge h hp
  have d (u : Face) : max (-2) (clipped Y u u) = diag Y u := by
    rw [clipped,← max_assoc,max_eq_left (by norm_num : (-10:ℝ) ≤ -2)]
    rfl
  have hr := h.clipped_le i k
  have hs := h.clipped_le j k
  have v : clipped Y j j + 2*Y i j ≤ 1 := by
    linarith only [e.right,show clipped Y j j ≤ diag Y j from
      (le_max_right _ _).trans_eq (d j)]
  have a' := a.raise hr e.one v
  rw [d] at a'
  have a'' := (a'.symm.raise hs e.one e.left).symm
  rwa [d] at a''

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
