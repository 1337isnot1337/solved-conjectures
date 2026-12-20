import Conjectures.ErdosFaudreeOrdmanFourSquareValues
import Conjectures.ErdosFaudreeOrdmanFourSquareOutside

/-! A singleton sees one square edge. All other nonempty outside
masks see the whole square. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

variable {Y : Face → Face → ℝ} {x : Face → ℝ} {i j k : Face} {v : Vec} {m : ℝ}

namespace Frame
variable (f : Frame Y x)

structure Fits (i : Face) (leaf : Bool) : Prop where
  out : ¬ f.inside i
  a : Sees f.a i
  c : Sees f.c i
  b : leaf = false → Sees f.b i
  d : leaf = false → Sees f.d i
  size : leaf = true → i.card = 1

theorem full (out : ¬ f.inside i) (ne : i ≠ ∅) (big : i.card ≠ 1) : f.Fits i false := by
  have ge : 2 ≤ i.card := by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    omega
  have no := out
  unfold inside at out
  push Not at out
  exact ⟨no,
    meet_symm (f.ab.large ge out.2.1),meet_symm (f.cd.large ge out.2.2.2),
    fun _ => meet_symm (f.ab.symm.large ge out.1),
    fun _ => meet_symm (f.cd.symm.large ge out.2.2.1),by simp⟩

theorem single (one : i.card = 1) (a : Sees f.a i) (c : Sees f.c i) :
    f.Fits i true :=
  ⟨fun hi => by linarith [f.size hi],a,c,by simp,by simp,fun _ => one⟩

theorem external (out : ¬ f.inside i) :
    f.row i = ![clipped Y f.a i,clipped Y f.b i,clipped Y f.c i,clipped Y f.d i] := by
  unfold inside at out
  push Not at out
  simp [row,score,Ne.symm out.1,Ne.symm out.2.1,Ne.symm out.2.2.1,Ne.symm out.2.2.2]

variable {leaf : Bool}

theorem outside (h : Dual (masks 4) Y) (fit : f.Fits i leaf) :
    Outside f.board (f.row i) leaf := by
  rw [f.external fit.out]
  constructor
  · intro k
    fin_cases k <;> exact ⟨clipped_ge _ _ _,h.clipped_le _ _⟩
  · exact extra h f.ac fit.a fit.c
  · exact fun l => extra h f.ad fit.a (fit.d l)
  · exact fun l => extra h f.bc (fit.b l) fit.c
  · exact fun l => extra h f.bd (fit.b l) (fit.d l)
  intro l
  exact ⟨h.clipped_zero (fun t => f.ab.only (fit.size l) (meet_symm fit.a) (meet_symm t)),
    h.clipped_zero (fun t => f.cd.only (fit.size l) (meet_symm fit.c) (meet_symm t))⟩

private theorem cross {a c : Face} (h : Dual (masks 4) Y) (high : 527/1000 ≤ Y a c)
    (ai : Sees a i) (aj : Sees a j) (ci : Sees c i) (cj : Sees c j) (ij : Sees i j) :
    Y a c + clipped Y i j + clipped Y a i + clipped Y c i + clipped Y a j + clipped Y c j ≤ 1 := by
  have s := quartet h (h.present a c (by linarith)) ai aj ci cj ij
  rw [clip_edge high] at s
  linarith only [s]

theorem together {floor : ℕ} (h : Dual (masks 4) Y)
    (a : f.Fits i leaf) (b : f.Fits j false) (hi : (floor:ℝ) ≤ 1000*Y i j)
    (hp : 0 < Y i j) : Together f.board (f.row i) (f.row j) (clipped Y i j) leaf floor := by
  have ij := h.present i j hp.ne'
  refine ⟨f.outside h a,f.outside h b,by linarith [le_clipped Y i j],
    ⟨clipped_ge _ _ _,h.clipped_le _ _⟩,?_,?_,?_,?_,?_⟩
  all_goals rw [f.external a.out,f.external b.out]
  · intro k hk
    rcases hk with l|rfl|rfl
    · fin_cases k
      · exact triangle h a.a b.a ij
      · exact triangle h (a.b l) (b.b rfl) ij
      · exact triangle h a.c b.c ij
      exact triangle h (a.d l) (b.d rfl) ij
    · exact triangle h a.a b.a ij
    exact triangle h a.c b.c ij
  · exact cross h f.ac a.a b.a a.c b.c ij
  · exact fun l => cross h f.ad a.a b.a (a.d l) (b.d rfl) ij
  · exact fun l => cross h f.bc (a.b l) (b.b rfl) a.c b.c ij
  exact fun l => cross h f.bd (a.b l) (b.b rfl) (a.d l) (b.d rfl) ij

end Frame

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
