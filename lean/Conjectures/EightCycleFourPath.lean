import Conjectures.EightCycleBacktrack

namespace EightCycle.Base.Frame
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable {Z : Type*} {x y z : Z} {i j h : C} {l₁ l₂ : List C}
variable {G : Frame C Z} {a b c d e u v w : X} {φ : X → Z} {H : SimpleGraph X}

variable {k' : C} {r' : Z}

def leaf (G : Frame C Z) (r : Z) (i h : C) (x : Z) :=
  i ≠ h ∧ x = G.step h (G.step i r)

def Center (G : Frame C Z) (φ : X → Z) (H : SimpleGraph X) (r : Z) :=
  ∀ a, live H a → G.Near 2 r (φ a)

theorem Projects.parent (P : G.Projects φ H) (hc : G.Center φ H r') (ha : G.leaf r' i h (φ a))
    (hab : H.Adj a b) : G.step h (φ a) = φ b ∧ φ b = G.step i r' := by
  obtain ⟨j,hj⟩ := P hab
  have hm : h = j := by
    by_contra hne
    have hg : Good [i,h,j] := by simp [Good,ha.1,hne]
    have hs := (hc b ⟨a,hab.symm⟩).min (by decide) (by simp) hg
      (by simp only [walk,← ha.2,hj])
    simp at hs
  subst j
  exact ⟨hj,by rw [← hj,ha.2,G.turn]⟩

theorem Projects.four (P : G.Projects φ H) (hf : Four H a u v w b)
    (hg : Good [h,i,j,k']) (he : walk G.step (φ a) [h,i,j,k'] = φ b) :
    G.step h (φ a) = φ u ∧ G.step i (φ u) = φ v ∧
    G.step j (φ v) = φ w ∧ G.step k' (φ w) = φ b := by
  obtain ⟨h',hh⟩ := P hf.1
  obtain ⟨i',hi⟩ := P hf.2.1
  obtain ⟨j',hj⟩ := P hf.2.2.1
  obtain ⟨k,hk⟩ := P hf.2.2.2
  have ht := align (G:=G) (x:=φ a) (l₂:=[h',i',j',k]) hg (by simp) (by simp)
    (by rw [he];simp only [walk,hh,hi,hj,hk])
  simp only [List.cons.injEq,and_true] at ht
  rcases ht with ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨hh,hi,hj,hk⟩

theorem leaf.walk_four (ha : G.leaf r' i h (φ a)) (hb : G.leaf r' j k' (φ b)) :
    walk G.step (φ a) [h,i,j,k'] = φ b := by
  simp only [walk,ha.2,hb.2]
  rw [G.turn,G.turn]

theorem Projects.far (P : G.Projects φ H) (ha : G.leaf r' i h (φ a))
    (hb : G.leaf r' j k' (φ b)) (hne : i ≠ j) : ¬ Close H a b := by
  intro hx
  have hg : Good [h,i,j,k'] := by simp [Good,ha.1.symm,hne,hb.1]
  have ht := (P.close hx).min (by decide) (by simp) hg (ha.walk_four hb)
  simp at ht

end
end EightCycle.Base.Frame
