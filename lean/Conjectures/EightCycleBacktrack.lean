import Conjectures.EightCyclePaths

namespace EightCycle.Base.Frame
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable {Z : Type*} {x y z : Z} {i j h : C} {l₁ l₂ : List C}
variable {G : Frame C Z} {a b c d e u v w : X} {φ : X → Z} {H : SimpleGraph X}

theorem alternatives {k' : C} (he : G.step h (G.step j (G.step i x)) = G.step k' x) :
    (i = j ∧ h = k') ∨ (j = h ∧ i = k') := by
  by_cases hi : i = j
  · subst j
    rw [G.turn] at he
    exact Or.inl ⟨rfl,G.step_inj x he⟩
  by_cases hj : j = h
  · subst h
    rw [G.turn] at he
    exact Or.inr ⟨rfl,G.step_inj x he⟩
  have ht := align (G:=G) (x:=x) (l₁:=[i,j,h]) (l₂:=[k'])
    (by simp [Good,hi,hj]) (by simp) (by simp) he
  simp at ht

theorem Projects.backtrack (P : G.Projects φ H) (ho : Ordinary H)
    (ha : live H a) (hb : live H b) (he : G.step i (φ a) = φ b) :
    H.Adj a b ∨ ∃ u v j, H.Adj a u ∧ H.Adj u v ∧ H.Adj v b ∧
      ((G.step j (φ a) = φ u ∧ G.step j (φ u) = φ v ∧ G.step i (φ v) = φ b) ∨
       (G.step i (φ a) = φ u ∧ G.step j (φ u) = φ v ∧ G.step j (φ v) = φ b)) := by
  have hn : G.tint (φ a) ≠ G.tint (φ b) := by rw [← he];exact (G.color _ _).symm
  rcases P.across ho ha hb hn with ht|⟨u,v,h₁,h₂,h₃⟩
  · exact Or.inl ht
  obtain ⟨j,hj⟩ := P h₁
  obtain ⟨k,hk⟩ := P h₂
  obtain ⟨l,hl⟩ := P h₃
  have ha' : G.step l (G.step k (G.step j (φ a))) = G.step i (φ a) := by rw [hj,hk,hl,he]
  rcases alternatives ha' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨u,v,_,h₁,h₂,h₃,Or.inl ⟨hj,hk,hl⟩⟩
  · exact Or.inr ⟨u,v,_,h₁,h₂,h₃,Or.inr ⟨hj,hk,hl⟩⟩

end
end EightCycle.Base.Frame
