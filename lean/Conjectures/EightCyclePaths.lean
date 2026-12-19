import Conjectures.EightCycleMidpoint

namespace EightCycle.Base.Frame
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable {Z : Type*} {x y z : Z} {i j h : C} {l₁ l₂ : List C}
variable {G : Frame C Z} {a b c d e u v w : X} {φ : X → Z} {H : SimpleGraph X}

theorem align (h₁ : Good l₁) (h₂ : l₁.length ≤ 8) (h₃ : l₂.length ≤ l₁.length)
    (he : walk G.step x l₁ = walk G.step x l₂) : l₁=l₂ :=
  (G.shortest h₂ (h₃.trans h₂) h₁ he).resolve_right h₃.not_gt

theorem same_tint {u v w : Bool} (h₁ : v ≠ u) (h₂ : w ≠ v) : u = w := by
  cases u <;> cases v <;> cases w <;> simp_all

theorem Projects.across (P : G.Projects φ H) (ho : Ordinary H)
    (ha : live H a) (hb : live H b) (hn : G.tint (φ a) ≠ G.tint (φ b)) :
    H.Adj a b ∨ ∃ u v, H.Adj a u ∧ H.Adj u v ∧ H.Adj v b := by
  have hs {x y : X} (he : H.Adj x y) : G.tint (φ y) ≠ G.tint (φ x) := by
    obtain ⟨i,hi⟩ := P he
    rw [← hi]
    exact G.color _ _
  have two {x y z : X} (h₁ : H.Adj x y) (h₂ : H.Adj y z) : G.tint (φ x) = G.tint (φ z) := by
    have hx := hs h₁
    have hy := hs h₂
    exact same_tint hx hy
  rcases ho.diameter ha hb with (rfl|h|⟨u,h₁,h₂⟩|h)|⟨u,v,w,h₁,h₂,h₃,h₄⟩
  · exact (hn rfl).elim
  · exact Or.inl h
  · exact (hn (two h₁ h₂)).elim
  · exact Or.inr h
  · exact (hn ((two h₁ h₂).trans (two h₃ h₄))).elim

theorem Projects.three (P : G.Projects φ H) (ho : Ordinary H)
    (ha : live H a) (hb : live H b) (hij : i ≠ j) (hjh : j ≠ h)
    (he : G.step h (G.step j (G.step i (φ a))) = φ b) :
    ∃ u v, H.Adj a u ∧ H.Adj u v ∧ H.Adj v b ∧
      G.step i (φ a) = φ u ∧ G.step j (φ u) = φ v ∧ G.step h (φ v) = φ b := by
  have hn : G.tint (φ a) ≠ G.tint (φ b) := by
    have h₁ := G.color i (φ a)
    have h₂ := G.color j (G.step i (φ a))
    have h₃ := G.color h (G.step j (G.step i (φ a)))
    rw [← he,same_tint h₁ h₂]
    exact h₃.symm
  have hg : Good [i,j,h] := by simp [Good,hij,hjh]
  rcases P.across ho ha hb hn with hadj|⟨u,v,h₁,h₂,h₃⟩
  · obtain ⟨k,hk⟩ := P hadj
    have ht := align (G:=G) (x:=φ a) (l₂:=[k]) hg (by simp) (by simp) (he.trans hk.symm)
    simp at ht
  obtain ⟨i',hi⟩ := P h₁
  obtain ⟨j',hj⟩ := P h₂
  obtain ⟨h',hh⟩ := P h₃
  have ht := align (G:=G) (x:=φ a) (l₂:=[i',j',h']) hg (by simp) (by simp)
    (by simp only [walk,hi,hj,hh,he])
  simp only [List.cons.injEq,and_true] at ht
  rcases ht with ⟨rfl,rfl,rfl⟩
  exact ⟨u,v,h₁,h₂,h₃,hi,hj,hh⟩

end
end EightCycle.Base.Frame
