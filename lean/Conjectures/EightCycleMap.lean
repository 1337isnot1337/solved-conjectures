import Conjectures.EightCycleWords
import Conjectures.EightCycleOpposite

namespace EightCycle.Base.Frame
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable {Z : Type*} {x y z : Z} {i j h : C} {l₁ l₂ : List C}
variable {G : Frame C Z} {a b c d e u v w : X} {φ : X → Z} {H : SimpleGraph X}

def Projects (G : Frame C Z) (φ : X → Z) (H : SimpleGraph X) :=
  ∀ ⦃a b⦄, H.Adj a b → ∃ i, G.step i (φ a) = φ b

def Near (G : Frame C Z) (n : ℕ) (x y : Z) :=
  ∃ l, l.length ≤ n ∧ walk G.step x l = y

theorem Near.good (h : G.Near n x y) : ∃ l, Good l ∧ l.length ≤ n ∧ walk G.step x l = y := by
  obtain ⟨l,hl,rfl⟩ := h
  obtain ⟨b,hb,he,ht⟩ := G.reduce x l
  refine ⟨b,hb,?_,he.symm⟩
  rcases ht with rfl|ht <;> omega

theorem Near.le (h : G.Near n x y) (hn : n ≤ m) : G.Near m x y := by
  obtain ⟨l,hl,he⟩ := h
  exact ⟨l,hl.trans hn,he⟩

theorem Near.min (h : G.Near n x y) (hn : n ≤ 8) (hl : l₁.length ≤ 8)
    (hg : Good l₁) (he : walk G.step x l₁ = y) : l₁.length ≤ n := by
  obtain ⟨l,hg',hl',he'⟩ := h.good
  rwa [G.unique x l₁ l hl (hl'.trans hn) hg hg' (he.trans he'.symm)]

theorem Projects.close (P : G.Projects φ H) (hc : Close H a b) :
    G.Near 3 (φ a) (φ b) := by
  rcases hc with rfl|h|⟨c,h₁,h₂⟩|⟨c,d,h₁,h₂,h₃⟩
  · exact ⟨[],by simp,rfl⟩
  · obtain ⟨i,hi⟩ := P h
    exact ⟨[i],by simp,hi⟩
  · obtain ⟨i,hi⟩ := P h₁
    obtain ⟨j,hj⟩ := P h₂
    exact ⟨[i,j],by simp,by simp only [walk,hi,hj]⟩
  · obtain ⟨i,hi⟩ := P h₁
    obtain ⟨j,hj⟩ := P h₂
    obtain ⟨k,hk⟩ := P h₃
    exact ⟨[i,j,k],by simp,by simp only [walk,hi,hj,hk]⟩

theorem Projects.diameter (P : G.Projects φ H) (ho : Ordinary H) (ha : live H a) (hb : live H b) :
    G.Near 4 (φ a) (φ b) := by
  rcases ho.diameter ha hb with ht|⟨u,v,w,h₁,h₂,h₃,h₄⟩
  · exact (P.close ht).le (by decide)
  obtain ⟨i,hi⟩ := P h₁
  obtain ⟨j,hj⟩ := P h₂
  obtain ⟨k,hk⟩ := P h₃
  obtain ⟨l,hl⟩ := P h₄
  exact ⟨[i,j,k,l],by simp,by simp only [walk,hi,hj,hk,hl]⟩

end
end EightCycle.Base.Frame
