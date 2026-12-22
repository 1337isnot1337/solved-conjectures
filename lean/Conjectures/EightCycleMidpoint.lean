import Conjectures.EightCycleTip

namespace EightCycle.Base.Frame
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable {Z : Type*} {x y z : Z} {i j h : C} {l₁ l₂ : List C}
variable {G : Frame C Z} {a b c d e u v w : X} {φ : X → Z} {H : SimpleGraph X}

theorem midpoint (hn : n=3 ∨ n=4) (ha : G.Near n x y) (hb : ¬ G.Near (n-1) x y) :
    ∃ r i j, G.Tip n r i x ∧ G.Tip n r j y ∧ i ≠ j := by
  obtain ⟨l,hg,ht,rfl⟩ := ha.good
  have hl : l.length = n := by
    have h : ¬l.length ≤ n-1 := fun hh => hb ⟨l,hh,rfl⟩
    omega
  rcases hn with rfl|rfl
  · obtain ⟨i,j,h,rfl⟩ := list_three hl
    simp only [Good] at hg
    exact ⟨G.step i x,i,j,Or.inl ⟨by decide,(G.turn i x).symm⟩,
      Or.inr ⟨h,hg.2.1,rfl⟩,hg.1⟩
  · cases l with
    | nil => simp at hl
    | cons i l =>
      obtain ⟨j,k,h,rfl⟩ := list_three (l:=l) (by simpa using hl)
      simp only [Good] at hg
      refine ⟨G.step j (G.step i x),j,k,Or.inr ⟨i,hg.1.symm,?_⟩,
        Or.inr ⟨h,hg.2.2.1,rfl⟩,hg.2.1⟩
      rw [G.turn,G.turn]

def Diameter (G : Frame C Z) (φ : X → Z) (H : SimpleGraph X) (n : ℕ) :=
  ∀ a, live H a → ∀ b, live H b → G.Near n (φ a) (φ b)

theorem Diameter.center (hn : n=3 ∨ n=4) (ha : G.Diameter φ H n) (hb : ¬ G.Diameter φ H (n-1)) :
    ∃ r, ∀ a, live H a → G.Near 2 r (φ a) := by
  unfold Diameter at hb
  push Not at hb
  obtain ⟨a,h₁,b,h₂,h₃⟩ := hb
  obtain ⟨r,i,j,hi,hj,hne⟩ := midpoint hn (ha a h₁ b h₂) h₃
  exact ⟨r,fun c hc => tips hi hj hne (ha _ h₁ _ hc) (ha _ h₂ _ hc) (by omega)⟩

theorem Projects.center [Nonempty Z] (P : G.Projects φ H) (ho : Ordinary H) :
    ∃ r, ∀ a, live H a → G.Near 2 r (φ a) := by
  have h₄ : G.Diameter φ H 4 := fun _ ha _ hb => P.diameter ho ha hb
  by_cases h₃ : G.Diameter φ H 3
  · by_cases h₂ : G.Diameter φ H 2
    · by_cases h : ∃ a, live H a
      · obtain ⟨a,ha⟩ := h
        exact ⟨φ a,h₂ a ha⟩
      · exact ⟨Classical.arbitrary _,fun a ha => (h ⟨a,ha⟩).elim⟩
    · exact Diameter.center (Or.inl rfl) h₃ h₂
  · exact Diameter.center (Or.inr rfl) h₄ h₃

end
end EightCycle.Base.Frame
