import Conjectures.EightCycleArcs

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

def Close (G : SimpleGraph α) (x y : α) :=
  x=y ∨ G.Adj x y ∨ (∃ u, G.Adj x u ∧ G.Adj u y) ∨
    ∃ u v, G.Adj x u ∧ G.Adj u v ∧ G.Adj v y

def Four (G : SimpleGraph α) (x u v w y : α) :=
  G.Adj x u ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj w y

def TwoArcs (G : SimpleGraph α) (x u y : α) :=
  ∃ a b c d e f, Four G x a b c y ∧ Four G x d e f y ∧ b ≠ e ∧ (u=a ∨ u=d)

theorem Close.symm (h : Close G x y) : Close G y x := by
  rcases h with rfl|h|⟨a,h₁,h₂⟩|⟨a,b,h₁,h₂,h₃⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl ⟨a,h₂.symm,h₁.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨b,a,h₃.symm,h₂.symm,h₁.symm⟩))

theorem arc_close {l : List α} (hl : l.length ≤ 2)
    (ha : ∀ e ∈ arc x l y, G.Adj e.1 e.2) : Close G x y := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
  · simp [arc] at ha
    exact Or.inr (Or.inl ha)
  · simp [arc] at ha
    exact Or.inr (Or.inr (Or.inl ⟨a,ha⟩))
  · simp [arc] at ha
    exact Or.inr (Or.inr (Or.inr ⟨a,b,ha⟩))
  · simp at hl

theorem list_three {l : List α} (h : l.length = 3) : ∃ a b c, l = [a,b,c] := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩ <;> simp_all

theorem opposite (hc : Circuit G x [a,b,c,y,f,e,d]) (hu : Uses x [a,b,c,y,f,e,d] x u) :
    TwoArcs G x u y := by
  have he := hc.edges
  have hs := hc.simple
  simp [steps] at he
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := he
  refine ⟨a,b,c,d,e,f,⟨h₁,h₂,h₃,h₄⟩,⟨h₈.symm,h₇.symm,h₆.symm,h₅.symm⟩,?_,?_⟩
  · simp at hs
    tauto
  · have hn := (List.nodup_cons.mp hs).1
    simp [Uses,steps] at hu hn
    grind

end
end EightCycle
