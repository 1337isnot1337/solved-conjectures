import Conjectures.EightCycleAnchors

namespace EightCycle.Router
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable (R : Router G w z P B S)
include R

theorem route (hu : u ∈ insert w P) (hv : v ∈ insert w P)
    (ha : a ∈ B) (hb : b ∈ B) (hua : G.Adj u a) (hvb : G.Adj v b)
    (hne : ¬(u=v ∧ a=b)) : Joins G 8 u a v b := by
  by_cases huv : u=v
  · subst v
    exact (R.common_left hu ha hb hua hvb (fun h => hne ⟨rfl,h⟩)).eight
  by_cases hab : a=b
  · subst b
    exact (R.common_right hu hv ha hua hvb huv).eight
  rcases mem_insert.mp hu with he | hp
  · subst u
    exact R.hub_other (mem_of_mem_insert_of_ne hv (Ne.symm huv)) ha hb hab hvb
  rcases mem_insert.mp hv with he | hq
  · subst v
    exact (R.hub_other hp hb ha (Ne.symm hab) hua).swap
  exact R.two_rows hp hq huv ha hb hab hua hvb

theorem ordinary : Ordinary G := by
  intro u a v b hua hvb hne
  rcases R.span hua with h | h <;> rcases R.span hvb with k | k
  · exact R.route h.1 k.1 h.2 k.2 hua hvb (fun t => hne (.inl t))
  · exact (R.route h.1 k.1 h.2 k.2 hua hvb.symm (fun t => hne (.inr t))).right
  · exact (R.route h.1 k.1 h.2 k.2 hua.symm hvb (fun t => hne (.inr t.symm))).left
  exact (R.route h.1 k.1 h.2 k.2 hua.symm hvb.symm (fun t => hne (.inl t.symm))).left.right

theorem incident : Incident G := by
  intro a u v h₁ h₂ hne
  rcases R.span h₁ with h|h
  · exact R.common_left h.1 h.2 (R.to_right h.1 h₂) h₁ h₂ hne
  exact (R.common_right h.1 (R.to_left h.2 h₂.symm) h.2 h₁.symm h₂.symm hne).left.right

end
end EightCycle.Router
