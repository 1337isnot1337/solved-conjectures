import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Zip
import Mathlib.Tactic.Push

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
/-- The last directed edge returns to the first vertex. -/
def steps (a : α) (l : List α) := (a::l).zip (l ++ [a])

def Uses (a : α) (l : List α) (x y : α) : Prop :=
  (x,y) ∈ steps a l ∨ (y,x) ∈ steps a l

structure Circuit (G : SimpleGraph α) (a : α) (l : List α) : Prop where
  simple : (a::l).Nodup
  long : 3 ≤ (a::l).length
  edges : ∀ e ∈ steps a l, G.Adj e.1 e.2

def Joins (G : SimpleGraph α) (k : ℕ) (x u y v : α) : Prop :=
  ∃ a l, Circuit G a l ∧ (a::l).length ≤ k ∧ Uses a l x u ∧ Uses a l y v

/-- Any two distinct edges occur together in a simple cycle of length
at most eight in the graph itself, including pairs meeting at a vertex. -/
def Ordinary (G : SimpleGraph α) : Prop :=
  ∀ ⦃x u y v⦄, G.Adj x u → G.Adj y v → ¬ ((x=y ∧ u=v) ∨ (x=v ∧ u=y)) →
    Joins G 8 x u y v

def Incident (G : SimpleGraph α) : Prop :=
  ∀ ⦃x u v⦄, G.Adj x u → G.Adj x v → u ≠ v → Joins G 6 x u x v

theorem Joins.swap (h : Joins G k x u y v) : Joins G k y v x u := by
  obtain ⟨a,l,hc,hk,h₁,h₂⟩ := h
  exact ⟨a,l,hc,hk,h₂,h₁⟩

theorem Joins.left (h : Joins G k x u y v) : Joins G k u x y v := by
  obtain ⟨a,l,hc,hk,h₁,h₂⟩ := h
  exact ⟨a,l,hc,hk,Or.symm h₁,h₂⟩

theorem Joins.right (h : Joins G k x u y v) : Joins G k x u v y :=
  h.swap.left.swap

theorem Joins.eight (h : Joins G 6 x u y v) : Joins G 8 x u y v := by
  obtain ⟨a,l,hc,hk,h₁,h₂⟩ := h
  exact ⟨a,l,hc,hk.trans (by decide),h₁,h₂⟩

end
end EightCycle
