import Conjectures.MooreGapBasic

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]

def row (m : ℕ) (u v : V) :=
  (ball G m u v).filter fun p => Even p.length ↔ Even m

def volume (m : ℕ) (u : V) := ∑ v, (row G m u v).card

def reach (m : ℕ) (u : V) := univ.filter fun v => (row G m u v).Nonempty

variable {G} {m : ℕ} {u v : V} {p : G.Walk u v}

theorem mem_row : p ∈ row G m u v ↔ p.length ≤ m ∧ Reduced p ∧ (Even p.length ↔ Even m) := by
  simp only [row,mem_filter,MooreGap.Walk.mem_ball,and_assoc]

theorem row_sub (m : ℕ) (u v : V) : row G m u v ⊆ ball G m u v :=
  filter_subset _ _

theorem mem_reach : v ∈ reach G m u ↔ (row G m u v).Nonempty := by
  simp [reach]

theorem row_zero (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (row G 0 u v).card = if u = v then 1 else 0 := by
  have eq : row G 0 u v = paths G 0 u v := by
    ext p
    simp only [mem_row,mem_paths,Nat.le_zero]
    grind
  rw [eq]
  exact count_zero u v

theorem row_one (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (row G 1 u v).card = count G 1 u v := by
  have eq : row G 1 u v = paths G 1 u v := by
    ext p
    simp only [mem_row,mem_paths,Nat.even_iff]
    grind
  rw [eq]
  rfl

theorem row_steps (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (u v : V) :
    (row G (m+2) u v).card = (row G m u v).card + count G (m+2) u v := by
  have eq : row G (m+2) u v = row G m u v ∪ paths G (m+2) u v := by
    ext p
    simp only [mem_row,mem_union,mem_paths,Nat.even_iff]
    grind
  rw [eq,card_union_of_disjoint]
  · rfl
  rw [Finset.disjoint_left]
  intro p hp h
  have le := (mem_row.mp hp).1
  have e := (mem_paths.mp h).1
  omega

theorem row_pair (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (u v : V) :
    (ball G (m+1) u v).card = (row G (m+1) u v).card + (row G m u v).card := by
  have eq : ball G (m+1) u v = row G (m+1) u v ∪ row G m u v := by
    ext p
    simp only [mem_row,mem_union,MooreGap.Walk.mem_ball,Nat.even_iff]
    grind
  rw [eq,card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp h
  have s := (mem_row.mp hp).2.2
  have t := (mem_row.mp h).2.2
  simp only [Nat.even_add_one] at s
  tauto

end
end MooreGap.EvenWalk
