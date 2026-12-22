import Conjectures.EightCycleVote

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

def nbr (G : SimpleGraph α) (B : Finset α) (x : α) := B.filter (G.Adj x)

def deg (G : SimpleGraph α) (B : Finset α) (x : α) : ℝ := (nbr G B x).card

def vol (G : SimpleGraph α) (A B : Finset α) : ℝ := ∑ x ∈ A, deg G B x

/-- Each undirected edge contributes once from each end. -/
def edges [Fintype α] (G : SimpleGraph α) := vol G univ univ / 2

theorem mem_nbr : y ∈ nbr G B x ↔ y ∈ B ∧ G.Adj x y := mem_filter

theorem deg_nonneg (G : SimpleGraph α) (B : Finset α) (x : α) : 0 ≤ deg G B x := by
  unfold deg
  positivity

theorem vol_mono (G : SimpleGraph α) (h : A ⊆ B) (C : Finset α) :
    vol G A C ≤ vol G B C := by
  unfold vol
  apply sum_le_sum_of_subset_of_nonneg h
  exact fun x _ _ => deg_nonneg G C x

theorem deg_sum (G : SimpleGraph α) (B : Finset α) (x : α) :
    deg G B x = ∑ y ∈ B, if G.Adj x y then (1 : ℝ) else 0 := by
  simp [deg,nbr]

theorem vol_swap (G : SimpleGraph α) (A B : Finset α) : vol G A B = vol G B A := by
  simp only [vol,deg_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [show G.Adj x y ↔ G.Adj y x from ⟨.symm,.symm⟩]

theorem vol_erase (G : SimpleGraph α) (hx : x ∈ A) (B : Finset α) :
    vol G (A.erase x) B + deg G B x = vol G A B :=
  sum_erase_add _ _ hx

theorem vol_insert (G : SimpleGraph α) (hx : x ∉ A) (B : Finset α) :
    vol G (insert x A) B = deg G B x + vol G A B := sum_insert hx

theorem deg_union (G : SimpleGraph α) (h : Disjoint A B) (x : α) :
    deg G (A ∪ B) x = deg G A x + deg G B x := by
  simp only [deg_sum,sum_union h]

theorem deg_self (G : SimpleGraph α) (A : Finset α) (x : α) :
    deg G (A.erase x) x = deg G A x := by
  unfold deg
  congr 2
  ext y
  simp only [mem_nbr,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩

theorem vol_delete (G : SimpleGraph α) (hx : x ∈ A) :
    vol G (A.erase x) (A.erase x) + 2 * deg G A x = vol G A A := by
  have h1 := vol_erase G hx (A.erase x)
  rw [deg_self,vol_swap G A] at h1
  linarith only [h1,vol_erase G hx A]

theorem size_sum (h : Disjoint A B) :
    ((A ∪ B).card : ℝ) = A.card + (B.card : ℝ) := by rw [card_union_of_disjoint h,Nat.cast_add]

theorem size_erase (hx : x ∈ A) :
    ((A.erase x).card : ℝ) + 1 = A.card := by exact_mod_cast card_erase_add_one hx

theorem size_mono (h : A ⊆ B) : (A.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card h

theorem size_bound [Fintype α] (A : Finset α) :
    (A.card : ℝ) ≤ Fintype.card α := by exact_mod_cast card_le_univ A

end
end EightCycle
