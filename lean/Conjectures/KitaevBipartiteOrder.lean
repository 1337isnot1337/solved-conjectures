import Conjectures.KitaevNormalize

/-!
# Ordering independent letters within bipartite rounds

Nonneighbors advance before the distinguished vertex and neighbors
afterwards. Within each block, larger neighborhoods advance first.
Reverse ties in one designated round.
-/

namespace KitaevTours.Bipartite
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V}
    {a b i j : V}

private def nbr (G : SimpleGraph V) (x : V) : Finset V := univ.filter (G.Adj x)
private def gap (G : SimpleGraph V) (x : V) := Fintype.card V - (nbr G x).card
private def tie (j i x : V) :=
  let u := (Fintype.equivFin V x).val
  if i = j then Fintype.card V - u else u
private def rank (G : SimpleGraph V) (j i x : V) :=
  gap G x * (Fintype.card V + 1) + tie j i x

def width (V : Type*) [Fintype V] := (Fintype.card V + 1) * (Fintype.card V + 1)

def turn (G : SimpleGraph V) (j i x : V) : ℕ :=
  rank G j i x + if G.Adj x i then width V + 1 else 0

private theorem tie_le (j i x : V) : tie j i x ≤ Fintype.card V := by
  have := (Fintype.equivFin V x).isLt
  simp only [tie]
  split <;> omega

private theorem rank_lt (G : SimpleGraph V) (j i x : V) : rank G j i x < width V := by
  have h := Nat.mul_le_mul_right (Fintype.card V + 1)
    (show gap G x + 1 ≤ Fintype.card V + 1 by unfold gap; omega)
  rw [Nat.add_mul,one_mul] at h
  have := tie_le j i x
  unfold rank width
  omega

theorem nonadjacent (j : V) (h : ¬G.Adj a i) : turn G j i a < width V := by
  simpa [turn,h] using rank_lt G j i a

theorem adjacent (j : V) (h : G.Adj a i) : width V < turn G j i a := by
  rw [turn,ite_eq_left h]
  omega

theorem bound (G : SimpleGraph V) (j i a : V) : turn G j i a < 2*width V + 1 := by
  have := rank_lt G j i a
  unfold turn
  split <;> omega

private theorem larger (sub : nbr G b ⊂ nbr G a) (j i : V) :
    rank G j i a < rank G j i b := by
  have bound := card_le_univ (nbr G a)
  have lt := card_lt_card sub
  have diff : gap G a + 1 ≤ gap G b := by unfold gap; omega
  have h := Nat.mul_le_mul_right (Fintype.card V + 1) diff
  rw [Nat.add_mul,one_mul] at h
  have := tie_le j i a
  unfold rank
  omega

theorem earlier (ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y)
    (has : ∀ x ∈ A, ∃ y ∉ A, G.Adj x y)
    (hj : j ∉ A) (hi : i ∉ A) (ne : i ≠ j) (hb : b ∈ A) (ab : a ≠ b) :
    ∃ z ∉ A, turn G j z a < turn G j z b := by
  by_cases sub : nbr G b ⊆ nbr G a
  · by_cases eq : nbr G b = nbr G a
    · have same (z : V) : G.Adj b z ↔ G.Adj a z := by
        simpa [nbr] using (show z ∈ nbr G b ↔ z ∈ nbr G a by rw [eq])
      have diff : (Fintype.equivFin V a).val ≠ (Fintype.equivFin V b).val :=
        fun e => ab ((Fintype.equivFin V).injective (Fin.ext e))
      have ax := (Fintype.equivFin V a).isLt
      have bx := (Fintype.equivFin V b).isLt
      rcases lt_or_gt_of_ne diff with h|h
      · refine ⟨i,hi,?_⟩
        simp only [turn,rank,gap,eq,same,tie,ite_eq_right ne]
        omega
      refine ⟨j,hj,?_⟩
      simp only [turn,rank,gap,eq,same,tie,ite_true]
      omega
    obtain ⟨z,hz,e⟩ := has b hb
    have ea : G.Adj a z := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,e⟩))).2
    exact ⟨z,hz,by simp only [turn,ite_eq_left e,ite_eq_left ea]
                   exact Nat.add_lt_add_right (larger (ssubset_of_subset_of_ne sub eq) j z) _⟩
  obtain ⟨z,hz,no⟩ := not_subset.mp sub
  have eb := (mem_filter.mp hz).2
  have ea : ¬G.Adj a z := fun e => no (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact ⟨z,fun h => ind b hb z h eb,(nonadjacent j ea).trans (adjacent j eb)⟩

end
end KitaevTours.Bipartite
