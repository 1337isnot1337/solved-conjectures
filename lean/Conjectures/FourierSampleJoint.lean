import Conjectures.FourierSampleBasic

namespace FourierDim.Sample
open Finset ABSS Circuits
open scoped Classical

variable {V : Type} [DecidableEq V] {e f : V × V} {p : ℝ}

def same (e f : V × V) := f = e ∨ f = e.swap

def incident (e f : V × V) := f.1 ∈ ends e ∨ f.2 ∈ ends e

theorem three (h : e.1 ≠ e.2) (k : f.1 ≠ f.2) (diff : ¬same e f) :
    3 ≤ (ends e ∪ ends f).card := by
  have lt : ends e ⊂ ends e ∪ ends f := by
    refine ⟨subset_union_left,?_⟩
    intro sub
    have a : f.1 ∈ ends e := sub (mem_union_right _ (by simp [ends]))
    have b : f.2 ∈ ends e := sub (mem_union_right _ (by simp [ends]))
    simp only [ends,mem_insert,mem_singleton] at a b
    apply diff
    rcases a with a|a <;> rcases b with b|b
    · exact (k (a.trans b.symm)).elim
    · exact Or.inl (Prod.ext a b)
    · exact Or.inr (Prod.ext a b)
    · exact (k (a.trans b.symm)).elim
  have size := card_lt_card lt
  rw [two h] at size
  exact size

theorem four (h : e.1 ≠ e.2) (k : f.1 ≠ f.2) (away : ¬incident e f) :
    (ends e ∪ ends f).card = 4 := by
  have d : Disjoint (ends e) (ends f) := by
    refine disjoint_left.mpr ?_
    intro x a b
    apply away
    rcases mem_insert.mp b with rfl|b
    · exact Or.inl a
    obtain rfl := mem_singleton.mp b
    exact Or.inr a
  rw [card_union_of_disjoint d,two h,two k]

theorem joint_bound [Fintype V] (lp : 0 ≤ p) (up : p ≤ 1)
    (h : e.1 ≠ e.2) (k : f.1 ≠ f.2) :
    avg (draw p) (fun ω => seen e ω * seen f ω) ≤
      p^4 + (if same e f then p^2 else 0) + (if incident e f then p^3 else 0) := by
  rw [joint]
  by_cases eq : same e f
  · have len : 2 ≤ (ends e ∪ ends f).card :=
      (two h).symm.le.trans (card_le_card subset_union_left)
    rw [ite_eq_left eq]
    refine (pow_le_pow_of_le_one lp up len).trans ?_
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by split <;> positivity))
  rw [ite_eq_right eq,add_zero]
  by_cases meet : incident e f
  · rw [ite_eq_left meet]
    exact (pow_le_pow_of_le_one lp up (three h k eq)).trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right meet,add_zero,four h k meet]

end FourierDim.Sample
