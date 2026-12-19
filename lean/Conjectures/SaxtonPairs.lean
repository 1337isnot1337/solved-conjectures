import Conjectures.SaxtonCover
import Mathlib.Data.Fintype.Sum

namespace Saxton.Sharp
open Finset
noncomputable section

variable {K : Type} [Field K] {k r : ℕ}

abbrev Rows (k r : ℕ) := Fin k ⊕ Fin (r+1)
abbrev Cols (k r : ℕ) := Fin k ⊕ Fin k ⊕ Fin r

def normal (K : Type) [Field K] (k r : ℕ) : Rows k r → Cols k r → K
  | .inl i, .inl j => if j = i then 1 else 0
  | .inl i, .inr (.inl j) => if j = i then -1 else 0
  | .inl _, .inr (.inr _) => 0
  | .inr _, _ => 1

def offset (K : Type) [Field K] (k r : ℕ) : Rows k r → K
  | .inl _ => 0
  | .inr t => -((k : K) + (t.val : K))

def value (x : Cols k r → K) (i : Rows k r) :=
  point (normal K k r) (offset K k r) univ x i

theorem pair (x : Cols k r → K) (i : Fin k) :
    value x (.inl i) = x (.inl i) - x (.inr (.inl i)) := by
  simp [value,point,Fintype.sum_sum_type,normal,offset,ite_mul,sub_eq_add_neg]

theorem total (x : Cols k r → K) (t : Fin (r+1)) :
    value x (.inr t) = (∑ i : Fin k, (x (.inl i) + x (.inr (.inl i)))) +
      (∑ j : Fin r, x (.inr (.inr j))) - (k + (t.val : K)) := by
  simp [value,point,Fintype.sum_sum_type,sum_add_distrib,normal,offset,add_assoc,sub_eq_add_neg]

theorem last_bit (hr : r ≤ 1) (z : Fin r → K) (hz : Bit z) :
    ∃ t : Fin (r+1), (∑ j, z j) = (t.val:K) := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · exact ⟨0,by simp⟩
  · rcases hz 0 with h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩

theorem all_covered (K : Type) [Field K] (k : ℕ) (hr : r ≤ 1) :
    Covers (normal K k r) (offset K k r) univ univ := by
  intro x hx
  by_cases he : ∃ i : Fin k, x (.inl i) = x (.inr (.inl i))
  · obtain ⟨i,hi⟩ := he
    exact ⟨.inl i,mem_univ _,(pair x i).trans (sub_eq_zero.mpr hi)⟩
  push Not at he
  have hp (i : Fin k) : x (.inl i) + x (.inr (.inl i)) = 1 := by
    have hh := he i
    rcases hx (.inl i) with h|h <;> rcases hx (.inr (.inl i)) with h'|h' <;>
      simp [h,h'] at hh ⊢
  obtain ⟨t,ht⟩ := last_bit hr (fun j => x (.inr (.inr j))) (fun _ => hx _)
  refine ⟨.inr t,mem_univ _,?_⟩
  change value x _ = 0
  rw [total,ht]
  simp [hp]

end
end Saxton.Sharp
