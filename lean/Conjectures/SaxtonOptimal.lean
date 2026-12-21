import Conjectures.SaxtonCancellation
import Conjectures.SaxtonRank

namespace Saxton.Sharp
open Finset
noncomputable section

open MvPolynomial
variable {K I : Type} [Field K] {k : ℕ}

theorem example_matching (K : Type) [Field K] (k : ℕ) :
    Matching (exampleMatrix K k) univ univ := by
  refine ⟨id,Function.injective_id,?_⟩
  rintro ⟨i|i,_⟩ <;> simp [exampleMatrix]

theorem example_limit {m : ℕ} (h : Minor (exampleMatrix K k) univ univ m) :
    m ≤ k := by
  obtain ⟨S,_,hs,B,_,e,hp⟩ := h
  have hd : Disjoint S.toLeft S.toRight := by
    refine disjoint_left.mpr fun i hl hr => hp ?_
    rw [permanent_eq,← swap_weight _ e]
    exact cancel_pair K (mem_toLeft.mp hl) (mem_toRight.mp hr)
  have hc := card_le_univ (S.toLeft ∪ S.toRight)
  rwa [card_union_of_disjoint hd,card_toLeft_add_card_toRight,hs,Fintype.card_fin] at hc

/-- Any number of diagonal two-by-two sign blocks attains equality. -/
theorem optimal (K : Type) [Field K] [CharZero K] (k : ℕ) :
    Fintype.card (Twin k) = 2*k ∧ Matching (exampleMatrix K k) univ univ ∧
      Minor (exampleMatrix K k) univ univ k ∧
      (∀ m, Minor (exampleMatrix K k) univ univ m → m ≤ k) := by
  have hc : Fintype.card (Twin k) = 2*k := by simp [Twin,two_mul]
  have hm := example_matching K k
  refine ⟨hc,hm,?_,fun _ => example_limit⟩
  obtain ⟨t,ht,hn⟩ := half hm
  rw [card_univ,hc] at ht
  have := example_limit hn
  rwa [show t = k by omega] at hn

end
end Saxton.Sharp
