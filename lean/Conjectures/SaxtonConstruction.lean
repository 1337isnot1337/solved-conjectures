import Conjectures.SaxtonWitnesses

namespace Saxton.Sharp
open Finset
noncomputable section

variable {K : Type} [Field K] {k r : ℕ}

theorem essential (K : Type) [Field K] [CharZero K] (k : ℕ) (hr : r ≤ 1) :
    Essential (normal K k r) (offset K k r) univ univ := by
  refine ⟨all_covered _ _ hr,?_,?_⟩
  · intro S hs hc
    obtain ⟨i,_,hi⟩ := exists_of_ssubset hs
    rcases i with i|t
    · obtain ⟨s,hs',he⟩ := hc _ (pair_bit K i)
      exact hi (pair_unique i s he ▸ hs')
    · obtain ⟨s,hs',he⟩ := hc _ (total_bit K hr t)
      exact hi (total_unique hr t s he ▸ hs')
  · exact eq_univ_of_forall fun j => in_hits.mpr
      ⟨mem_univ _,.inr 0,mem_univ _,by simp [normal]⟩

theorem proper (K : Type) [Field K] (h : 1 ≤ k+k+r) (i : Rows k r) :
    ∃ j, normal K k r i j ≠ 0 := by
  rcases i with i|t
  · exact ⟨.inl i,by simp [normal]⟩
  by_cases hk : 0 < k
  · exact ⟨.inl ⟨0,hk⟩,one_ne_zero⟩
  · exact ⟨.inr (.inr ⟨0,by omega⟩),one_ne_zero⟩

/-- The Linial–Radhakrishnan construction attains the bound in every
positive dimension. The coordinate types display the pairs explicitly. -/
theorem upper (K : Type) [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    ∃ k r : ℕ, Fintype.card (Cols k r) = n ∧
      Fintype.card (Rows k r) = (n+1)/2+1 ∧
      (∀ i, ∃ j, normal K k r i j ≠ 0) ∧
      Essential (normal K k r) (offset K k r) univ univ := by
  refine ⟨n/2,n%2,?_,?_,proper K (by omega),essential K _ (by omega)⟩ <;>
    simp only [Cols,Rows,Fintype.card_sum,Fintype.card_fin] <;> omega

end
end Saxton.Sharp
