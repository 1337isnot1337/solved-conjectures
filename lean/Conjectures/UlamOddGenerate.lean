import Conjectures.UlamOddSeed

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

namespace Rule

/-- The balanced generating-set argument of Bradač, Bucić and Sudakov,
Lemma 7 (https://arxiv.org/pdf/2110.11319v2#page=4), with the initial
intersection restricted to the closure of the chosen q+1 positions. -/
theorem generate (f : Rule r) (eq : r = d+q+1) (le : q ≤ d)
    (gap : ∀ W, Closed f W → W.card ≠ q) :
    ∃ S, S.card ≤ d ∧ cl f S = univ := by
  obtain ⟨M,gen,free⟩ := irred f
  by_cases ok : M.card ≤ d
  · exact ⟨M,ok,gen⟩
  obtain ⟨I,sub,len⟩ := exists_subset_card_eq (show q+1 ≤ M.card by omega)
  let P := cl f I \ M
  have cap : P.card < I.card := by
    have b := card_le_card (show P ⊆ univ \ M from sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at b
    omega
  obtain ⟨J,j,cnt⟩ := Incidence.frankl_katona (fun x y => y ∈ cl f (M.erase x)) cap
  have e : Incidence.common P (fun x y => y ∈ cl f (M.erase x)) J = meet f M I J \ M := by
    ext x
    simp only [Incidence.common,P,mem_filter,Finset.mem_sdiff,meet_mem]
    tauto
  rw [e] at cnt
  have bound := card_le_card j
  have total := card_inter_add_card_sdiff (meet f M I J) M
  rw [inside free sub,card_sdiff_of_subset j] at total
  exact False.elim (gap _ (meet_closed f M I J) (by omega))

end Rule

end
end Ulam.Odd
