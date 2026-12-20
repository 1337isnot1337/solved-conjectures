import Conjectures.UlamLinkExample
import Conjectures.UlamLogTail

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem link_tail (v : Fin n) {s : ℕ} {d : ℝ} (hs : s ≤ n) (hu : 0 < u)
    (ht : 0 < (n-1).choose 2) (hm : 2*m ≤ (n-1).choose 2)
    (space : (n:ℝ)^s < exp (u*d)) (mean : 3*(s:ℝ)^2*(2*m/((n-1).choose 2:ℝ))*exp d ≤ u) :
    ∃ A : System (Fin n), Triple A ∧ A.card = m ∧ (∀ e ∈ A, v ∈ e) ∧
      ∀ U : Finset (Fin n), U.card ≤ s → ∀ B ⊆ A, (∀ e ∈ B, e ⊆ U) → B.card ≤ u := by
  let T := centered v univ
  let J := (univ : Finset (Fin n)).powersetCard s
  have size : T.card = (n-1).choose 2 := by
    unfold T
    rw [centered_count (mem_univ _),card_univ,Fintype.card_fin]
  have small (U) (hU : U ∈ J) : centered v U ⊆ T ∧ (centered v U).card ≤ s^2 := by
    refine ⟨?_,(centered_small (v := v)).trans_eq (congrArg (·^2) (mem_powersetCard.mp hU).2)⟩
    intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp a).2⟩,b⟩
  have sp : (J.card:ℝ) < exp (u*d) := by
    refine lt_of_le_of_lt ?_ space
    unfold J
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow n s
  obtain ⟨A,sub,c,b⟩ := sparse_sets T J (centered v) hu (by rwa [size]) (by rwa [size])
    small sp (by simpa only [size,Nat.cast_pow] using mean)
  have tr : Triple A := fun e he => (mem_powersetCard.mp (mem_filter.mp (sub he)).1).2
  refine ⟨A,tr,c,fun e he => singleton_subset_iff.mp (mem_filter.mp (sub he)).2,?_⟩
  intro U hU B hB h
  obtain ⟨W,w,g,q⟩ := exists_subsuperset_card_eq (subset_univ U) hU (by
    rw [card_univ,Fintype.card_fin]
    exact hs)
  refine b W (mem_powersetCard.mpr ⟨g,q⟩) B hB ?_
  intro e he
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(h e he).trans w,tr _ (hB he)⟩,
    (mem_filter.mp (sub (hB he))).2⟩

end Examples
end
end Ulam
