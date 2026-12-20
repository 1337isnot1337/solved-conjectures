import Conjectures.UlamSubsetBound

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

variable [DecidableEq V]

def centered (v : V) (U : Finset V) : System V :=
  (U.powersetCard 3).filter fun e => {v} ⊆ e

theorem centered_count {v : V} {U : Finset V} (hv : v ∈ U) :
    (centered v U).card = (U.card-1).choose 2 := by
  rw [centered,card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hv) (by simp)]
  simp

theorem centered_small {v : V} {U : Finset V} : (centered v U).card ≤ U.card^2 := by
  by_cases hv : v ∈ U
  · rw [centered_count hv]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have e : centered v U = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro e he
    obtain ⟨h,b⟩ := mem_filter.mp he
    exact hv ((mem_powersetCard.mp h).1 (singleton_subset_iff.mp b))
  simp [e]

theorem random_link (v : Fin n) {s : ℕ} (hs : s ≤ n) (hu : 0 < u) (ht : 0 < (n-1).choose 2)
    (hm : 2*m ≤ (n-1).choose 2) (space : (n:ℝ)^s < exp u)
    (mean : 9*(s:ℝ)^2*(2*m/((n-1).choose 2:ℝ)) ≤ u) :
    ∃ A : System (Fin n), Triple A ∧ A.card = m ∧ (∀ e ∈ A, v ∈ e) ∧
      ∀ U : Finset (Fin n), U.card ≤ s → ∀ B ⊆ A, (∀ e ∈ B, e ⊆ U) → B.card ≤ u := by
  let T := centered v univ
  let J := (univ : Finset (Fin n)).powersetCard s
  have size : T.card = (n-1).choose 2 := by
    rw [show T = centered v univ from rfl,centered_count (mem_univ _),card_univ,Fintype.card_fin]
  have small (U) (hU : U ∈ J) : (centered v U).card ≤ s^2 := by
    simpa only [(mem_powersetCard.mp hU).2] using centered_small (v := v) (U := U)
  have maps (U) (_ : U ∈ J) (_ : Fin 1) :
      Set.MapsTo (id : Finset (Fin n) → _) ↑(centered v U) ↑T ∧
      Set.InjOn (id : Finset (Fin n) → _) ↑(centered v U) := by
    refine ⟨?_,injective_id.injOn⟩
    intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp a).2⟩,b⟩
  have sp : (J.card:ℝ) < exp u := by
    refine lt_of_le_of_lt ?_ space
    unfold J
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow n s
  obtain ⟨A,a,b⟩ := sparse_sample T J (centered v) (fun _ (_ : Fin 1) => id)
    (by omega) hu (by rwa [size]) (by rwa [size]) small maps sp
    (by simpa only [size,pow_one,Nat.cast_pow] using mean)
  have sub := (a 0).1
  have tr : Triple (A 0) := fun e he => (mem_powersetCard.mp (mem_filter.mp (sub he)).1).2
  refine ⟨A 0,tr,(a 0).2,fun e he => singleton_subset_iff.mp (mem_filter.mp (sub he)).2,?_⟩
  intro U hU B hB h
  obtain ⟨W,w,g,c⟩ := exists_subsuperset_card_eq (subset_univ U) hU (by
    rw [card_univ,Fintype.card_fin]
    exact hs)
  refine b W (mem_powersetCard.mpr ⟨g,c⟩) B ?_ ?_
  · intro e he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(h e he).trans w,tr _ (hB he)⟩,
      (mem_filter.mp (sub (hB he))).2⟩
  · intro i
    have e : i = 0 := Subsingleton.elim _ _
    rw [e,image_id]
    exact hB

end Examples
end
end Ulam
