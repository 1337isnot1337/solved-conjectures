import Conjectures.TenCycleDisjoint

/-! Double count the ordered, distinct pairs that require a connector.
There are at most r(r−1) pairs witnessed by each surviving line. -/

namespace DukeErdosRodlTenCycles.Sample

open Finset
open scoped Classical
noncomputable section

variable {Λ P : Type} [Fintype Λ]

variable [DecidableEq Λ] {pts : Λ → Finset P} {r : ℕ} {Fam : Finset Λ}

theorem connectors_needed (LH : LineHyp pts r) (hr : 2 ≤ r) (sz : Fam.card = r^3)
    (hd : ∀ L ∈ Fam, ∀ L' ∈ Fam, L ≠ L' → ¬ Meets pts L L')
    {ω : Λ → Bool}
    (hw : ∀ L ∈ Fam, ∀ L' ∈ Fam, L ≠ L' → ∃ R ∈ selected ω, Meets pts R L ∧ Meets pts R L') :
    r^4 ≤ (candidates pts Fam ∩ selected ω).card := by
  let S := candidates pts Fam ∩ selected ω
  let pairs (R : Λ) := (Fam.filter (Meets pts R)).offDiag
  have all : Fam.offDiag ⊆ S.biUnion pairs := by
    rintro ⟨L,Q⟩ h
    obtain ⟨hl,hq,hne⟩ := mem_offDiag.mp h
    obtain ⟨R,hs,hm,hn⟩ := hw L hl Q hq hne
    have hr' := mem_candidates hl hq hne hm hn
    exact mem_biUnion.mpr ⟨R, mem_inter.mpr ⟨hr',hs⟩,
      mem_offDiag.mpr ⟨mem_filter.mpr ⟨hl,hm⟩,mem_filter.mpr ⟨hq,hn⟩,hne⟩⟩
  have total : Fam.offDiag.card ≤ S.card * (r*(r-1)) :=
    (card_le_card all).trans (card_biUnion_le_card_mul _ _ _ fun R _ =>
      pairs_card (meets_card LH hd R))
  have pos : 0 < r*(r-1) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  refine le_trans ?_ total
  rw [offDiag_card,sz,Nat.mul_sub_one,Nat.mul_sub_left_distrib]
  have h35 : r^3 ≤ r^4*r := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [show r^4*(r*r) = r^3*r^3 by ring]
  exact Nat.sub_le_sub_left h35 _

end
end DukeErdosRodlTenCycles.Sample
