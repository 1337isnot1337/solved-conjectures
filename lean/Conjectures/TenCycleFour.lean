import Conjectures.TenCycleFamily
import Conjectures.TenCycleMany

/-! Bound the probability of a disjoint family whose every pair
has a surviving connector. Count each possible original family
once, irrespective of its own sampling outcome. -/

namespace DukeErdosRodlTenCycles.Sample

open Finset
open scoped Classical
noncomputable section

variable {Λ P : Type} [Fintype Λ]

variable [DecidableEq Λ] {pts : Λ → Finset P} {r : ℕ} {p : ℝ}

theorem Pr_four (LH : LineHyp pts r) (hr : 2 ≤ r) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Pr p (fun ω => ¬ P4 pts (r^3) ω) ≤
      (Fintype.card Λ:ℝ)^(r^3) * ((r:ℝ)^8*p)^(r^4) := by
  let S := (univ.powersetCard (r^3)).filter (fun Fam : Finset Λ =>
    ∀ L ∈ Fam, ∀ Q ∈ Fam, L ≠ Q → ¬ Meets pts L Q)
  let E (Fam : Finset Λ) (ω : Λ → Bool) :=
    r^4 ≤ (candidates pts Fam ∩ selected ω).card
  have cover : ∀ ω, ¬ P4 pts (r^3) ω → ∃ Fam ∈ S, E Fam ω := by
    intro ω h
    unfold P4 at h
    push Not at h
    obtain ⟨Fam,sz,hd,hw⟩ := h
    exact ⟨Fam,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,hd⟩,
      connectors_needed LH hr sz hd hw⟩
  have prob : ∀ Fam ∈ S, Pr p (E Fam) ≤ ((r:ℝ)^8*p)^(r^4) := by
    intro Fam hf
    obtain ⟨hs,hd⟩ := mem_filter.mp hf
    have h := candidates_card LH (mem_powersetCard.mp hs).2 hd
    refine (Pr_many hp hp' _ (r^4)).trans ?_
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hp) _
  refine (Pr_cover hp hp' S E cover prob).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have sz : S.card ≤ (Fintype.card Λ)^(r^3) := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  exact_mod_cast sz

end
end DukeErdosRodlTenCycles.Sample
