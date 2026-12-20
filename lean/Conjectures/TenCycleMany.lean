import Conjectures.TenCycleBase
import Mathlib.Data.Nat.Choose.Bounds

/-! Count all choices of a specified number of surviving lines.
This estimate works even at the boundary probabilities zero and one. -/

namespace DukeErdosRodlTenCycles.Sample

open Finset
open scoped Classical
noncomputable section

variable {Λ : Type} [Fintype Λ]

variable [DecidableEq Λ] {p : ℝ}

theorem Pr_many (hp : 0 ≤ p) (hp' : p ≤ 1) (T : Finset Λ) (c : ℕ) :
    Pr p (fun ω => c ≤ (T ∩ selected ω).card) ≤ ((T.card:ℝ)*p)^c := by
  have cover : ∀ ω, c ≤ (T ∩ selected ω).card →
      ∃ s ∈ T.powersetCard c, s ⊆ selected ω := by
    intro ω hw
    obtain ⟨s,hs,sz⟩ := exists_subset_card_eq hw
    exact ⟨s,mem_powersetCard.mpr ⟨hs.trans inter_subset_left,sz⟩,hs.trans inter_subset_right⟩
  have prob : ∀ s ∈ T.powersetCard c, Pr p (fun ω => s ⊆ selected ω) ≤ p^c := by
    intro s hs
    rw [Pr_all,(mem_powersetCard.mp hs).2]
  refine (Pr_cover hp hp' (T.powersetCard c) (fun s ω => s ⊆ selected ω) cover prob).trans ?_
  rw [mul_pow, card_powersetCard]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow T.card c)
    (pow_nonneg hp _)

end
end DukeErdosRodlTenCycles.Sample
