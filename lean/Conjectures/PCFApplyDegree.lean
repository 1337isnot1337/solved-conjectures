import Conjectures.PCFCompleteTests

/-! The first list application, with one coloring for all large neighborhoods. -/

namespace PCF

open Finset

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {γ ξ K : ℝ} {Q₀ Δ : ℕ}

theorem Partial.large (p : Partial γ ξ K Q₀) (hξ : 0 < ξ) (hn : Simple N)
    (deg : ∀ x, (N x).card ≤ Δ) (high : Q₀ ≤ Δ) (lists : ∀ x, Δ < (A x).card) :
    ∃ c : V → C, Coloring N A c ∧ ∀ v, K * Real.log Δ ≤ ((N v).card:ℝ) →
      γ*(N v).card ≤ ((witnesses c (N v)).card:ℝ) := by
  classical
  let U := univ.filter fun v => K*Real.log Δ ≤ ((N v).card:ℝ)
  have tests : ∀ S ∈ U.image N, K * Real.log Δ ≤ (S.card:ℝ) ∧ S.card ≤ Δ := by
    intro S hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    exact ⟨(mem_filter.mp hv).2,deg v⟩
  obtain ⟨c,hc,h⟩ := tests_only p hξ hn deg high lists _ tests
    (fun x => (local_count hn (fun _ => Subset.rfl) U x).trans (deg x))
  exact ⟨c,hc,fun v hv => h _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hv⟩))⟩

end PCF
