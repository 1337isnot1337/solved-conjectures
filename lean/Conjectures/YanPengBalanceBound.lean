import Conjectures.YanPengBalanceSame

namespace YanPengSparsePerfection.Turan
open Finset

variable {V : Type} {q r : ℕ} {c : V → Fin q} {U : Finset V} {G : Graph V}

/-- Exact extremal count, including uniqueness up to a choice of
balanced classes. -/
theorem partite_bound (hr : 3 ≤ r) (hq : r ≤ q) (hs : q ≤ U.card)
    (hc : Balanced c U) (hu : IsUniform r G) (hon : On G U) (hp : Partite q G) :
    G.card ≤ (completeParts r c U).card ∧
    (G.card = (completeParts r c U).card → ∃ d : V → Fin q, Balanced d U ∧
      G = completeParts r d U) := by
  obtain ⟨d,hd⟩ := hp
  have sub := sub_completeParts hu hon hd
  have h₁ := card_le_card sub
  have h₂ := hc.maximal d rfl r
  refine ⟨h₁.trans h₂,fun eq => ?_⟩
  have same : (completeParts r d U).card = (completeParts r c U).card := by omega
  exact ⟨d,hc.of_count_eq (by omega) hq hs rfl same,
    eq_of_subset_of_card_le sub (same.trans eq.symm).le⟩

end YanPengSparsePerfection.Turan
