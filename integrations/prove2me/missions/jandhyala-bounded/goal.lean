import Definitions.Def_Prove2MeJandhyalaFanGain

open Prove2MeJandhyalaFanGain

theorem Prove2MeJandhyalaFanGain.bounded_counterexample :
    ∃ (n k : ℕ) (H : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin k)),
      (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x) ∧
      (∀ x, (L x).card ≤ 46) ∧
      (∃ j : Coloring n k, IsMaximumPacking H L j) ∧
      ∀ j : Coloring n k, IsMaximumPacking H L j →
        ∀ T : Finset (Fin n), (∀ x ∈ T, 0 < d H L j x) →
          (∑ x ∈ T, d H L j x) <
            edgeCount (sharedMissing H L j) +
              edgeCount (fun x y => x ∈ T ∧ y ∈ T ∧ conflict H L j x y) := by sorry
