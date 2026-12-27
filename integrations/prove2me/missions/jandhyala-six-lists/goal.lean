import Definitions.Def_Prove2MeJandhyalaFanGain

open scoped Classical
open Prove2MeJandhyalaFanGain

theorem Prove2MeJandhyalaFanGain.six_lists_or_five_shared_edges
    (n k : ℕ) (H : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin k))
    (hH : ∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj z x)
    (j : Coloring n k) (hj : IsMaximumPacking H L j)
    (hL : ∀ x, (L x).card ≤ 6 ∨
      (Finset.univ.filter fun y => j x y ≠ none ∧ 2 ≤ (L x ∩ L y).card).card ≤ 5) :
    ∃ j' : Coloring n k, IsMaximumPacking H L j' ∧
      (∀ x y, j x y = none ↔ j' x y = none) ∧
      ∃ T : Finset (Fin n), (∀ x ∈ T, 0 < d H L j' x) ∧
        edgeCount (sharedMissing H L j') +
          edgeCount (fun x y => x ∈ T ∧ y ∈ T ∧ conflict H L j' x y) ≤
            ∑ x ∈ T, d H L j' x := by sorry
