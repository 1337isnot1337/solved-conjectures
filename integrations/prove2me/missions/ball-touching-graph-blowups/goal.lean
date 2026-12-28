import Definitions.Def_Prove2MeFatBodyIntersections

open Prove2MeFatBodyIntersections

open scoped Classical

theorem Prove2MeFatBodyIntersections.fat_body_blowup (d k : ℕ) (α : ℝ) (hd : 2 ≤ d) (hk : 1 ≤ k) (ha : 2 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : Fin n → Set (Space d)),
      (∀ i, Fat α (A i)) →
      (∀ x : Space d, (Finset.univ.filter fun i => x ∈ interior (A i)).card ≤ k) →
      ∃ (q b : ℕ) (H : SimpleGraph (Fin q)) (f : Fin n → Fin q),
        ApexForest H ∧ (∀ j, (Finset.univ.filter fun i => f i = j).card ≤ b) ∧
        (∀ i j, (A i ∩ A j).Nonempty → f i = f j ∨ H.Adj (f i) (f j)) ∧
        (b : ℝ) ≤ C * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by sorry
