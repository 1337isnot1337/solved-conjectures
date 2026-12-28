import Definitions.Def_Prove2MeSlidingRows

open Prove2MeSlidingRows

theorem Prove2MeSlidingRows.sliding_rows (R : Set (ℕ →₀ ℤ)) (he : ∀ a ∈ R, Endpoints a)
    (hf : ∀ i : ℕ, {a ∈ R | Starts a i}.Finite)
    (k : ℕ) (hk : 0 < k) (c : ℕ → Fin k) :
    ∃ (y : ℕ → ℕ) (d : Fin k), StrictMono y ∧ (∀ i, 0 < y i) ∧
      (∀ F : Finset ℕ, F.Nonempty → c (∑ i ∈ F, y i) = d) ∧
      ∀ a ∈ R, ∃ z : ℕ, 0 < z ∧ c z = d ∧
        (z : ℤ) = ∑ i ∈ a.support, a i * (y i : ℤ) := by sorry
