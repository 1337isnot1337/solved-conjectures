import Definitions.Def_Prove2MeMooreGaps

open scoped Classical

open Prove2MeMooreGaps

theorem Prove2MeMooreGaps.divergence (d : ℕ) (hd : 3 ≤ d) (B : ℕ) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h → ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n),
      let T := ∑ i ∈ Finset.range h, (d-1)^i
      let M := 1 + d*T
      ((∀ x, d ≤ G.degree x) →
        (girthAtLeast G (2*h+1) → M + B ≤ n) ∧
        (girthAtLeast G (2*h) → 2*T + B ≤ n)) ∧
      ((∀ x, G.degree x ≤ d) → diameterAtMost G h →
        n + B ≤ M ∧
        ((∃ f : Fin n → Bool, ∀ x y, G.Adj x y → f x ≠ f y) → n + B ≤ 2*T)) := by sorry
