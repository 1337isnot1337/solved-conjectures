import Definitions.Def_Prove2MePlaneDiscriminant

open Prove2MePlaneDiscriminant

theorem Prove2MePlaneDiscriminant.compact_lower (E : Set ℂ) (hE : IsCompact E) (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ)^n * capacity E ^ (n*(n-1)) ≤ discriminant E n := by sorry
