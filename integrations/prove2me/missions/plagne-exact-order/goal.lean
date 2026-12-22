import Definitions.Def_Prove2MePlagneDeletion

open Filter

open Prove2MePlagneDeletion

theorem Prove2MePlagneDeletion.exact_order (h : ℕ) (hh : 2 ≤ h) (A : Set ℤ) (hb : BddBelow A)
    (ha : sufficient A h) (x : ℤ) (hx : x ∈ A)
    (hr : ∃ k : ℕ, 0 < k ∧ sufficient (A \ {x}) k) :
    sufficient (A \ {x}) (h * (h + 1) / 2 + 1) := by sorry
