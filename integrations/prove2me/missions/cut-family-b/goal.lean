import Definitions.Def_Prove2MeCutFamilyBSharpThreshold

open Prove2MeCutFamilyBSharpThreshold

open scoped BigOperators

theorem Prove2MeCutFamilyBSharpThreshold.sharp_threshold (X Y : Set ℕ) (x y : ℕ) (hx : IsLeast X x) (hy : IsLeast Y y)
    (hX : ∀ z ∈ X, 4 ≤ z ∧ Even z) (hY : ∀ z ∈ Y, 5 ≤ z ∧ Odd z)
    (f g : ℕ → ℕ) (hf : SpragueGrundy ({1} ∪ X ∪ Y) f)
    (hg : SpragueGrundy {1,x} g) :
    ((∀ n : ℕ, 1 ≤ n → f n=g n) ↔ 3*x < y) ∧
    (y < 3*x → ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4*x ∧ f n≠g n) := by sorry
