import Conjectures.GrekosGrowthRep

/-! The order assigned to a set of deleted marks is the largest
prescription among them, with h always an option. -/

namespace GrekosOrderGrowth

def without (A : Set ℕ) (b : ℕ → ℕ) (J : Set ℕ) : Set ℕ :=
  {x | x ∈ A ∧ ∀ i ∈ J, b i ≠ x}

def Maximum (h : ℕ) (k : ℕ → ℕ) (J : Set ℕ) (l : ℕ) : Prop :=
  h ≤ l ∧ (∀ i ∈ J, k i ≤ l) ∧ (l = h ∨ ∃ i ∈ J, k i = l)

structure Prescribed (A : Set ℕ) (b : ℕ → ℕ) (h : ℕ) (k : ℕ → ℕ) : Prop where
  zero : 0 ∈ A
  pos : ∀ i, 0 < b i
  strict : StrictMono b
  mem : ∀ i, b i ∈ A
  cover : ∀ J l, Maximum h k J l → ∀ n, Rep (without A b J) l n
  gaps : ∀ J l, Maximum h k J l → ∀ R, ∃ n > R, ¬ Rep (without A b J) (l-1) n

end GrekosOrderGrowth
