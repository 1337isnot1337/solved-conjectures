import Mathlib

namespace Prove2MeCutFamilyBSharpThreshold

def Split (C : Set ℕ) (n : ℕ) (parts : List ℕ) : Prop :=
  ∃ d ∈ C, 0 < d ∧ parts.length=d+1 ∧ (∀ p ∈ parts, 0 < p) ∧ parts.sum=n

def Option (C : Set ℕ) (f : ℕ → ℕ) (n g : ℕ) : Prop :=
  ∃ parts, Split C n parts ∧ (parts.map f).foldr Nat.xor 0=g

def SpragueGrundy (C : Set ℕ) (f : ℕ → ℕ) : Prop :=
  f 0=0 ∧ ∀ n : ℕ, 0 < n → ¬ Option C f n (f n) ∧ ∀ g < f n, Option C f n g

end Prove2MeCutFamilyBSharpThreshold
