import Mathlib

namespace Prove2MeRuzsaExcess

def iterated (B : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | n+1 => (iterated B n).biUnion fun y => B.image fun b => y+b

def growth (A B : Finset ℤ) (n : ℕ) : ℕ :=
  (A.biUnion fun a => (iterated B n).image fun x => a+x).card

def Excess (r h m D : ℕ) : Set ℕ :=
  {e | ∃ A B : Finset ℤ, A.Nonempty ∧ B.Nonempty ∧ A.card = m ∧
    growth A B r = m+D ∧ growth A B h = m+D+e}

noncomputable def scale (r h m D : ℕ) : ℝ :=
  if D ≤ m then (D : ℝ) ^ (2 - (r : ℝ) / h)
  else (m : ℝ) ^ (2 - (r : ℝ) / h) * ((D : ℝ) / m) ^ ((h : ℝ) / r)

end Prove2MeRuzsaExcess
