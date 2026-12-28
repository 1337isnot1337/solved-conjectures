import Mathlib

namespace Prove2MeCantorExponents

open Filter
open scoped Classical

noncomputable section

open Polynomial

def CantorPoint (x : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ i, a i = 0 ∨ a i = 2) ∧
    x = ∑' i : ℕ, a i / (3 : ℝ)^(i+1)

def height (p : Polynomial ℤ) : ℕ :=
  p.support.sup fun i => (p.coeff i).natAbs

def SmallValues (x : ℝ) (n : ℕ) : Set ℝ :=
  {w | {p : Polynomial ℤ | p.natDegree ≤ n ∧ 0 < |p.eval₂ (Int.castRingHom ℝ) x| ∧
    |p.eval₂ (Int.castRingHom ℝ) x| ≤ (height p : ℝ) ^ (-w)}.Infinite}

def CloseRoots (x : ℝ) (n : ℕ) : Set ℝ :=
  {v | {a : ℝ | ∃ p : Polynomial ℤ, p.natDegree ≤ n ∧ Irreducible p ∧
    p.eval₂ (Int.castRingHom ℝ) a = 0 ∧ 0 < |x - a| ∧
    |x - a| ≤ (height p : ℝ) ^ (-v-1)}.Infinite}

end

end Prove2MeCantorExponents
