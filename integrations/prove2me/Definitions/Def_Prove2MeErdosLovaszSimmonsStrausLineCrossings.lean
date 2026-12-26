import Mathlib

namespace Prove2MeErdosLovaszSimmonsStrausLineCrossings

def InGeneralPosition {n : ℕ} (v : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective v ∧
  ∀ i j k : Fin n, i < j → j < k →
    ((v j).1 - (v i).1) * ((v k).2 - (v i).2) ≠
      ((v j).2 - (v i).2) * ((v k).1 - (v i).1)

noncomputable def lineValue (a b c : ℝ) (x : ℝ × ℝ) : ℝ :=
  a * x.1 + b * x.2 + c

noncomputable def crossingCount {n : ℕ} (v : Fin n → ℝ × ℝ)
    (E : Finset (Fin n × Fin n)) (a b c : ℝ) : ℕ :=
  (E.filter fun e => lineValue a b c (v e.1) * lineValue a b c (v e.2) < 0).card

def equitablePairCost (N m : ℕ) : ℕ :=
  let q := N / m
  let r := N % m
  (m - r) * Nat.choose q 2 + r * Nat.choose (q + 1) 2

end Prove2MeErdosLovaszSimmonsStrausLineCrossings
