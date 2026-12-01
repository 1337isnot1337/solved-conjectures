import Mathlib

namespace Prove2MeLineSizeAsymptotic

abbrev Point := ℝ × ℝ

def Collinear (p q x : Point) : Prop :=
  (q.1 - p.1) * (x.2 - p.2) = (q.2 - p.2) * (x.1 - p.1)

def profile (V : Finset Point) : Set ℕ :=
  {k | ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧
    k = Nat.card {x : Point // x ∈ V ∧ Collinear p q x}}

noncomputable def profileCount (n : ℕ) : ℕ :=
  Nat.card {sizes : Set ℕ // ∃ V : Finset Point, V.card = n ∧ sizes = profile V}

noncomputable def asymptoticMain (n : ℕ) : ℝ :=
  let A := Real.pi^2 / 12 + (Real.log 2)^2 / 2
  3 / (16 * Real.sqrt (6 * Real.pi) * A^((1 : ℝ) / 4)) *
    (n : ℝ)^(-(1 : ℝ) / 4) * Real.exp (2 * Real.sqrt (A * n))

end Prove2MeLineSizeAsymptotic
