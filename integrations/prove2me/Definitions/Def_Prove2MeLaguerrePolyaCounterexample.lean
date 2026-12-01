import Mathlib

namespace Prove2MeLaguerrePolyaCounterexample

noncomputable def quartic : Polynomial ℂ := Polynomial.X^4 + Polynomial.X^2 + 1

noncomputable def phi (z : ℂ) : ℂ := Complex.exp (-(z^4))

noncomputable def generating (a : Fin 4 → ℂ) (x : ℝ) (t : ℂ) : ℂ :=
  ∏ i, phi ((x : ℂ) + a i*t)

noncomputable def coefficient (a : Fin 4 → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  iteratedDeriv k (generating a x) 0 / (k.factorial : ℂ)

def RealRooted (p : Polynomial ℝ) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, p.eval₂ Complex.ofRealHom z = 0 → z.im = 0

def LaguerrePolya (f : ℂ → ℂ) : Prop :=
  ∃ p : ℕ → Polynomial ℝ, (∀ m, RealRooted (p m)) ∧
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∀ z : ℂ, ‖z‖ ≤ R → ‖(p m).eval₂ Complex.ofRealHom z - f z‖ ≤ ε

end Prove2MeLaguerrePolyaCounterexample
