import Conjectures.MooreRootsBasic

/-! A linear expression in the even path polynomials. -/
namespace MooreGap.Cage.Log
open Finset Roots
noncomputable section

def b : ℝ := 31/32

def factor (x : ℝ) := (1-b)^2 + b*(4-x^2)

def evenAt (x : ℝ) (j : ℕ) : ℝ := p (2*j) x

def mainTerm (f : ℕ → ℝ) :=
  (1-b)^2 * (∑ j ∈ range 257, f j) + b*(2*f 0 - (f 257 - f 256))

def series (f : ℕ → ℝ) :=
  ∑ j ∈ range 128, b^(j+1) / ((j:ℝ)+1) * (f (j+1) - f j)

def price (f : ℕ → ℝ) :=
  (mainTerm f / 2 - (28/100)*f 0 + series f) / 2

theorem factor_pos {x : ℝ} (hx : |x| ≤ 2) : 0 < factor x := by
  rcases abs_le.mp hx with ⟨h₀,h₁⟩
  unfold factor b
  nlinarith

end
end MooreGap.Cage.Log
