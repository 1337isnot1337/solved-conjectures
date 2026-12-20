import Conjectures.UlamManyRoot

/-! The scales for a family of k triple systems. The auxiliary threshold uses k−1 independent host permutations. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


def a (k : ℕ) : ℝ := 1/(1000*(k:ℝ)^2)

def b (k : ℕ) : ℝ := a k/(100*k)

def lam (k : ℕ) : ℝ := 6/(3*(k:ℝ)-1)

def p (n m : ℕ) : ℝ := (m:ℝ)/(n:ℝ)^3

def s (m : ℕ) : ℝ := (m:ℝ)^(1/3:ℝ)

def B (n m : ℕ) : ℝ := n*sqrt (p n m)

def μ (k n m : ℕ) : ℝ := s m ^ 2 * p n m ^ (k-1)

def W (k n m : ℕ) : ℝ := 1 + log (log n / μ k n m)

def pivot (k n : ℕ) : ℝ := threshold (k-1) n ^ 3

def Window (k n m : ℕ) : Prop :=
  pivot k n / (log n)^2 ≤ (m:ℝ) ∧ (m:ℝ) ≤ pivot k n

def Simultaneous (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin k → System (Fin n)},
    Inputs H m → 0 < m → Window k n m →
    ∃ F, Piece H F ∧ c*s m*log n/W k n m ≤ F.card

def Concentrated (k n m : ℕ) (A : System (Fin n)) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ ⌈(n:ℝ)^(1-b k)⌉₊ ∧
    m ≤ 4*(A.filter (fun e => ∃ v ∈ e, v ∈ T)).card

end
end Ulam.Many
