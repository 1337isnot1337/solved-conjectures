import Conjectures.UlamLowDefs
import Conjectures.UlamManyHigh

namespace Ulam.Low
open Finset Function Real Filter Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k : ℕ} {i j : Fin k} {S : Fin k → Side n}

def yCap (n m : ℕ) (i j : Fin k) :=
  if j = i then (s m)^2/log n else 4*(n:ℝ)^2*p n m*(n:ℝ)^b k

def xCap (n m : ℕ) (i j : Fin k) :=
  if j = i then (n:ℝ)^2 else 4*(n:ℝ)^2*p n m*(n:ℝ)^b k

def pairCap (n : ℕ) (i j : Fin k) :=
  if j = i then (n:ℝ) else (n:ℝ)^(1-a k)

structure Raw (m : ℕ) (i : Fin k) (S : Fin k → Side n) : Prop where
  size : ∀ j, m ≤ 200*(S j).card
  y : ∀ j x, (((S j).filter fun e => e 1 = x).card:ℝ) ≤ yCap n m i j
  x : ∀ j x, (((S j).filter fun e => e 0 = x).card:ℝ) ≤ xCap n m i j
  z : ∀ j x, (((S j).filter fun e => e 2 = x).card:ℝ) ≤ xCap n m i j
  pair : ∀ j x z, (((S j).filter fun e => e 0 = x ∧ e 2 = z).card:ℝ) ≤ pairCap n i j

def Extract (k : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin k → System (Fin n)},
    Inputs H m → 0 < m → Window k n m → ∀ (i : Fin k) (R : Fin k → System (Fin n)),
    (∀ j, R j ⊆ H j) → (∀ j, m ≤ 2*(R j).card) →
    (∀ j, j ≠ i → ∀ x, (Ulam.degree (R j) x:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k) →
    m ≤ 2*((H i).filter fun e => ∃ x ∈ e, (Ulam.degree (H i) x:ℝ) ≤ (s m)^2/log n).card →
    ∃ S : Fin k → Side n, Raw m i S ∧ (∀ l, Partite (S l)) ∧
      ∀ l, ∀ e ∈ S l, edge e ∈ H l

end
end Ulam.Low
