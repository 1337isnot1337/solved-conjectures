import StarResidual

/-!
# Block families for all remainders of the rounded support bound

For a fixed i-set, remove it from every block that contains it.
A full part has t+1 points. A remainder too small to carry an
(r-i)-set is represented by its singletons, one per uncovered extension.
-/

namespace Stars
open Finset

def shortWidth (n d p : ℕ) : ℕ := if n % d < p then 1 else n % d

variable {A : Type*} [DecidableEq A]

/-- Every (i+1)-set has a unique block. A block consisting of just that
set records a member of the leave. -/
structure RoundedBlocks (V : Finset A) (B : Finset (Finset A)) (i t r : ℕ) : Prop where
  inside : ∀ X ∈ B, X ⊆ V
  shapes : ∀ X ∈ B, X.card = i+1+t ∨ X.card = i + shortWidth (V.card-i) (t+1) (r-i)
  cover : ∀ P : Finset A, P ⊆ V → P.card = i+1 → ∃! X, X ∈ B ∧ P ⊆ X
  count : ∀ P : Finset A, P ⊆ V → P.card = i →
    (B.filter fun X => P ⊆ X ∧ X.card = i+1+t).card = (V.card-i)/(t+1)

end Stars
