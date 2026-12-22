import Mathlib

open scoped Classical

namespace Prove2MeWeetmanLocal

def localParams {W : Type*} (H : SimpleGraph W) (v k l : ℕ) : Prop :=
  Finite W ∧ Nat.card W = v ∧ H.Connected ∧
  (∃ a b : W, a ≠ b ∧ ¬ H.Adj a b) ∧
  (∀ a, (H.neighborSet a).ncard = k) ∧
  ∀ a b : W, a ≠ b →
    (H.neighborSet a ∩ H.neighborSet b).ncard = if H.Adj a b then l else 1

end Prove2MeWeetmanLocal
