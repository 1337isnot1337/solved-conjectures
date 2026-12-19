module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsWordInput.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsWord
public import Conjectures.Erdos66DigitsPeriodic
public import Conjectures.Erdos66RemoteHashScale

/-! Quantifiers for the finite construction before instantiating the
prefix translations or hash. The same atlas works for every supplied
family of earlier sets. -/

@[expose] public section
open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

def WordInput : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ m : Fin 16 → ℕ, ∃ f B k a : ℕ,
      (∀ i, 0 < m i) ∧ 2 ≤ f ∧ 0 < B ∧ 0 < k ∧ a.Coprime k ∧
      ∀ K : ℕ, 0 < K → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
        p ≡ a [MOD k] → ∃ A : Atlas m (ZMod p), (∀ i, (A i).Good ε) ∧
        ∀ Q : ℕ, B * ((∏ i, m i)*f^33*p^32) ≤ Q → Q ≤ K * ((∏ i, m i)*f^33*p^32) →
        ∀ E : Encoding m p, E.f = f → E.A = A → PrefixShift E.shifts →
        ∀ g : ℕ → Fin (hashSize Q^2),
        ∃ T : Tile Q, T.D = E.D Q ∧ T.Good δ C ∧
          ∀ x ∈ T.D, ∀ y ∈ T.D, T.τ x = T.τ y → g x = g y

end Erdos66.Digit
