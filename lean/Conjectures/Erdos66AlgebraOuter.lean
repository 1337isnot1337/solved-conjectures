module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraOuter.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsWord
public import Conjectures.Erdos66RemoteCyclic

/-! Section 4.2. Ordered cyclic pairs at the actual cutoff, including a partial copy. -/

@[expose] public section

namespace Erdos66.Digit.Encoding

open Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]

noncomputable def outer_pairs (E : Encoding m p) (Q n : ℕ) : Finset (ℕ × ℕ) :=
  cyclicPairs Q (E.D Q) (E.D Q) n

theorem mem_outer_pairs {E : Encoding m p} {Q n : ℕ} {x : ℕ × ℕ} :
    x ∈ E.outer_pairs Q n ↔ (x.1 ∈ E.D Q ∧ x.2 ∈ E.D Q) ∧ (x.1 + x.2) % Q = n :=
  mem_cyclicPairs

end Erdos66.Digit.Encoding
