-- Statement by @AkiRA-COM-FP (Apache-2.0).
-- https://github.com/lefttosolve2/open-math-agents/blob/d8f429c8914ceb7073e941ab6688fb1620932456/statements/arxiv-2609.13417.lean
-- Adaptation by OpenAI Codex and Cinna Davis. Define the target proposition without a placeholder proof.

import Mathlib

namespace OMA.S_arxiv_2609_13417

abbrev FiniteMatroid (n : ℕ) := Matroid (Fin n)

noncomputable def rankNat {n : ℕ} (M : FiniteMatroid n) : ℕ := M.eRank.toNat

noncomputable def flats {n : ℕ} (M : FiniteMatroid n) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n)).powerset.filter (fun F => M.IsFlat (F : Set (Fin n)))

noncomputable def characteristic {n : ℕ} (M : FiniteMatroid n) : Polynomial ℤ := by
  classical
  exact ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun A : Finset (Fin n) => (A : Set (Fin n)) ⊆ M.E),
    (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ (rankNat M - (M.eRk (A : Set (Fin n))).toNat)

/-- Polynomial reversal at the specified rank. -/
noncomputable def reverseAt (r : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (r + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ (r - j)

def IsInverseKLFamily {n : ℕ} (Q : FiniteMatroid n → Polynomial ℤ) : Prop :=
  ∀ M : FiniteMatroid n, M.Loopless →
    (rankNat M = 0 → Q M = 1) ∧
    (0 < rankNat M → 2 * (Q M).natDegree < rankNat M) ∧
    (-1 : Polynomial ℤ) ^ rankNat M * reverseAt (rankNat M) (Q M) =
      ∑ F ∈ flats M,
        let R := M.restrict (F : Set (Fin n))
        let C := M.contract (F : Set (Fin n))
        (-1 : Polynomial ℤ) ^ rankNat R * Q R * reverseAt (rankNat C) (characteristic C)

/-- The first internal Turán inequality for the ordinary inverse Kazhdan–Lusztig polynomial. -/
def goal : Prop :=
    ∀ n : ℕ, ∃ Q : FiniteMatroid n → Polynomial ℤ, IsInverseKLFamily Q ∧
      ∀ M : FiniteMatroid n,
        let p := Q (M.delete M.loops)
        2 ≤ p.natDegree → p.coeff 0 * p.coeff 2 ≤ (p.coeff 1) ^ 2

end OMA.S_arxiv_2609_13417
