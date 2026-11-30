import Mathlib

namespace Prove2MeFussNarayana

/-- Type B Fuss–Narayana entry `B(n, k) = C(n, k) * C(m * n, n - k)` (zero when `k > n`). -/
def fussNarayanaB (m n k : ℕ) : ℝ :=
  if k ≤ n then (Nat.choose n k : ℝ) * (Nat.choose (m * n) (n - k) : ℝ) else 0

/-- Type A Fuss–Narayana entry `A(n, k) = (1 / (n + 1)) * C(n + 1, k) * C(m * (n + 1), n - k)`
(zero when `k > n`). -/
noncomputable def fussNarayanaA (m n k : ℕ) : ℝ :=
  if k ≤ n then
    ((Nat.choose (n + 1) k : ℝ) * (Nat.choose (m * (n + 1)) (n - k) : ℝ)) / ((n + 1 : ℕ) : ℝ)
  else 0

/-- Ordinary Type B Fuss–Narayana triangle `[B(n, k)]_{n, k ≥ 0}`. -/
def matB (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k => fussNarayanaB m n k

/-- Ordinary Type A Fuss–Narayana triangle `[A(n, k)]_{n, k ≥ 0}`. -/
noncomputable def matA (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k => fussNarayanaA m n k

/-- Row-reversed Type B Fuss–Narayana triangle `[B(n, n - k)]_{n, k ≥ 0}` (zero for `k > n`). -/
def matBRev (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k =>
  if k ≤ n then fussNarayanaB m n (n - k) else 0

/-- Row-reversed Type A Fuss–Narayana triangle `[A(n, n - k)]_{n, k ≥ 0}` (zero for `k > n`). -/
noncomputable def matARev (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k =>
  if k ≤ n then fussNarayanaA m n (n - k) else 0

/-- Type B Fuss–Narayana square `[B(n + k, k)]_{n, k ≥ 0}`. -/
def matBSquare (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k => fussNarayanaB m (n + k) k

/-- Type A Fuss–Narayana square `[A(n + k, k)]_{n, k ≥ 0}`. -/
noncomputable def matASquare (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k => fussNarayanaA m (n + k) k

def TotallyNonnegative (M : Matrix ℕ ℕ ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃rows cols : Fin n → ℕ⦄, StrictMono rows → StrictMono cols →
    0 ≤ (M.submatrix rows cols).det

def IsStrictlyTotallyPos {ι R : Type*} [PartialOrder ι] [CommRing R] [PartialOrder R]
    (M : Matrix ι ι R) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃rows cols : Fin n → ι⦄, StrictMono rows → StrictMono cols →
    0 < (M.submatrix rows cols).det

end Prove2MeFussNarayana
