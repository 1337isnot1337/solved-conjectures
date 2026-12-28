import Conjectures.JSetsPrescribedDifferences.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ENat.Basic

/-!
# Unavoidable polynomial equations in J-sets: definitions

Sets of positive integers are modelled as sets `A : Set ℕ`, and terms of sequences are numbered from
zero. A degree bound is an element of `ℕ∞`, and `⊤` means that there is no bound. The J-sets, the
combinatorially rich sets, the C-sets and the predicate `Essential` are those of
`JSetsPrescribedDifferences`.
-/

namespace UnavoidableEquationsJSets

open Polynomial

/-- The members of a tuple `x₀, x₁, …, x_s` of integers satisfy
`R (x₁ - x₀, …, x_s - x₀) = 0`. -/
def Rel {s : ℕ} (R : MvPolynomial (Fin s) ℤ) (x₀ : ℤ) (x : Fin s → ℤ) : Prop :=
  MvPolynomial.eval (fun i => x i - x₀) R = 0

/-- `A` contains a solution: members `x₀, …, x_s`, not all equal, with
`R (x₁ - x₀, …, x_s - x₀) = 0`. -/
def Solves {s : ℕ} (R : MvPolynomial (Fin s) ℤ) (A : Set ℕ) : Prop :=
  ∃ x₀ ∈ A, ∃ x : Fin s → ℕ, (∀ i, x i ∈ A) ∧ (∃ i, x i ≠ x₀) ∧ Rel R x₀ fun i => x i

/-- `R` vanishes identically on a polynomial curve of degree at most `d`: a nonzero tuple of
rational polynomials that vanish at zero and have degree at most `d`. -/
def Curve {s : ℕ} (R : MvPolynomial (Fin s) ℤ) (d : ℕ∞) : Prop :=
  ∃ p : Fin s → ℚ[X], (∃ i, p i ≠ 0) ∧ (∀ i, (p i).eval 0 = 0 ∧ ((p i).natDegree : ℕ∞) ≤ d) ∧
    MvPolynomial.aeval p R = 0

/-- The condition `J(d)`. The tests are finite nonempty families `T` of nonzero polynomials with
nonnegative integer coefficients, zero constant term and degree at most `d`, together with finitely
many sequences of positive integers. For `d = ⊤` these are the polynomial J-sets. -/
def IsJd (d : ℕ∞) (A : Set ℕ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → ℕ → ℕ) (T : Finset ℕ[X]), 0 < k → T.Nonempty → (∀ i t, 0 < f i t) →
    (∀ P ∈ T, P ≠ 0 ∧ P.eval 0 = 0 ∧ (P.natDegree : ℕ∞) ≤ d) →
    ∃ a, 0 < a ∧ ∃ H : Finset ℕ, H.Nonempty ∧ ∀ i, ∀ P ∈ T, a + P.eval (∑ h ∈ H, f i h) ∈ A

/-- The condition `J(d)` with the zero polynomial allowed in the tests. -/
def IsJdZero (d : ℕ∞) (A : Set ℕ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → ℕ → ℕ) (T : Finset ℕ[X]), 0 < k → T.Nonempty → (∀ i t, 0 < f i t) →
    (∀ P ∈ T, P.eval 0 = 0 ∧ (P.natDegree : ℕ∞) ≤ d) →
    ∃ a, 0 < a ∧ ∃ H : Finset ℕ, H.Nonempty ∧ ∀ i, ∀ P ∈ T, a + P.eval (∑ h ∈ H, f i h) ∈ A

/-- The condition `U(d)`: integer sequences and integer polynomials, including zero, are allowed,
and the index set is bounded in terms of `A`, the number of sequences and the polynomials. -/
def IsUd (d : ℕ∞) (A : Set ℕ) : Prop :=
  ∀ (k : ℕ) (T : Finset ℤ[X]), 0 < k → T.Nonempty →
    (∀ P ∈ T, P.eval 0 = 0 ∧ (P.natDegree : ℕ∞) ≤ d) →
    ∃ N : ℕ, ∀ f : Fin k → ℕ → ℤ, ∃ a : ℕ, 0 < a ∧ ∃ H ⊆ Finset.range N, H.Nonempty ∧
      ∀ i, ∀ P ∈ T, ∃ b ∈ A, (b : ℤ) = a + P.eval (∑ h ∈ H, f i h)

/-- `A` is PP-rich: for every finite nonempty family `T` of nonzero polynomials with nonnegative
integer coefficients and zero constant term, `a + P x ∈ A` for all `P ∈ T`, for some positive `a`
and `x`. -/
def IsPPRich (A : Set ℕ) : Prop :=
  ∀ T : Finset ℕ[X], T.Nonempty → (∀ P ∈ T, P ≠ 0 ∧ P.eval 0 = 0) →
    ∃ a x : ℕ, 0 < a ∧ 0 < x ∧ ∀ P ∈ T, a + P.eval x ∈ A

/-- The PP-rich condition with the zero polynomial allowed in the tests. -/
def IsPPRichZero (A : Set ℕ) : Prop :=
  ∀ T : Finset ℕ[X], T.Nonempty → (∀ P ∈ T, P.eval 0 = 0) →
    ∃ a x : ℕ, 0 < a ∧ 0 < x ∧ ∀ P ∈ T, a + P.eval x ∈ A

/-- The PP-rich condition with integer coefficients. -/
def IsPPRichInt (A : Set ℕ) : Prop :=
  ∀ T : Finset ℤ[X], T.Nonempty → (∀ P ∈ T, P.eval 0 = 0) →
    ∃ a x : ℕ, 0 < a ∧ 0 < x ∧ ∀ P ∈ T, ∃ b ∈ A, 0 < b ∧ (b : ℤ) = a + P.eval (x : ℤ)

/-- `A` is a polynomial C-set: it belongs to an additive idempotent ultrafilter all of whose members
are polynomial J-sets. -/
def IsPolyCSet (A : Set ℕ) : Prop := JSetsPrescribedDifferences.Essential (IsJd ⊤) A

/-- A set of integers is admissible if it contains no solution of `R`. -/
def Adm {s : ℕ} (R : MvPolynomial (Fin s) ℤ) (P : Set ℤ) : Prop :=
  ∀ x₀ ∈ P, ∀ x : Fin s → ℤ, (∀ i, x i ∈ P) → Rel R x₀ x → ∀ i, x i = x₀

end UnavoidableEquationsJSets
