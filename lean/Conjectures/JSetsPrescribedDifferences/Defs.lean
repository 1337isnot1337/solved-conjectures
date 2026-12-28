import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hindman
import Mathlib.Data.Fintype.Card

/-!
# J-sets, combinatorially rich sets and their differences: definitions

Sets of positive integers are modelled as sets `A : Set ℕ`. The definitions quantify over positive
shifts and over sequences with positive entries. Terms of sequences are numbered from zero.
-/

open Finset

namespace JSetsPrescribedDifferences

/-- The set of positive differences of elements of `A`. -/
def diff (A : Set ℕ) : Set ℕ := {d | 0 < d ∧ ∃ a ∈ A, a + d ∈ A}

/-- The finite nonempty index set `H` works for the family `f` of sequences: after adding a common
positive integer, all the sums over `H` lie in `A`. -/
def Passes (A : Set ℕ) {ι : Type*} (f : ι → ℕ → ℕ) (H : Finset ℕ) : Prop :=
  H.Nonempty ∧ ∃ a, 0 < a ∧ ∀ i, a + ∑ t ∈ H, f i t ∈ A

/-- `A` is a J-set. -/
def IsJSet (A : Set ℕ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → ℕ → ℕ), (∀ i t, 0 < f i t) → ∃ H, Passes A f H

/-- For any `k` sequences the index set can be found below `R`. -/
def CRBound (A : Set ℕ) (k R : ℕ) : Prop :=
  ∀ f : Fin k → ℕ → ℕ, (∀ i t, 0 < f i t) → ∃ H ⊆ range R, Passes A f H

/-- `A` is combinatorially rich. -/
def IsCR (A : Set ℕ) : Prop := ∀ k, ∃ R, CRBound A k R

/-- `D` meets the set of finite subsums of every infinite sequence of positive integers. -/
def IPStar (D : Set ℕ) : Prop :=
  ∀ x : ℕ → ℕ, (∀ i, 0 < x i) → ∃ I : Finset ℕ, I.Nonempty ∧ ∑ i ∈ I, x i ∈ D

/-- `D` meets the set of finite subsums of every sequence of `r` positive integers. -/
def IPrStar (r : ℕ) (D : Set ℕ) : Prop :=
  ∀ x : Fin r → ℕ, (∀ i, 0 < x i) → ∃ I : Finset (Fin r), I.Nonempty ∧ ∑ i ∈ I, x i ∈ D

/-- `D` contains arbitrarily long intervals of positive integers. -/
def Thick (D : Set ℕ) : Prop := ∀ L, ∃ a, 0 < a ∧ ∀ n, a ≤ n → n ≤ a + L → n ∈ D

/-- `c + FS(x) ⊆ E`, for an integer `c`. -/
def ContainsTranslate (E : Set ℕ) (c : ℤ) (x : ℕ → ℕ) : Prop :=
  ∀ I : Finset ℕ, I.Nonempty → ∃ e ∈ E, (e : ℤ) = c + ∑ i ∈ I, (x i : ℤ)

section Ultrafilter

attribute [local instance] Ultrafilter.add

/-- `A` belongs to an additive idempotent ultrafilter all of whose members belong to `L`. -/
def Essential (L : Set ℕ → Prop) (A : Set ℕ) : Prop :=
  ∃ p : Ultrafilter ℕ, p + p = p ∧ A ∈ p ∧ ∀ B ∈ p, L B

end Ultrafilter

/-- `A` is a C-set. -/
def IsCSet (A : Set ℕ) : Prop := Essential IsJSet A

/-- `A` is an essential CR set. -/
def IsEssentialCR (A : Set ℕ) : Prop := Essential IsCR A

/-! ### Families of finite patterns -/

/-- The finite set of sums over `H` of the given sequences. -/
def cols {k : ℕ} (f : Fin k → ℕ → ℕ) (H : Finset ℕ) : Finset ℤ :=
  univ.image fun j => ((∑ t ∈ H, f j t : ℕ) : ℤ)

open scoped Pointwise in
/-- Property 3 for J-sets: every pattern can be extended by any finite list of sequences. -/
def ExtJ (𝒦 : Set (Finset ℤ)) : Prop :=
  ∀ U ∈ 𝒦, ∀ (k : ℕ) (f : Fin k → ℕ → ℕ), 0 < k → (∀ i t, 0 < f i t) →
    ∃ H : Finset ℕ, H.Nonempty ∧ U + cols f H ∈ 𝒦

open scoped Pointwise in
/-- Property 3 for CR sets: the index set is bounded in terms of the pattern and the number of
sequences. -/
def ExtCR (𝒦 : Set (Finset ℤ)) : Prop :=
  ∀ U ∈ 𝒦, ∀ k : ℕ, 0 < k → ∃ R, ∀ f : Fin k → ℕ → ℕ, (∀ i t, 0 < f i t) →
    ∃ H ⊆ range R, H.Nonempty ∧ U + cols f H ∈ 𝒦

/-- A nonempty collection of finite nonempty sets of integers, closed under translation and
nonempty subsets, with properties 1 and 2. -/
structure PatternClass (D : Set ℕ) (𝒦 : Set (Finset ℤ)) : Prop where
  nonempty : 𝒦.Nonempty
  ne : ∀ P ∈ 𝒦, P.Nonempty
  shift : ∀ P ∈ 𝒦, ∀ t : ℤ, P.image (t + ·) ∈ 𝒦
  sub : ∀ P ∈ 𝒦, ∀ Q ⊆ P, Q.Nonempty → Q ∈ 𝒦
  diff_mem : ∀ P ∈ 𝒦, ∀ a ∈ P, ∀ d : ℕ, 0 < d → a + d ∈ P → d ∈ D
  join : ∀ U ∈ 𝒦, ∀ V ∈ 𝒦, ∃ t : ℤ, U ∪ V.image (t + ·) ∈ 𝒦

end JSetsPrescribedDifferences
