import Conjectures.PolynomialJSets.Splitting
import Conjectures.PolynomialJSets.Countable
import Conjectures.PolynomialJSets.Uncountable

/-!
# Partitions of polynomial J-sets

A `J_p`-set in a semigroup `S` inside a commutative ring passes the following test: for finitely many
sequences `f` in `S` and finitely many polynomials `P` with zero constant term, it contains
`a + P (∑ h ∈ H, f h)` for all `f` and `P`, with one `a ∈ S` and one nonempty finite index set `H`
(`IsJp`; `IsJpNat` is the notion for positive integers and nonnegative coefficients).

* `exists_jp_split`: a `J_p`-set of positive integers is the disjoint union of two J-sets that are
  not `J_p`-sets.
* `countable_splitting`, `nat_splitting`: in a countably infinite semigroup every `J_p`-set splits
  into countably many disjoint `J_p`-sets and contains `2 ^ ℵ₀` infinite `J_p`-sets with pairwise
  finite intersections.
* `uncountable_counterexample`: a semigroup with `ℵ₂` elements has a `J_p`-set of size `ℵ₂` with no
  uncountable family of `J_p`-subsets that pairwise intersect in fewer than `ℵ₂` points, and in
  particular no uncountable family of pairwise disjoint ones. `exists_disjoint_subsets` notes that a
  set of size `ℵ₂` itself contains `ℵ₂` disjoint subsets of size `ℵ₂`.
* `exists_jp_cell`, `exists_nat_jp_cell`: every finite coloring of the whole semigroup has a `J_p`
  cell.
-/

namespace PolynomialJSets

open Polynomial Cardinal

/-- Question 17 of Goswami, Luperi Baglini and Patra in its literal form has a negative answer: the
family of `J_p`-sets is not strongly partition regular. -/
theorem not_strongly_partition_regular : ¬ ∀ A : Set ℕ, IsJpNat A → ∀ (κ : Type) [Finite κ]
    (c : ℕ → κ), ∃ k, IsJpNat {n | n ∈ A ∧ c n = k} := by
  classical
  intro h
  obtain ⟨A, red, -, hr, hA, -, hC⟩ := exists_jp_split
  obtain ⟨k, hk⟩ := h A hA Bool fun n => decide (n ∈ red)
  cases k
  · refine (hC _ (Or.inr rfl)).2.1 ?_
    convert hk using 1
    ext n; simp
  · refine (hC _ (Or.inl rfl)).2.1 ?_
    convert hk using 1
    ext n
    simpa using fun hn => hr hn

/-- The countable theorem for the positive integers when all integer coefficients are allowed. -/
theorem posInts_splitting (A : Set ℤ) (hA : IsJp posInts A) :
    (∃ B : ℕ → Set ℤ, (∀ j, IsJp posInts (B j)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ⋃ j, B j = A) ∧
    ∃ U : Set (Set ℤ), #U = 𝔠 ∧ (∀ C ∈ U, C ⊆ A ∧ C.Infinite ∧ IsJp posInts C) ∧
      ∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → (C ∩ C').Finite :=
  countable_splitting isAmbient_posInts (Set.to_countable _) infinite_posInts (Set.mem_univ _) A hA

/-- The countable theorem for the positive integers when the zero polynomial is excluded from the
tests, as in the polynomials from `ℕ` to `ℕ` of Goswami, Luperi Baglini and Patra. -/
theorem nonzero_splitting (A : Set ℤ) (hA : IsJpWith posInts (nonnegPoly \ {0}) A) :
    (∃ B : ℕ → Set ℤ, (∀ j, IsJpWith posInts (nonnegPoly \ {0}) (B j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ⋃ j, B j = A) ∧
    ∃ U : Set (Set ℤ), #U = 𝔠 ∧
      (∀ C ∈ U, C ⊆ A ∧ C.Infinite ∧ IsJpWith posInts (nonnegPoly \ {0}) C) ∧
      ∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → (C ∩ C').Finite :=
  countable_splitting isAmbient_posInts (Set.to_countable _) infinite_posInts
    (Cf := nonnegPoly \ {0})
    ⟨fun n => by rw [coeff_X]; split_ifs <;> norm_num, X_ne_zero⟩ A hA

/-- Over any infinite set of variables there is a `J_p`-set of which every `J_p`-subset meets each
of the pairwise disjoint countable sets `slice ξ`. -/
theorem exists_jp_meets_slices (κ : Type) [Infinite κ] :
    (∀ ξ : κ, (slice ξ).Countable) ∧ (∀ ξ η : κ, ξ ≠ η → Disjoint (slice ξ) (slice η)) ∧
    ∃ A ⊆ posConst κ, IsJp (posConst κ) A ∧
      ∀ C ⊆ A, IsJp (posConst κ) C → ∀ ξ : κ, (C ∩ slice ξ).Nonempty := by
  refine ⟨countable_slice, fun ξ η h => Set.disjoint_left.2 fun s h1 h2 => h (slice_eq h1 h2), ?_⟩
  have : Countable (MvPolynomial ℕ ℤ) := by
    rw [← mk_le_aleph0_iff]
    exact MvPolynomial.cardinalMk_le_max.trans (by simp)
  obtain ⟨τ, hτ⟩ := exists_type_map κ
  obtain ⟨B, hB, hB'⟩ := exists_typed (MvPolynomial ℕ ℤ)
  exact ⟨typedSet τ B, fun s hs => hs.1, isJp_typedSet τ hτ B hB', meets_slice τ B hB⟩

end PolynomialJSets
