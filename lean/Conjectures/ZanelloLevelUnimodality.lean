import Conjectures.ZanelloLevelUnimodality.Negative

/-!
# When level Hilbert functions must be unimodal

A level algebra of socle degree `e` is a quotient of a polynomial ring by a homogeneous ideal `I`
that is finite-dimensional and whose socle is its piece of degree `e`, which is not zero
(`ZanelloLevelInterval.IsLevelAlgebra I e`). Its codimension is `hilbertFunction I 1` and its type
is `hilbertFunction I e`. A sequence is `Unimodal` if it does not decrease up to some place and does
not increase from there on.

* `unimodal_of_type_le_four`: over every field, codimension at most three and type at most four
  force a unimodal Hilbert function.
* `unimodal_of_codimension_le_two`: over every field, codimension at most two forces it.
* `exists_not_unimodal`: over every infinite field there are level algebras with a non-unimodal
  Hilbert function in codimension three for every type `t ≥ 5`, in codimension four for every type
  `t ≥ 2` and in every codimension `r ≥ 5` for every type `t ≥ 1`.
* `question_six`: the answer to Zanello's Question 6 is four, over every infinite field.
* `forces_unimodal_iff`: the resulting table for all codimensions and types except codimension four
  and type one.
* `exists_codimension_three`, `exists_codimension_four`, `exists_codimension_five`: the families of
  examples with their entries, and `example_isLevelVector`: the displayed example of codimension
  four, type two and socle degree 39.

The case of codimension four and type one, the Gorenstein algebras of codimension four, is not
treated.
-/

namespace ZanelloLevelUnimodality

open MvPolynomial ZanelloLevelInterval

/-- Over the field `K`, every level algebra of codimension `r` and type `t` has a unimodal Hilbert
function. -/
def ForcesUnimodal (K : Type*) [Field K] (r t : ℕ) : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)) (e : ℕ), IsLevelAlgebra I e →
    hilbertFunction I 1 = r → hilbertFunction I e = t → Unimodal (hilbertFunction I)

/-- **Zanello's Question 6.** Over every infinite field, the largest `t₀` such that every level
Hilbert function of codimension three and type at most `t₀` is unimodal is four. -/
theorem question_six (K : Type*) [Field K] [Infinite K] :
    IsGreatest {t₀ : ℕ | ∀ t ≤ t₀, ForcesUnimodal K 3 t} 4 := by
  constructor
  · intro t ht n I e hI h1 h2
    exact unimodal_of_type_le_four hI h1.le (h2.trans_le ht)
  · intro t₀ h
    by_contra hlt
    obtain ⟨I, e, hI, h1, h2, h3⟩ := exists_not_unimodal K (r := 3) (t := 5)
      (Or.inl ⟨rfl, le_rfl⟩)
    exact h3 (h 5 (by omega) 3 I e hI h1 h2)

/-- **The table.** Over every infinite field, codimension `r` and type `t ≥ 1` force a unimodal
Hilbert function exactly if `r ≤ 2`, or `r = 3` and `t ≤ 4`. The pair `(4, 1)` is excluded. -/
theorem forces_unimodal_iff (K : Type*) [Field K] [Infinite K] {r t : ℕ} (ht : 1 ≤ t)
    (hrt : ¬ (r = 4 ∧ t = 1)) : ForcesUnimodal K r t ↔ r ≤ 2 ∨ r = 3 ∧ t ≤ 4 := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨I, e, hI, h1, h2, h3⟩ := exists_not_unimodal K (r := r) (t := t) (by omega)
    exact h3 (h r I e hI h1 h2)
  · rintro (h | ⟨rfl, h⟩) n I e hI h1 h2
    · exact unimodal_of_codimension_le_two hI (h1.trans_le h)
    · exact unimodal_of_type_le_four hI h1.le (h2.trans_le h)

/-- The first example of Section 3.1, of codimension three, type five and socle degree 63. -/
theorem exists_three_five (K : Type*) [Field K] [Infinite K] :
    ∃ I : Ideal (MvPolynomial (Fin 3) K), IsLevelAlgebra I 63 ∧ hilbertFunction I 1 = 3 ∧
      hilbertFunction I 63 = 5 ∧ hilbertFunction I 42 = 946 ∧ hilbertFunction I 43 = 945 ∧
      hilbertFunction I 44 = 945 ∧ hilbertFunction I 45 = 946 := by
  obtain ⟨I, hI, h1, h2, h⟩ := exists_codimension_three (K := K) (c := 21) (t := 5) le_rfl le_rfl
    (by decide)
  exact ⟨I, hI, h1, h2, h 42 (by omega) (by omega), h 43 (by omega) (by omega),
    h 44 (by omega) (by omega), h 45 (by omega) (by omega)⟩

/-- Question 6 for Hilbert functions as sequences: the largest `t₀` such that every level Hilbert
function `h` with `h 1 = 3` and last entry at most `t₀` is unimodal is four. -/
theorem question_six_isLevelHilbert (K : Type*) [Field K] [Infinite K] :
    IsGreatest {t₀ : ℕ | ∀ (e : ℕ) (h : ℕ → ℕ), IsLevelHilbert K e h → h 1 = 3 → h e ≤ t₀ →
      Unimodal h} 4 := by
  constructor
  · rintro e h ⟨n, I, hI, hh⟩ h1 h2
    obtain rfl : hilbertFunction I = h := funext hh
    exact unimodal_of_type_le_four hI h1.le h2
  · intro t₀ h
    by_contra hlt
    obtain ⟨I, e, hI, h1, h2, h3⟩ := exists_not_unimodal K (r := 3) (t := 5)
      (Or.inl ⟨rfl, le_rfl⟩)
    exact h3 (h e _ ⟨3, I, hI, fun _ => rfl⟩ h1 (by omega))

/-- Codimension three and type at most four force a unimodal Hilbert function over every field,
finite fields included. -/
theorem forcesUnimodal_three (K : Type*) [Field K] {t : ℕ} (ht : t ≤ 4) : ForcesUnimodal K 3 t :=
  fun _ _ _ hI h1 h2 => unimodal_of_type_le_four hI h1.le (h2.trans_le ht)

end ZanelloLevelUnimodality
