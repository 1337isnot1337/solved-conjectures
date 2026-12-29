import Conjectures.GorensteinFourSI.Construct
import Conjectures.GorensteinFourSI.Contradiction

/-!
# Gorenstein Hilbert functions in codimension four

Let `K` be a field of characteristic zero. This module proves that the Hilbert functions of the
standard graded Artinian Gorenstein quotients of the polynomial ring in four variables without
linear relations are the SI-sequences that start with `1, 4`, provided that the external two-section
theorem `TwoSection K` holds.

* `exists_gorenstein` (in `Construct`): every SI-sequence that starts with `1, 4` occurs. This
  direction is unconditional. `exists_gorenstein_no_linear_relations` states that the quotient has no
  linear relations.
* `isSISequence_of_twoSection`: the Hilbert function of every such quotient is an SI-sequence. This
  direction assumes `TwoSection K`. It allows linear relations.
* `gorenstein_iff_isSISequence`: the characterization, under the same assumption.
* `differences_are_hilbertFunction`: the first differences through the middle are the start of the
  Hilbert function of a standard graded algebra, under the same assumption.
* `example_isSISequence_iff`, `exists_gorenstein_example`, `gorenstein_example_iff` and
  `example_forty_six`: the sequence `1, 4, 10, 20, 35, 40, z, 40, 35, 20, 10, 4, 1`.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol hilbertFunction hilbertFunction_add finrank_pol)
open ZanelloLevelFirstHalf (firstDiff)
open GorensteinHilbertMinima (growth growth_zero le_growth_iff)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K]

/-- **Necessity.** Assume the two-section theorem over `K`. The Hilbert function of a standard graded
Artinian Gorenstein quotient of the polynomial ring in four variables is an SI-sequence. -/
theorem isSISequence_of_twoSection [CharZero K] (hK : TwoSection K)
    {I : Ideal (MvPolynomial (Fin 4) K)} {e : ℕ} (hI : IsGorenstein I e) :
    IsSISequence e (hilbertFunction I) := by
  have h1 := hI.type_one
  obtain ⟨Φ, hΦ, hΦ0, rfl⟩ := hI.exists_form
  have h0 : hilbertFunction (kerIdeal Φ) 0 = 1 := by
    rw [hilbertFunction_symm hΦ (Nat.zero_add e), h1]
  refine ⟨fun j hj => hilbertFunction_symm hΦ (Nat.add_sub_cancel' hj), fun j hj => ?_, ?_, ?_, ?_⟩
  · have h2 := hilbertFunction_add (kerIdeal Φ) j
    have h3 : Pol (Fin 4) K j ⊓ (kerIdeal Φ).restrictScalars K = Pol (Fin 4) K j :=
      inf_eq_left.2 fun g hg => mem_kerIdeal_of_lt hΦ hj hg
    rw [h3] at h2
    exact Nat.add_eq_right.1 h2
  · rw [firstDiff, h0, Nat.cast_one]
  · intro l hl
    cases l with
    | zero => exact Int.natCast_nonneg _
    | succ l =>
      have h2 := hilbert_mono hK hΦ (n := l) (by omega)
      rw [firstDiff]
      omega
  · intro l hl hle
    by_contra! h2
    obtain ⟨q, b, r, R, hL⟩ := exists_longRow hK hΦ hΦ0 hl (by omega) h2
    exact hL.false hK hΦ hΦ0 (by omega)

/-- **Hilbert functions in codimension four.** Assume the two-section theorem over the field `K` of
characteristic zero. A sequence is the Hilbert function of a standard graded Artinian Gorenstein
algebra of socle degree `e` in four variables without linear relations if and only if it is an
SI-sequence of socle degree `e` that starts with `1, 4`. -/
theorem gorenstein_iff_isSISequence [CharZero K] (hK : TwoSection K) (e : ℕ) (h : ℕ → ℕ) :
    (∃ I : Ideal (MvPolynomial (Fin 4) K), IsGorenstein I e ∧
        (∀ f ∈ I, f ∈ homogeneousSubmodule (Fin 4) K 1 → f = 0) ∧ ∀ j, hilbertFunction I j = h j) ↔
      IsSISequence e h ∧ h 0 = 1 ∧ h 1 = 4 := by
  have key : ∀ I : Ideal (MvPolynomial (Fin 4) K),
      (∀ f ∈ I, f ∈ homogeneousSubmodule (Fin 4) K 1 → f = 0) ↔ hilbertFunction I 1 = 4 := by
    intro I
    have h1 := hilbertFunction_add I 1
    rw [finrank_pol, Fintype.card_fin, Nat.multichoose_one_right] at h1
    have h2 : (∀ f ∈ I, f ∈ homogeneousSubmodule (Fin 4) K 1 → f = 0) ↔
        Pol (Fin 4) K 1 ⊓ I.restrictScalars K = ⊥ := by
      rw [eq_bot_iff]
      exact ⟨fun h f hf => h f hf.2 hf.1, fun h f hf hf1 => h ⟨hf1, hf⟩⟩
    have h3 : FiniteDimensional K ↥(Pol (Fin 4) K 1 ⊓ I.restrictScalars K) :=
      finite_of_le_pol inf_le_left
    rw [h2, ← Submodule.finrank_eq_zero (R := K)]
    omega
  constructor
  · rintro ⟨I, hI, hlin, hh⟩
    obtain rfl : hilbertFunction I = h := funext hh
    have h1 := isSISequence_of_twoSection hK hI
    have h2 := h1.osequence.zero
    rw [firstDiff] at h2
    exact ⟨h1, by exact_mod_cast h2, (key I).1 hlin⟩
  · rintro ⟨hh, -, h4⟩
    obtain ⟨I, hI, hj⟩ := exists_gorenstein (K := K) hh h4
    exact ⟨I, hI, (key I).2 (by rw [hj, h4]), hj⟩

/-- The first differences through the middle are the first dimensions of a standard graded algebra.
This is the form of the theorem in the written proof, and it assumes the two-section theorem. -/
theorem differences_are_hilbertFunction [CharZero K] (hK : TwoSection K)
    {I : Ideal (MvPolynomial (Fin 4) K)} {e : ℕ} (hI : IsGorenstein I e) :
    ∃ (n : ℕ) (J : Ideal (MvPolynomial (Fin n) K)),
      J.IsHomogeneous (homogeneousSubmodule (Fin n) K) ∧
        ∀ l ≤ e / 2, (hilbertFunction J l : ℤ) = firstDiff (hilbertFunction I) l :=
  ((isGrowthSequence_iff_hilbertFunction K).1 (isSISequence_of_twoSection hK hI).osequence).2

/-- The sequence `1, 4, 10, 20, 35, 40, z, 40, 35, 20, 10, 4, 1`, extended by zero. -/
def exampleSequence (z j : ℕ) : ℕ := [1, 4, 10, 20, 35, 40, z, 40, 35, 20, 10, 4, 1].getD j 0

theorem exampleSequence_eq_zero {z j : ℕ} (hj : 12 < j) : exampleSequence z j = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [show 12 + n + 1 = n + 13 by omega]
  rfl

/-- The example is an SI-sequence exactly for `40 ≤ z ≤ 45`. -/
theorem example_isSISequence_iff (z : ℕ) :
    IsSISequence 12 (exampleSequence z) ↔ 40 ≤ z ∧ z ≤ 45 := by
  have h6 : firstDiff (exampleSequence z) 6 = (z : ℤ) - 40 := rfl
  constructor
  · intro h
    have h1 := h.osequence.nonneg 6 le_rfl
    have h2 := h.osequence.growth_le 5 (by omega) le_rfl
    have h3 : growth 5 (firstDiff (exampleSequence z) 5).toNat = 5 := by
      change growth 5 5 = 5
      decide
    rw [h3, h6] at h2
    rw [h6] at h1
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_, rfl, fun l hl => ?_, fun l hl hl6 => ?_⟩
    · interval_cases j <;> rfl
    · exact exampleSequence_eq_zero hj
    · change l ≤ 6 at hl
      interval_cases l
      · exact (by decide : (0 : ℤ) ≤ 1)
      · exact (by decide : (0 : ℤ) ≤ 4 - 1)
      · exact (by decide : (0 : ℤ) ≤ 10 - 4)
      · exact (by decide : (0 : ℤ) ≤ 20 - 10)
      · exact (by decide : (0 : ℤ) ≤ 35 - 20)
      · exact (by decide : (0 : ℤ) ≤ 40 - 35)
      · rw [h6]
        omega
    · change l + 1 ≤ 6 at hl6
      have hl5 : l ≤ 5 := by omega
      interval_cases l
      · exact (by decide : (10 : ℤ) - 4 ≤ growth 1 3)
      · exact (by decide : (20 : ℤ) - 10 ≤ growth 2 6)
      · exact (by decide : (35 : ℤ) - 20 ≤ growth 3 10)
      · exact (by decide : (40 : ℤ) - 35 ≤ growth 4 15)
      · rw [h6]
        have h3 : ((growth 5 (firstDiff (exampleSequence z) 5).toNat : ℕ) : ℤ) = 5 :=
          congrArg Nat.cast (by change growth 5 5 = 5; decide)
        rw [h3]
        omega

/-- For `40 ≤ z ≤ 45` the example is the Hilbert function of a Gorenstein algebra. -/
theorem exists_gorenstein_example (K : Type*) [Field K] [CharZero K] {z : ℕ} (h1 : 40 ≤ z)
    (h2 : z ≤ 45) : ∃ I : Ideal (MvPolynomial (Fin 4) K), IsGorenstein I 12 ∧
      ∀ j, hilbertFunction I j = exampleSequence z j :=
  exists_gorenstein ((example_isSISequence_iff z).2 ⟨h1, h2⟩) rfl

/-- Assuming the two-section theorem, the values `40 ≤ z ≤ 45` are the only ones for which the
example is the Hilbert function of a Gorenstein algebra in four variables. -/
theorem gorenstein_example_iff [CharZero K] (hK : TwoSection K) (z : ℕ) :
    (∃ I : Ideal (MvPolynomial (Fin 4) K), IsGorenstein I 12 ∧
      ∀ j, hilbertFunction I j = exampleSequence z j) ↔ 40 ≤ z ∧ z ≤ 45 := by
  refine ⟨?_, fun h => exists_gorenstein_example K h.1 h.2⟩
  rintro ⟨I, hI, hh⟩
  rw [← example_isSISequence_iff, ← (funext hh : hilbertFunction I = _)]
  exact isSISequence_of_twoSection hK hI

/-- For `z = 46` the example is symmetric, it increases up to degree `6`, and it is the Hilbert
function of a standard graded algebra. It is not an SI-sequence. The
largest value that Macaulay's inequality allows in degree `6` after `40` is `54`. -/
theorem example_forty_six (K : Type*) [Field K] :
    (∀ j ≤ 12, exampleSequence 46 j = exampleSequence 46 (12 - j)) ∧
    (∀ j < 6, exampleSequence 46 j < exampleSequence 46 (j + 1)) ∧
    growth 5 40 = 54 ∧
    (∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
      I.IsHomogeneous (homogeneousSubmodule (Fin n) K) ∧
        ∀ l, hilbertFunction I l = exampleSequence 46 l) ∧
    ¬ IsSISequence 12 (exampleSequence 46) := by
  refine ⟨by decide, by decide, by decide, ?_, fun h => ?_⟩
  · have h1 : IsGrowthSequence (fun l => (exampleSequence 46 l : ℤ)) 13 := by
      refine ⟨rfl, fun l _ => Int.natCast_nonneg _, fun l hl hl13 => ?_⟩
      have hl12 : l ≤ 12 := by omega
      interval_cases l <;> decide +kernel
    obtain ⟨-, n, I, hI, hh⟩ := (isGrowthSequence_iff_hilbertFunction K).1 h1
    have h2 : ∀ l, hilbertFunction I (l + 13) = 0 := by
      intro l
      induction l with
      | zero => exact_mod_cast hh 13 le_rfl
      | succ l ih =>
        have h3 := (le_growth_iff (l + 12) _ _).2 (shad_hilbertFunction_le hI (l + 13))
        rw [ih, growth_zero] at h3
        exact Nat.le_zero.1 h3
    refine ⟨n, I, hI, fun l => ?_⟩
    rcases Nat.lt_or_ge 12 l with hl | hl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 13 ≤ l by omega)
      rw [h2, exampleSequence_eq_zero hl]
    · exact_mod_cast hh l (by omega)
  · have := (example_isSISequence_iff 46).1 h
    omega

/-- A quotient of the polynomial ring in four variables has no linear relations exactly when its
graded piece of degree one has dimension four. -/
theorem no_linear_relations_iff (I : Ideal (MvPolynomial (Fin 4) K)) :
    (∀ f ∈ I, f ∈ homogeneousSubmodule (Fin 4) K 1 → f = 0) ↔ hilbertFunction I 1 = 4 := by
  have h1 := hilbertFunction_add I 1
  rw [finrank_pol, Fintype.card_fin, Nat.multichoose_one_right] at h1
  have h2 : (∀ f ∈ I, f ∈ homogeneousSubmodule (Fin 4) K 1 → f = 0) ↔
      Pol (Fin 4) K 1 ⊓ I.restrictScalars K = ⊥ := by
    rw [eq_bot_iff]
    exact ⟨fun h f hf => h f hf.2 hf.1, fun h f hf hf1 => h ⟨hf1, hf⟩⟩
  have h3 : FiniteDimensional K ↥(Pol (Fin 4) K 1 ⊓ I.restrictScalars K) :=
    finite_of_le_pol inf_le_left
  rw [h2, ← Submodule.finrank_eq_zero (R := K)]
  omega

/-- **Sufficiency, without assumptions.** Over a field of characteristic zero every SI-sequence that
starts with `1, 4` is the Hilbert function of a standard graded Artinian Gorenstein algebra in four
variables without linear relations. -/
theorem exists_gorenstein_no_linear_relations [CharZero K] {e : ℕ} {h : ℕ → ℕ}
    (hh : IsSISequence e h) (h4 : h 1 = 4) :
    ∃ I : Ideal (MvPolynomial (Fin 4) K), IsGorenstein I e ∧
      (∀ f ∈ I, f ∈ homogeneousSubmodule (Fin 4) K 1 → f = 0) ∧ ∀ j, hilbertFunction I j = h j := by
  obtain ⟨I, hI, hj⟩ := exists_gorenstein (K := K) hh h4
  exact ⟨I, hI, (no_linear_relations_iff I).2 (by rw [hj, h4]), hj⟩

end GorensteinFourSI
