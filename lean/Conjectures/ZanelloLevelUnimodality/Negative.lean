import Conjectures.ZanelloLevelUnimodality.Positive
import Conjectures.ZanelloLevelUnimodality.Four
import Conjectures.ZanelloLevelUnimodality.Five
import Conjectures.ZanelloLevelUnimodality.AddPower
import Mathlib.Tactic.IntervalCases

/-!
# Level algebras with non-unimodal Hilbert functions

The spaces of functionals of the preceding files are turned into level algebras over an arbitrary
infinite field. The closed formulas are stated with `P n = (n + 2).choose 2`.
-/

namespace ZanelloLevelUnimodality

open MvPolynomial Module ZanelloLevelInterval

variable {K : Type*} [Field K]

/-- The level algebra of a space of functionals. -/
theorem exists_level_of {σ : Type*} [Finite σ] {W : Submodule K (Fun σ K)} {e : ℕ}
    (hW : W ≤ Form σ K e) (h0 : W ≠ ⊥) : ∃ I : Ideal (MvPolynomial σ K), IsLevelAlgebra I e ∧
      ∀ j l, j + l = e → hilbertFunction I l = finrank K (Der j W) := by
  refine ⟨ann W, ann_isLevelAlgebra hW h0, fun j l hjl => ?_⟩
  have h1 := hilbertFunction_add (ann W) l
  have h2 := finrank_der_add_ann hW hjl
  omega

theorem ne_bot_of_finrank {V : Type*} [AddCommGroup V] [Module K V] {W : Submodule K V} {t : ℕ}
    (h : finrank K W = t) (ht : 1 ≤ t) : W ≠ ⊥ := by
  rintro rfl
  rw [finrank_bot] at h
  omega

/-- Adding powers of `s` new variables. -/
theorem exists_add_powers {n : ℕ} {W : Submodule K (Fun (Fin n) K)} {e : ℕ} (he : e ≠ 0)
    (hW : W ≤ Form (Fin n) K e) (h0 : W ≠ ⊥) (s : ℕ) :
    ∃ W' ≤ Form (Fin (n + s)) K e, W' ≠ ⊥ ∧ finrank K W' = finrank K W ∧
      ∀ j l, j + l = e → 1 ≤ j → 1 ≤ l → finrank K (Der j W') = finrank K (Der j W) + s := by
  induction s with
  | zero => exact ⟨W, hW, h0, rfl, fun j l _ _ _ => rfl⟩
  | succ s ih =>
    obtain ⟨W₁, h1, h2, h3, h4⟩ := ih
    obtain ⟨W₂, h5, h6, h7⟩ := exists_add_power he h1 h2
    have hfin := finite_of_le_form h1
    refine ⟨W₂, h5, ne_bot_of_finrank h6 (Submodule.one_le_finrank_iff.2 h2), h6.trans h3,
      fun j l hjl hj hl => ?_⟩
    exact (h7 j l hjl hj hl).trans (by rw [h4 j l hjl hj hl, add_assoc])

/-- **Section 3.1.** For `c ≥ 21` and `5 ≤ t ≤ dim R_{3c} + 1` there is a level algebra of
codimension three, type `t` and socle degree `3 c` with the stated entries. -/
theorem exists_codimension_three [Infinite K] {c t : ℕ} (hc : 21 ≤ c) (ht : 5 ≤ t)
    (ht' : t ≤ P (3 * c) - P (2 * c) + 1) :
    ∃ I : Ideal (MvPolynomial (Fin 3) K), IsLevelAlgebra I (3 * c) ∧ hilbertFunction I 1 = 3 ∧
      hilbertFunction I (3 * c) = t ∧ ∀ l, 2 * c ≤ l → l ≤ 2 * c + 3 →
        hilbertFunction I l = P l - P (l - c) + P (3 * c - l) := by
  have h1 := phi_add_P (d := c) (n := 3 * c) (by omega)
  rw [show 3 * c - c = 2 * c by omega] at h1
  obtain ⟨W, hW, hWt, hW3, hl⟩ := exists_three (K := K) hc ht (by omega)
  obtain ⟨I, hI, hh⟩ := exists_level_of hW (ne_bot_of_finrank hWt (by omega))
  refine ⟨I, hI, (hh _ 1 (by omega)).trans hW3, ?_, fun l h2 h3 => ?_⟩
  · rw [hh 0 (3 * c) (by omega), der_zero, hWt]
  · rw [hh (3 * c - l) l (by omega), hl _ l (by omega) h2 h3]
    have := phi_add_P (d := c) (n := l) (by omega)
    omega

/-- **Sections 3.2 and 3.3.** For `c ≥ 19` and `2 ≤ t ≤ dim R_{2c+1} + 1` and every `s` there is a
level algebra of codimension `4 + s`, type `t` and socle degree `2 c + 1` with the stated
entries. -/
theorem exists_codimension_four [Infinite K] {c t : ℕ} (hc : 19 ≤ c) (ht : 2 ≤ t)
    (ht' : t ≤ P (2 * c + 1) - P (c + 1) + 1) (s : ℕ) :
    ∃ I : Ideal (MvPolynomial (Fin (4 + s)) K), IsLevelAlgebra I (2 * c + 1) ∧
      hilbertFunction I 1 = 4 + s ∧ hilbertFunction I (2 * c + 1) = t ∧
      (∀ l, 1 ≤ l → l ≤ c → hilbertFunction I l = (l + 1) ^ 2 + s) ∧
      ∀ l, c + 1 ≤ l → l ≤ c + 4 →
        hilbertFunction I l = P l - P (l - c) + P (2 * c + 1 - l) + s := by
  have h1 := phi_add_P (d := c) (n := 2 * c + 1) (by omega)
  rw [show 2 * c + 1 - c = c + 1 by omega] at h1
  obtain ⟨W, hW, hWt, hlow, hmid, -⟩ := exists_four (K := K) hc ht (by omega)
  obtain ⟨W', hW', h0, hWt', hadd⟩ := exists_add_powers (by omega) hW
    (ne_bot_of_finrank hWt (by omega)) s
  obtain ⟨I, hI, hh⟩ := exists_level_of hW' h0
  have h2 : ∀ l, 1 ≤ l → l ≤ c → hilbertFunction I l = (l + 1) ^ 2 + s := fun l h3 h4 => by
    rw [hh (2 * c + 1 - l) l (by omega), hadd _ l (by omega) (by omega) h3,
      hlow _ l (by omega) h4]
  refine ⟨I, hI, h2 1 le_rfl (by omega), ?_, h2, fun l h3 h4 => ?_⟩
  · rw [hh 0 (2 * c + 1) (by omega), der_zero, hWt', hWt]
  · rw [hh (2 * c + 1 - l) l (by omega), hadd _ l (by omega) (by omega) (by omega),
      hmid _ l (by omega) h3 h4]
    have := phi_add_P (d := c) (n := l) (by omega)
    omega

/-- **Section 3.3, type one.** For every `s` there is a Gorenstein algebra of codimension `5 + s`
and socle degree sixteen with the entries `91 + s, 90 + s, 91 + s` in degrees `7, 8, 9`. -/
theorem exists_codimension_five [Infinite K] (s : ℕ) :
    ∃ I : Ideal (MvPolynomial (Fin (5 + s)) K), IsLevelAlgebra I 16 ∧
      hilbertFunction I 1 = 5 + s ∧ hilbertFunction I 16 = 1 ∧ hilbertFunction I 7 = 91 + s ∧
      hilbertFunction I 8 = 90 + s ∧ hilbertFunction I 9 = 91 + s := by
  obtain ⟨W, hW, hW1, h15, h9, h8, h7⟩ := exists_five (K := K)
  obtain ⟨W', hW', h0, hWt, hadd⟩ := exists_add_powers (by omega) hW
    (ne_bot_of_finrank hW1 le_rfl) s
  obtain ⟨I, hI, hh⟩ := exists_level_of hW' h0
  have h : ∀ j l, j + l = 16 → 1 ≤ j → 1 ≤ l → hilbertFunction I l = finrank K (Der j W) + s :=
    fun j l h1 h2 h3 => (hh j l h1).trans (hadd j l h1 h2 h3)
  refine ⟨I, hI, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h 15 1 rfl (by omega) le_rfl, h15]
  · rw [hh 0 16 rfl, der_zero, hWt, hW1]
  · rw [h 9 7 rfl (by omega) (by omega), h9]
  · rw [h 8 8 rfl (by omega) (by omega), h8]
  · rw [h 7 9 rfl (by omega) (by omega), h7]

/-- **The displayed example** of codimension four, type two and socle degree 39. -/
theorem example_isLevelVector [Infinite K] : IsLevelVector K
    [1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225, 256, 289, 324, 361, 400,
      438, 437, 437, 438, 392, 345, 301, 260, 222, 187, 155, 126, 100, 77, 57, 40, 26, 15, 7,
      2] := by
  obtain ⟨W, hW, hWt, hlow, hmid, htwo⟩ := exists_four (K := K) (c := 19) (t := 2) le_rfl le_rfl
    (by decide)
  obtain ⟨I, hI, hh⟩ := exists_level_of hW (ne_bot_of_finrank hWt (by omega))
  refine ⟨4, I, hI, fun l => ?_⟩
  rcases Nat.lt_or_ge 39 l with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 40 := ⟨l - 40, by omega⟩
    exact hilbertFunction_eq_zero hI h
  rcases Nat.lt_or_ge 19 l with h1 | h1
  · rcases Nat.lt_or_ge 23 l with h2 | h2
    · rcases Nat.eq_or_lt_of_le h with rfl | h3
      · rw [hh 0 39 rfl, der_zero, hWt]
        rfl
      · obtain ⟨j, hj⟩ : ∃ j, j + 1 + l = 39 := ⟨38 - l, by omega⟩
        have hle : phi 19 (j + 1) + phi 19 j ≤ phi 19 l := by
          have hj' : j ≤ 14 := by omega
          obtain rfl : l = 38 - j := by omega
          clear * - hj'
          interval_cases j <;> decide
        rw [hh _ l hj, htwo rfl j l hj (by omega) hle]
        have hj' : j ≤ 14 := by omega
        obtain rfl : l = 38 - j := by omega
        clear * - hj'
        interval_cases j <;> rfl
    · rw [hh _ l (Nat.sub_add_cancel h), hmid _ l (Nat.sub_add_cancel h) h1 h2]
      clear * - h1 h2
      interval_cases l <;> decide
  · rw [hh _ l (Nat.sub_add_cancel h), hlow _ l (Nat.sub_add_cancel h) h1]
    clear * - h1
    interval_cases l <;> rfl

/-- The successive differences of the four entries are `-1, 0, 1`. -/
theorem differences {h : ℕ → ℕ} {a c s : ℕ} (hc : 3 ≤ c) (ha : c ≤ a)
    (hh : ∀ i ≤ 3, h (a + i) = P (a + i) - P (a + i - c) + P (c - i) + s) :
    h (a + 1) + 1 = h a ∧ h (a + 2) = h (a + 1) ∧ h (a + 3) = h (a + 2) + 1 := by
  have step : ∀ i ≤ 2, h (a + i + 1) + (c - i + 1) = h (a + i) + c := by
    intro i hi
    have h1 := phi_add_P (d := c) (n := a + i) (by omega)
    have h2 := phi_add_P (d := c) (n := a + i + 1) (by omega)
    have h3 := phi_succ_right (d := c) (n := a + i) (by omega)
    have h4 := P_succ (c - (i + 1))
    rw [show c - (i + 1) + 1 = c - i by omega] at h4
    have h5 := hh i (by omega)
    have h6 : h (a + i + 1) = P (a + i + 1) - P (a + i + 1 - c) + P (c - (i + 1)) + s :=
      hh (i + 1) (by omega)
    omega
  have h0 : h (a + 1) + (c - 0 + 1) = h a + c := step 0 (by omega)
  have h1 : h (a + 2) + (c - 1 + 1) = h (a + 1) + c := step 1 (by omega)
  have h2 : h (a + 3) + (c - 2 + 1) = h (a + 2) + c := step 2 (by omega)
  omega

/-- The type is unbounded in the two families. -/
theorem type_bound {c t : ℕ} (ht : t ≤ c) :
    t ≤ P (3 * c) - P (2 * c) + 1 ∧ t ≤ P (2 * c + 1) - P (c + 1) + 1 := by
  have h1 := two_mul_P (3 * c)
  have h2 := two_mul_P (2 * c)
  have h3 := two_mul_P (2 * c + 1)
  have h4 := two_mul_P (c + 1)
  constructor
  · have : P (2 * c) + c ≤ P (3 * c) := by nlinarith
    omega
  · have : P (c + 1) + c ≤ P (2 * c + 1) := by nlinarith
    omega

/-- **Theorem 2.** Over every infinite field there are level algebras with non-unimodal Hilbert
functions of codimension three and every type `t ≥ 5`, of codimension four and every type `t ≥ 2`,
and of every codimension `r ≥ 5` and every type `t ≥ 1`. -/
theorem exists_not_unimodal (K : Type*) [Field K] [Infinite K] {r t : ℕ}
    (h : r = 3 ∧ 5 ≤ t ∨ r = 4 ∧ 2 ≤ t ∨ 5 ≤ r ∧ 1 ≤ t) :
    ∃ (I : Ideal (MvPolynomial (Fin r) K)) (e : ℕ), IsLevelAlgebra I e ∧
      hilbertFunction I 1 = r ∧ hilbertFunction I e = t ∧ ¬ Unimodal (hilbertFunction I) := by
  by_cases h3 : r = 3
  · subst h3
    obtain ⟨I, hI, h1, h2, h4⟩ := exists_codimension_three (K := K) (c := t + 21) (t := t)
      (by omega) (by omega) (type_bound (by omega)).1
    have h5 := differences (h := hilbertFunction I) (a := 2 * (t + 21)) (c := t + 21) (s := 0)
      (by omega) (by omega) fun i hi => by
        rw [h4 _ (by omega) (by omega),
          show 3 * (t + 21) - (2 * (t + 21) + i) = t + 21 - i by omega, add_zero]
    exact ⟨I, _, hI, h1, h2, not_unimodal (a := 2 * (t + 21)) (i := 2 * (t + 21) + 2)
      (j := 2 * (t + 21) + 3) (by omega) (by omega) (by omega) (by omega)⟩
  by_cases ht : t = 1
  · obtain ⟨s, rfl⟩ : ∃ s, r = 5 + s := ⟨r - 5, by omega⟩
    obtain ⟨I, hI, h1, h2, h7, h8, h9⟩ := exists_codimension_five (K := K) s
    exact ⟨I, 16, hI, h1, h2.trans ht.symm, not_unimodal (a := 7) (i := 8) (j := 9) le_rfl
      (by omega) (by rw [h7, h8]; omega) (by rw [h8, h9]; omega)⟩
  · obtain ⟨s, rfl⟩ : ∃ s, r = 4 + s := ⟨r - 4, by omega⟩
    obtain ⟨I, hI, h1, h2, -, h4⟩ := exists_codimension_four (K := K) (c := t + 19) (t := t)
      (by omega) (by omega) (type_bound (by omega)).2 s
    have h5 := differences (h := hilbertFunction I) (a := t + 19 + 1) (c := t + 19) (s := s)
      (by omega) (by omega) fun i hi => by
        rw [h4 _ (by omega) (by omega),
          show 2 * (t + 19) + 1 - (t + 19 + 1 + i) = t + 19 - i by omega]
    exact ⟨I, _, hI, h1, h2, not_unimodal (a := t + 19 + 1) (i := t + 19 + 1 + 2)
      (j := t + 19 + 1 + 3) (by omega) (by omega) (by omega) (by omega)⟩

end ZanelloLevelUnimodality
