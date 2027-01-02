import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Erdős–Graham problem 312: mass, gap and subsums

Basic definitions for `results/erdos-312-unit-fractions`.
-/

namespace Erdos312UnitFractions

open Real

/-- The reciprocal mass `M(A) = ∑_{n ∈ A} 1/n` of a finite multiset of naturals. -/
noncomputable def mass (A : Multiset ℕ) : ℝ := (A.map fun n : ℕ => ((n : ℝ))⁻¹).sum

/-- The finite set of subsums `M(S)` with `S ≤ A` (submultisets respect multiplicities)
and `M(S) ≤ 1`. -/
noncomputable def admissibleSums (A : Multiset ℕ) : Finset ℝ :=
  ((A.powerset.map mass).toFinset).filter (· ≤ 1)

@[simp] lemma mass_zero : mass 0 = 0 := by simp [mass]

@[simp] lemma mass_add (A B : Multiset ℕ) : mass (A + B) = mass A + mass B := by
  simp [mass]

@[simp] lemma mass_cons (a : ℕ) (A : Multiset ℕ) : mass (a ::ₘ A) = (a : ℝ)⁻¹ + mass A := by
  simp [mass]

@[simp] lemma mass_singleton (a : ℕ) : mass {a} = (a : ℝ)⁻¹ := by simp [mass]

@[simp] lemma mass_replicate (k a : ℕ) : mass (Multiset.replicate k a) = k * (a : ℝ)⁻¹ := by
  simp [mass]

lemma mass_nonneg (A : Multiset ℕ) : 0 ≤ mass A :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hx
    positivity

lemma mass_mono {S A : Multiset ℕ} (h : S ≤ A) : mass S ≤ mass A := by
  obtain ⟨T, rfl⟩ := Multiset.le_iff_exists_add.1 h
  simp [mass_nonneg]

lemma zero_mem_admissibleSums (A : Multiset ℕ) : (0 : ℝ) ∈ admissibleSums A := by
  simp only [admissibleSums, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_map,
    Multiset.mem_powerset]
  exact ⟨⟨0, Multiset.zero_le _, mass_zero⟩, zero_le_one⟩

lemma mem_admissibleSums {A : Multiset ℕ} {m : ℝ} :
    m ∈ admissibleSums A ↔ (∃ S ≤ A, mass S = m) ∧ m ≤ 1 := by
  simp [admissibleSums]

/-- The largest subsum not exceeding `1`. -/
noncomputable def best (A : Multiset ℕ) : ℝ :=
  (admissibleSums A).max' ⟨0, zero_mem_admissibleSums A⟩

/-- The gap `Δ(A) = 1 - max {M(S) : S ≤ A, M(S) ≤ 1}`. -/
noncomputable def gap (A : Multiset ℕ) : ℝ := 1 - best A

lemma le_best {A S : Multiset ℕ} (hS : S ≤ A) (h1 : mass S ≤ 1) : mass S ≤ best A :=
  Finset.le_max' _ _ (mem_admissibleSums.2 ⟨⟨S, hS, rfl⟩, h1⟩)

lemma best_attained (A : Multiset ℕ) : ∃ S ≤ A, mass S = best A ∧ best A ≤ 1 := by
  have h : best A ∈ admissibleSums A :=
    Finset.max'_mem (admissibleSums A) ⟨0, zero_mem_admissibleSums A⟩
  rw [mem_admissibleSums] at h
  rcases h with ⟨hex, h1⟩
  rcases hex with ⟨S, hS, hm⟩
  exact ⟨S, hS, hm, h1⟩

lemma best_nonneg (A : Multiset ℕ) : 0 ≤ best A :=
  Finset.le_max' _ _ (zero_mem_admissibleSums A)

lemma best_le_one (A : Multiset ℕ) : best A ≤ 1 := by
  obtain ⟨_, _, _, h⟩ := best_attained A
  exact h

lemma gap_nonneg (A : Multiset ℕ) : 0 ≤ gap A := by
  unfold gap; linarith [best_le_one A]

lemma gap_le_one (A : Multiset ℕ) : gap A ≤ 1 := by
  unfold gap; linarith [best_nonneg A]

/-- Subsums that lift: if every subsum of `B` is a subsum of `A`, then `Δ(A) ≤ Δ(B)`. -/
lemma gap_le_of_lift {A B : Multiset ℕ} (h : ∀ S ≤ B, ∃ S' ≤ A, mass S' = mass S) :
    gap A ≤ gap B := by
  obtain ⟨S, hS, hm, h1⟩ := best_attained B
  obtain ⟨S', hS', hm'⟩ := h S hS
  have := le_best hS' (by rw [hm', hm]; exact h1)
  unfold gap; linarith

lemma gap_anti {A B : Multiset ℕ} (h : B ≤ A) : gap A ≤ gap B :=
  gap_le_of_lift fun S hS => ⟨S, hS.trans h, rfl⟩

/-- A subsum lying strictly above `1 - Δ(A)` exceeds `1`. -/
lemma not_mem_gap {A S : Multiset ℕ} (hS : S ≤ A) (hlo : 1 - gap A < mass S) :
    1 < mass S := by
  by_contra h
  have := le_best hS (not_lt.1 h)
  unfold gap at hlo; linarith

/-- If `1 ∈ A` then `Δ(A) = 0`. -/
lemma gap_eq_zero_of_one_mem {A : Multiset ℕ} (h : 1 ∈ A) : gap A = 0 := by
  have := le_best (Multiset.singleton_le.2 h) (by simp)
  have h2 := best_le_one A
  simp at this
  unfold gap; linarith

/-- Small thresholds (source screen): if `M(A) ≤ 1`, taking every term gives
`Δ(A) ≤ 1 - M(A)`. -/
theorem gap_le_one_sub_mass {A : Multiset ℕ} (h : mass A ≤ 1) : gap A ≤ 1 - mass A := by
  have := le_best (le_refl A) h
  unfold gap; linarith

/-- Auxiliary: with no denominator `1` (and no `0`), mass at least `1/2` gives a subsum
in `[1/2, 1]`. -/
lemma exists_subsum_half (A : Multiset ℕ) (hA : ∀ n ∈ A, 2 ≤ n) (hm : 1 / 2 ≤ mass A) :
    ∃ S ≤ A, 1 / 2 ≤ mass S ∧ mass S ≤ 1 := by
  induction A using Multiset.induction_on with
  | empty => simp at hm; linarith
  | cons a B ih =>
    have ha : 2 ≤ a := hA a (Multiset.mem_cons_self a B)
    by_cases hB : 1 / 2 ≤ mass B
    · obtain ⟨S, hS, h1, h2⟩ := ih (fun n hn => hA n (Multiset.mem_cons_of_mem hn)) hB
      exact ⟨S, hS.trans (Multiset.le_cons_self B a), h1, h2⟩
    · refine ⟨a ::ₘ B, le_refl _, hm, ?_⟩
      have : ((a : ℝ))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ≤ a := by exact_mod_cast ha
        linarith
      rw [mass_cons]; linarith

/-- Bounded thresholds: if `M(A) > 1` and all denominators are positive, then
`Δ(A) ≤ 1/2` (take the first partial sum reaching `1/2`; a denominator `1` gives gap `0`). -/
theorem gap_le_half {A : Multiset ℕ} (hA : ∀ n ∈ A, 0 < n) (hm : 1 < mass A) :
    gap A ≤ 1 / 2 := by
  by_cases h1 : 1 ∈ A
  · rw [gap_eq_zero_of_one_mem h1]; norm_num
  · have h2 : ∀ n ∈ A, 2 ≤ n := fun n hn => by
      have := hA n hn
      rcases Nat.lt_or_ge n 2 with h | h
      · obtain rfl : n = 1 := by omega
        exact absurd hn h1
      · exact h
    obtain ⟨S, hS, h3, h4⟩ := exists_subsum_half A h2 (by linarith)
    have := le_best hS h4
    unfold gap; linarith

end Erdos312UnitFractions
