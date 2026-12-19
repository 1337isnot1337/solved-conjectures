module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraPlaneFlat.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraPlanePatch

/-!
Section 4.1. A uniform bound for the ordered sum count, with one sign string
governing both possible integer sums of indices and every planar target.
-/

@[expose] public section

open Finset Real

namespace Erdos66.Plane

variable {m h : ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {u : Fin m → F} {z : Fin m × Fin m → F} {t₀ : F}

omit [DecidableEq F] [Fintype F] in
theorem slope_sum (hs : ∀ i, u i = t₀ + i.val) {q : Fin m × Fin m}
    (hq : q ∈ indexPairs m h) : u q.1 + u q.2 = t₀ + t₀ + h := by
  rw [hs, hs, ← mem_indexPairs.mp hq, Nat.cast_add]
  ring

private theorem char_abs (x : F) : |(quadraticChar F x : ℝ)| ≤ 1 := by
  by_cases e : x = 0
  · simp [e]
  rcases quadraticChar_dichotomy e with h | h <;> simp [h]

theorem complete_index_error (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m)) (h : ℕ) (n : F × F) :
    |((reps (indexPairs m h) (complete u) (complete u) n).card : ℝ) -
      (indexPairs m h).card| ≤ 1 + 4 * √((m : ℝ) * log m) := by
  obtain ⟨a, b⟩ := n
  rcases (indexPairs m h).eq_empty_or_nonempty with he | ⟨q, hq⟩
  · rw [complete_reps_card, he, sum_empty, card_empty, Nat.cast_zero, sub_zero, abs_zero]
    positivity
  have hn : t₀ + t₀ + (h : F) ≠ 0 := by
    rw [← slope_sum hs hq]
    exact hH _ _
  have hc : ((reps (indexPairs m h) (complete u) (complete u) (a, b)).card : ℤ) =
      ((indexPairs m h).card : ℤ) + (∑ q ∈ indexPairs m h,
        quadraticChar F (u q.1) * quadraticChar F (u q.2)) *
        quadraticChar F ((t₀ + t₀ + h) * b - a ^ 2) := by
    rw [complete_reps_card, Nat.cast_sum]
    exact parabola_fixed_sum hF (indexPairs m h) (fun q ↦ u q.1) (fun q ↦ u q.2) hn
      (fun _ hr ↦ ⟨hu _, hu _, slope_sum hs hr⟩) a b
  have hc' := congrArg (Int.cast (R := ℝ)) hc
  rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, Int.cast_mul] at hc'
  rw [hc', add_sub_cancel_left, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (char_abs _)).trans (bal h)

theorem index_disjoint (hh : h < m) :
    Disjoint (indexPairs m h) (indexPairs m (h + m)) := by
  apply disjoint_left.mpr
  intro q hq he
  rw [mem_indexPairs] at hq he
  omega

theorem split_reps {A B : Fin m → Finset (F × F)} (hh : h < m) (n : F × F) :
    (reps (residues m h) A B n).card =
      (reps (indexPairs m h) A B n).card + (reps (indexPairs m (h + m)) A B n).card := by
  have hs : reps (residues m h) A B n =
      reps (indexPairs m h) A B n ∪ reps (indexPairs m (h + m)) A B n := by
    ext w
    simp only [mem_reps, residues, mem_union, or_and_right]
  rw [hs, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hw hv ↦ disjoint_left.mp (index_disjoint hh)
    (mem_reps.mp hw).1 (mem_reps.mp hv).1

theorem complete_residue_error (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m)) (hh : h < m) (n : F × F) :
    |((reps (residues m h) (complete u) (complete u) n).card : ℝ) - m| ≤
      2 + 8 * √((m : ℝ) * log m) := by
  have hsum : (indexPairs m h).card + (indexPairs m (h + m)).card = m :=
    (card_union_of_disjoint (index_disjoint hh)).symm.trans (residues_card hh)
  have hc := congrArg (Nat.cast (R := ℝ)) hsum
  rw [Nat.cast_add] at hc
  rw [split_reps hh, Nat.cast_add]
  obtain ⟨h₁, h₂⟩ := abs_le.mp (complete_index_error hF hs hu hH bal h n)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (complete_index_error hF hs hu hH bal (h + m) n)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The uniform planar count, with explicit constants and the patch at zero. -/
theorem planar_bound (hF : ringChar F ≠ 2) (hs : ∀ i, u i = t₀ + i.val)
    (hu : ∀ i, u i ≠ 0) (hH : ∀ i j, u i + u j ≠ 0) (hinj : Function.Injective u)
    (good : Patch.Good (fun i ↦ (u i)⁻¹) z)
    (bal : ∀ j : ℕ, |((∑ q ∈ indexPairs m j,
      quadraticChar F (u q.1) * quadraticChar F (u q.2) : ℤ) : ℝ)| ≤
        1 + 4 * √((m : ℝ) * log m)) (hh : h < m) (n : F × F) :
    |((reps (residues m h) (support u z) (support u z) n).card : ℝ) - m| ≤
      14 + 8 * √((m : ℝ) * log m) := by
  by_cases hn : n = 0
  · subst n
    rw [support_zero_card good hu hH]
    have hc := card_filter_add_card_filter_not (s := residues m h) (fun q ↦ q.1 = q.2)
    rw [residues_card hh] at hc
    have he := congrArg (Nat.cast (R := ℝ)) hc
    rw [Nat.cast_add] at he
    have hd : (((residues m h).filter fun q ↦ q.1 = q.2).card : ℝ) ≤ 2 := by
      exact_mod_cast residues_diagonal m h
    have hpos : (0 : ℝ) ≤ ((residues m h).filter fun q ↦ q.1 = q.2).card :=
      Nat.cast_nonneg _
    have hrt := sqrt_nonneg ((m : ℝ) * log m)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hupp : ((reps (residues m h) (support u z) (support u z) n).card : ℝ) ≤
        (reps (residues m h) (complete u) (complete u) n).card + (10 : ℝ) := by
      exact_mod_cast support_nonzero_upper good h hn
    have hlow : ((reps (residues m h) (complete u) (complete u) n).card : ℝ) ≤
        (reps (residues m h) (support u z) (support u z) n).card + (2 : ℝ) := by
      exact_mod_cast support_nonzero_lower hinj z h hn
    obtain ⟨hl, hr⟩ := abs_le.mp (complete_residue_error hF hs hu hH bal hh n)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos66.Plane
