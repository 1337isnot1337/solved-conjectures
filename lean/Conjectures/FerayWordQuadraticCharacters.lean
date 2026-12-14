import Conjectures.FerayWordSignedCharacters

/-! Detect the two quadratic terms of Féray's finite residual, and both
of their sign twists, as actual irreducible characters. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- The first polynomial is the invariant unordered pair count minus
the fixed points. The second is the ordered count minus the unordered
count and the centered fixed-point count. -/
theorem quadraticValue_weights (b : Bool) (π : S n) :
    quadraticValue (b,false) π =
      if b then pairWeight false π - pairWeight true π / 2 - fixedExcess π
      else pairWeight true π / 2 - fixedExcess π - 1 := by
  rw [quadraticValue_pair]
  cases b <;> simp [pairPolynomial, pairWeight, fixedExcess] <;> ring

theorem quadraticValue_integral (hn : 2 ≤ n) (b : Bool) (V : FDRep ℂ (S n)) :
    ∃ k : ℤ, (∑ π : S n, (quadraticValue (b,false) π : ℂ) * V.character π) =
      (Fintype.card (S n) : ℂ) * k := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have h : x ≠ y := by simp [x, y]
  obtain ⟨a, ha⟩ := fixedExcess_integral (by omega) V
  obtain ⟨c, hc⟩ := integral_trace V
  have ht := pairWeight_trace V true h
  have hf := pairWeight_trace V false h
  cases b
  · refine ⟨(pairMultiplicity V true x y : ℤ) - a - c, ?_⟩
    have he (π : S n) : (quadraticValue (false,false) π : ℂ) * V.character π =
        ((pairWeight true π : ℂ) * V.character π) / 2 -
          (fixedExcess π : ℂ) * V.character π - V.character π := by
      rw [quadraticValue_weights]
      simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ht, ha, hc]
    simp only [↓reduceIte, Int.cast_sub, Int.cast_natCast]
    ring
  · refine ⟨(pairMultiplicity V false x y : ℤ) - pairMultiplicity V true x y - a, ?_⟩
    have he (π : S n) : (quadraticValue (true,false) π : ℂ) * V.character π =
        (pairWeight false π : ℂ) * V.character π -
          ((pairWeight true π : ℂ) * V.character π) / 2 -
          (fixedExcess π : ℂ) * V.character π := by
      rw [quadraticValue_weights]
      simp only [↓reduceIte]
      push_cast
      ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ht, hf, ha]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_natCast]
    ring

private theorem pair_bin_conj (k : ℕ) (t π : S n) :
    cycleProfile (t * π * t⁻¹) k = cycleProfile π k := by
  unfold cycleProfile
  apply Fintype.sum_equiv t.symm
  intro i
  simpa only [Equiv.apply_symm_apply] using
    congrArg (fun a : ℕ => if a = k then 1 else 0 : ℕ → ℕ)
      (cycleLength_conjugate π t (t.symm i))

theorem repr_quadraticValue (hn : 6 ≤ n) (b : Bool × Bool) :
    ∃ i : IrredChar (S n), ∀ π : S n, (quadraticValue b π : ℂ) = i.val π := by
  have hc (t π : S n) : quadraticValue (b.1,false) (t * π * t⁻¹) =
      quadraticValue (b.1,false) π := by
    simp only [quadraticValue_pair, pair_bin_conj, Bool.false_eq_true, ↓reduceIte]
  have hp : 0 < quadraticValue (b.1,false) (1 : S n) :=
    lt_of_lt_of_le (by have hn' : 0 < n := by omega
                       positivity) (quadraticValue_degree hn _)
  obtain ⟨i, hi⟩ := repr_twisted_unit b.2 _ hc (quadraticValue_norm_sq (by omega) _) hp
    (quadraticValue_integral (by omega) _)
  refine ⟨i, fun π => ?_⟩
  rw [← hi]
  simp [quadraticValue_pair, signFactor]


end
end FerayConjugatePowerWord.Mixture
