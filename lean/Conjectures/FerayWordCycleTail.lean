import Conjectures.FerayWordCycleFixedSubsets
import Conjectures.FerayWordSubsetOrbits
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Probability.Distributions.Uniform

/-! The exponential cycle moment and exceptional-set estimate used in §3 of the proof of Féray's word conjecture. -/

namespace FerayConjugatePowerWord.Cycles

open scoped Pointwise

/-- Permutations weighted by two to the number of cycles have total weight (n + 1) n!. -/
theorem cycleMoment (n : ℕ) :
    ∑ g : Equiv.Perm (Fin n), 2 ^ cycleCount g = (n + 1) * n.factorial := by
  classical
  let _ (g : Equiv.Perm (Fin n)) : Fintype (MulAction.fixedBy (Set (Fin n)) g) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Set (Fin n))) := Fintype.ofFinite _
  calc
    _ = ∑ g : Equiv.Perm (Fin n), Fintype.card (MulAction.fixedBy (Set (Fin n)) g) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← Nat.card_eq_fintype_card, card_fixedSubsets]
    _ = _ := by
      rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, ← Nat.card_eq_fintype_card,
        card_subsetOrbits, Fintype.card_perm, Fintype.card_fin]

/-- Finite Markov bound, before dividing by the size of the symmetric group. -/
theorem exceptional_count_le (n : ℕ) :
    n ^ 4 * (Finset.univ.filter fun g : Equiv.Perm (Fin n) => n ^ 4 < 2 ^ cycleCount g).card ≤
      (n + 1) * n.factorial := by
  classical
  let s := Finset.univ.filter fun g : Equiv.Perm (Fin n) => n ^ 4 < 2 ^ cycleCount g
  calc
    n ^ 4 * s.card = ∑ _g ∈ s, n ^ 4 := by simp [Nat.mul_comm]
    _ ≤ ∑ g ∈ s, 2 ^ cycleCount g := Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2.le
    _ ≤ ∑ g : Equiv.Perm (Fin n), 2 ^ cycleCount g := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := cycleMoment n

private theorem logCutoff_iff {n : ℕ} (hn : 0 < n) (c : ℕ) :
    4 * Real.logb 2 n < (c : ℝ) ↔ n ^ 4 < 2 ^ c := by
  have h := Real.logb_lt_logb_iff (b := 2) (x := (n : ℝ) ^ 4) (y := (2 : ℝ) ^ c)
    (by norm_num) (by positivity) (by positivity)
  rw [Real.logb_pow, Real.logb_pow] at h
  norm_num at h
  exact_mod_cast h

open MeasureTheory in
/-- A uniform permutation has more than 4 log₂ n cycles with probability at most (n + 1)/n⁴. -/
theorem uniform_cycle_tail {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin n)))).real
      {g | 4 * Real.logb 2 n < (cycleCount g : ℝ)} ≤ ((n : ℝ) + 1) / (n : ℝ) ^ 4 := by
  classical
  have hfilter : (Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
      4 * Real.logb 2 n < (cycleCount g : ℝ)) =
      (Finset.univ.filter fun g : Equiv.Perm (Fin n) => n ^ 4 < 2 ^ cycleCount g) :=
    Finset.filter_congr fun g _ => logCutoff_iff hn (cycleCount g)
  rw [measureReal_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq, hfilter, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_natCast]
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n) (by positivity)).mpr
  rw [mul_comm _ ((n : ℝ) ^ 4)]
  exact_mod_cast exceptional_count_le n

end FerayConjugatePowerWord.Cycles
