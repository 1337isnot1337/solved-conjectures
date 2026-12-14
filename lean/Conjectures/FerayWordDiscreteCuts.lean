import Conjectures.FerayWordCycleProfile
import Conjectures.FerayWordGridLimit

/-! One step of the discrete sampling rule for Féray's ranked-cycle limit.
The rounding rule gives exactly equal mass to every possible first length. -/

namespace FerayConjugatePowerWord.Mixture

open MeasureTheory
open scoped Classical
noncomputable section

/-- Size histogram of a discrete sample. Zero parts add nothing. -/
def cutProfile (N : ℕ) (u : ℕ → ℝ) : ℕ → ℕ :=
  ∑ i ∈ Finset.range N, oneCycle (cyclePart N u i)

private theorem tail_remaining (N : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    remainingLetters N u (k + 1) =
      remainingLetters (N - cutSize N (u 0)) (fun i => u (i+1)) k := by
  induction k with
  | zero => simp [remainingLetters]
  | succ k ih =>
    rw [remainingLetters, ih]
    rfl

theorem cutProfile_succ (n : ℕ) (u : ℕ → ℝ) (k : Fin (n+1))
    (h : cutSize (n+1) (u 0) = k.val + 1) :
    cutProfile (n+1) u = oneCycle (k.val+1) + cutProfile (n-k.val) (fun i => u (i+1)) := by
  have ht (i : ℕ) : cyclePart (n+1) u (i+1) = cyclePart (n-k.val) (fun j => u (j+1)) i := by
    simp only [cyclePart, tail_remaining, h, Nat.succ_sub_succ_eq_sub]
  have h0 : cyclePart (n+1) u 0 = k.val + 1 := h
  unfold cutProfile
  rw [Finset.sum_range_succ', h0, add_comm]
  simp_rw [ht]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.sub_le n k.val))
  intro i _ hi
  rw [cyclePart_zero (not_lt.mp (mt Finset.mem_range.mpr hi))]
  funext t
  simp [oneCycle]

/-- Event specifying the integer selected by a single coordinate. -/
def cutBin (n : ℕ) (k : Fin (n+1)) : Set ℝ := {x | cutSize (n+1) x = k.val+1}

theorem measurableSet_cutBin (n : ℕ) (k : Fin (n+1)) : MeasurableSet (cutBin n k) :=
  (measurable_cutSize (measurable_const (a := n+1)) measurable_id)
    (measurableSet_singleton (k.val+1))

theorem exists_cutBin (n : ℕ) (x : ℝ) : ∃ k : Fin (n+1), x ∈ cutBin n k := by
  have hm : cutSize (n+1) x ≤ n+1 := min_le_left _ _
  have hp : 0 < cutSize (n+1) x := lt_min (by omega) (by omega)
  exact ⟨⟨cutSize (n+1) x - 1, by omega⟩, (Nat.sub_add_cancel hp).symm⟩

private theorem cutBin_inter (n : ℕ) (k : Fin (n+1)) :
    cutBin n k ∩ Set.Ico 0 1 =
      Set.Ico ((k.val : ℝ) / (n+1)) ((k.val + 1 : ℝ) / (n+1)) := by
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hk : (k.val : ℝ) + 1 ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
  ext x
  rw [← Nat.cast_succ (R := ℝ) n, Set.mem_Ico, div_le_iff₀ hn, lt_div_iff₀ hn]
  have he (hx : x ∈ Set.Ico (0 : ℝ) 1) :
      x ∈ cutBin n k ↔ (k.val : ℝ) ≤ x * ((n+1 : ℕ) : ℝ) ∧
        x * ((n+1 : ℕ) : ℝ) < k.val + 1 := by
    have hp := mul_nonneg hx.1 hn.le
    have hl : ⌊x * ((n+1 : ℕ) : ℝ)⌋₊ < n+1 :=
      (Nat.floor_lt hp).mpr (mul_lt_of_lt_one_left hn hx.2)
    change min (n+1) (⌊x * ((n+1 : ℕ) : ℝ)⌋₊ + 1) = k.val+1 ↔ _
    rw [min_eq_right hl, Nat.succ.injEq, Nat.floor_eq_iff hp]
  refine ⟨fun h => (he h.2).mp h.1, fun h => ?_⟩
  have hx : x ∈ Set.Ico (0 : ℝ) 1 := by
    constructor
    · exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h.1) hn
    · exact (mul_lt_mul_iff_left₀ hn).mp (by simpa using h.2.trans_le hk)
  exact ⟨(he hx).mpr h, hx⟩

theorem cutBin_mass (n : ℕ) (k : Fin (n+1)) :
    unitUniform.real (cutBin n k) = 1 / ((n : ℝ)+1) := by
  rw [measureReal_def, unitUniform, ← restrict_Ico_eq_restrict_Icc,
    Measure.restrict_apply (measurableSet_cutBin n k), cutBin_inter, Real.volume_Ico,
    ← sub_div, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]

end
end FerayConjugatePowerWord.Mixture
