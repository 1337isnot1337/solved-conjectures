import SuffixSmallerDefs

/-! # Comparing the smaller-set rate with the earlier suffix bound -/

namespace Stars.Smaller

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {m g : ℕ} {δ β : R}

/-- The rate dominates the previous suffix estimate for every gap. -/
theorem rate_dominates (hg : 1 ≤ g) (hm : g < m) (hd : 0 ≤ δ) (hb : δ ≤ β) :
    min ((m : R) * δ) (δ + ((m : R) - 1) * ((β - δ) / g)) ≤ rate m g δ β := by
  let ρ := min δ ((β - δ) / g)
  have gp : 1 ≤ (g : R) := by exact_mod_cast hg
  have pos : 0 < (g : R) := by positivity
  have lo : 0 ≤ ρ := le_min hd (div_nonneg (sub_nonneg.mpr hb) pos.le)
  have hi : ρ ≤ δ := min_le_left _ _
  have step := (le_div_iff₀ pos).mp (show ρ ≤ (β - δ) / g from min_le_right _ _)
  have one : ρ ≤ β - δ := by linarith only [step, mul_le_mul_of_nonneg_left gp lo]
  have two : 2 * ρ ≤ β := by linarith only [one, hi]
  have many := mul_le_mul_of_nonneg_left two pos.le
  apply le_trans (b := δ + ((m : R) - 1) * ρ)
  · rcases min_choice δ ((β - δ) / g) with h | h
    · rw [show ρ = δ from h]
      exact (min_le_left _ _).trans (le_of_eq (by ring))
    · rw [show ρ = _ from h]
      exact min_le_right _ _
  unfold rate
  split
  · linarith only [one, many]
  next short =>
    rcases min_choice (g + 1) (m - g) with h | h
    · rw [h, Nat.cast_add, Nat.cast_one]
      have cap : (m : R) ≤ 3 * g + 1 := by exact_mod_cast (show m ≤ 3 * g + 1 by omega)
      linarith only [step, many, mul_le_mul_of_nonneg_right cap lo]
    · rw [h, Nat.cast_sub hm.le]
      have cp : (g : R) + 1 ≤ m := by exact_mod_cast hm
      linarith only [step, mul_nonneg (sub_nonneg.mpr cp) (sub_nonneg.mpr (hi.trans hb))]

/-- The later complete suffix is always a ceiling for one step. -/
theorem rate_le (_hg : 1 ≤ g) (hm : g < m) (hd : 0 ≤ δ) (hb : δ ≤ β) :
    rate m g δ β ≤ ((m - g : ℕ) : R) * β := by
  have bp := hd.trans hb
  unfold rate
  split
  next long =>
    rw [Nat.cast_sub hm.le]
    have nonneg : 0 ≤ (m : R) - 2 * g - 2 := by
      have le : 2 * (g : R) + 2 ≤ m := by exact_mod_cast (show 2 * g + 2 ≤ m by omega)
      linarith only [le]
    have le : min δ ((β - δ) / g) ≤ β := (min_le_left _ _).trans hb
    linarith only [mul_le_mul_of_nonneg_left le nonneg, bp]
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) bp

end Stars.Smaller
