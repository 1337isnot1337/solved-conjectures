import Conjectures.GrekosOrderGrowth
import Mathlib.Analysis.SpecificLimits.Basic

/-! Pass from the finite bounds on Grekos's supremum to the limit
of the ratio. The upper bound ensures that the conversion from
extended naturals to naturals loses no information for h ≥ 3. -/

namespace GrekosOrderGrowth
open Filter
open scoped Topology
noncomputable section

theorem real_bounds {h : ℕ} (hh : 3 ≤ h)
    (b : ((2*h-2 : ℕ) : ℕ∞) ≤ S h ∧ S h ≤ ((2*h-1 : ℕ) : ℕ∞)) :
    S h ≠ ⊤ ∧ 2*(h:ℝ) ≤ (S h).toNat+2 ∧ ((S h).toNat:ℝ) + 1 ≤ 2*h := by
  have ne := (b.2.trans_lt (ENat.natCast_lt_top _)).ne
  have lo := ENat.toNat_le_toNat b.1 ne
  rw [ENat.toNat_natCast] at lo
  have up := ENat.toNat_le_of_le_natCast b.2
  exact ⟨ne,by exact_mod_cast (show 2*h ≤ (S h).toNat+2 by omega),
    by exact_mod_cast (show (S h).toNat+1 ≤ 2*h by omega)⟩

theorem ratio_of_bounds (b : ∀ h : ℕ, 3 ≤ h →
    ((2*h-2 : ℕ) : ℕ∞) ≤ S h ∧ S h ≤ ((2*h-1 : ℕ) : ℕ∞)) :
    Tendsto (fun h : ℕ => ((S h).toNat : ℝ)/h) atTop (𝓝 2) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop n] with h hh h'
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have e := (div_lt_iff₀ he).mp (hn.trans_le (Nat.cast_le.mpr h'))
  obtain ⟨_,lo,up⟩ := real_bounds hh (b h hh)
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hp]
    linarith only [lo,e]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hp]
  linarith only [up,e]
end
end GrekosOrderGrowth
