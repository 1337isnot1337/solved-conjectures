import Conjectures.ABSSLabelPolylog

/-! The label argument works uniformly in the number of groups, in their base scale B and in the permitted final survival range. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

open Real Filter

theorem budget : ∀ᶠ d : ℝ in atTop, ∀ B p : ℝ,
    d^(1.45:ℝ) ≤ B → B ≤ d^6 → d^(-0.01:ℝ)/2 ≤ p → p ≤ d^(-0.01:ℝ) →
    Budget B d (2*(((10:ℝ)^12)⁻¹*log d/d)*B) p (d^(0.0001:ℝ))
      (⌊d^(0.005:ℝ)⌋₊:ℝ) 1600 := by
  filter_upwards [growth] with d control
  obtain ⟨hd,big,logarithm⟩ := control
  intro B p lo hi low high
  have one : 1 ≤ d := by linarith
  have dp : 0 < d := by linarith
  have hB := (one_le_rpow one (by norm_num : (0:ℝ) ≤ 1.45)).trans lo
  have hp : 0 < p := lt_of_lt_of_le (by positivity) low
  have hK := one_le_rpow one (by norm_num : (0:ℝ) ≤ 0.0001)
  obtain ⟨bp,small,large⟩ := size_range dp big
  have Bp : 0 < B := by linarith
  exact ⟨bp,Bp,hp,hK,by norm_num,short_size hd lo low small,
    mean_bound dp bp (zero_lt_one.trans_le hK) Bp (small_product one hp high small logarithm),
    numeric_bound hd hB hi (threshold one large logarithm)⟩

end
end ABSS.Label
