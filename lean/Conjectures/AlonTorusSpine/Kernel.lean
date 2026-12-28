import Conjectures.AlonTorusSpine.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The smoothing kernel

`geo` is the probability measure on `ℤ` that gives `n` the mass `(1/5)(2/3)^|n|`, and `kernel d` is
its `d`-fold product, the distribution `K` of Step 3 with `w = 2/3`. The facts used later are that a
unit step changes the mass of a point by a factor of at most `3/2` (`kernel_shift_le`) and that the
mean of `|z i|` is `12/5` (`lintegral_natAbs_kernel`).
-/

namespace AlonTorusSpine

open MeasureTheory
open scoped ENNReal

/-- The mass `(1/5)(2/3)^|n|` of `n`. -/
noncomputable def geoMass (n : ℤ) : ℝ := 1 / 5 * (2 / 3) ^ n.natAbs

theorem geoMass_nonneg (n : ℤ) : 0 ≤ geoMass n := by unfold geoMass; positivity

theorem hasSum_geoMass : HasSum geoMass 1 := by
  have h := hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h1 : HasSum (fun n : ℕ => geoMass n) (3 / 5) := by
    convert h.mul_left (1 / 5) using 1
    · ext n; simp only [geoMass, Int.natAbs_natCast]
    · norm_num
  have h2 : HasSum (fun n : ℕ => geoMass (-(n + 1 : ℤ))) (2 / 5) := by
    convert h.mul_left (1 / 5 * (2 / 3)) using 1
    · ext n
      rw [geoMass, show (-(n + 1 : ℤ)).natAbs = n + 1 by omega, pow_succ]; ring
    · norm_num
  convert h1.of_nat_of_neg_add_one h2 using 1; norm_num

theorem hasSum_geoMass_mul : HasSum (fun n : ℤ => geoMass n * n.natAbs) (12 / 5) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
  have h1 : HasSum (fun n : ℕ => geoMass n * (n : ℤ).natAbs) (6 / 5) := by
    convert h.mul_left (1 / 5) using 1
    · ext n; simp only [geoMass, Int.natAbs_natCast]; ring
    · norm_num
  have h2 : HasSum (fun n : ℕ => geoMass (-(n + 1 : ℤ)) * (-(n + 1 : ℤ)).natAbs) (6 / 5) := by
    have h' := (hasSum_nat_add_iff' 1).2 (h.mul_left (1 / 5))
    convert h' using 1
    · ext n
      rw [geoMass, show (-(n + 1 : ℤ)).natAbs = n + 1 by omega]; push_cast; ring
    · norm_num
  convert HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => geoMass n * n.natAbs) h1 h2 using 1
  norm_num

/-- The two-sided geometric distribution on `ℤ`. -/
noncomputable def geo : Measure ℤ :=
  Measure.count.withDensity fun n => ENNReal.ofReal (geoMass n)

theorem geo_singleton (n : ℤ) : geo {n} = ENNReal.ofReal (geoMass n) := by
  rw [geo, withDensity_apply _ (measurableSet_singleton n), lintegral_singleton,
    Measure.count_singleton, mul_one]

instance : IsProbabilityMeasure geo := ⟨by
  rw [geo, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg geoMass_nonneg hasSum_geoMass.summable,
    hasSum_geoMass.tsum_eq, ENNReal.ofReal_one]⟩

theorem lintegral_natAbs_geo : ∫⁻ n, (n.natAbs : ℝ≥0∞) ∂geo = ENNReal.ofReal (12 / 5) := by
  rw [geo, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
    (measurable_of_countable _), lintegral_count]
  simp only [Pi.mul_apply]
  rw [← hasSum_geoMass_mul.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (geoMass_nonneg n) (Nat.cast_nonneg _)) hasSum_geoMass_mul.summable]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul (geoMass_nonneg n), ENNReal.ofReal_natCast]

/-- The product distribution `K` on `ℤ^d`. -/
noncomputable def kernel (d : ℕ) : Measure (Fin d → ℤ) := Measure.pi fun _ => geo

instance (d : ℕ) : IsProbabilityMeasure (kernel d) := by unfold kernel; infer_instance

theorem kernel_singleton {d : ℕ} (z : Fin d → ℤ) :
    kernel d {z} = ENNReal.ofReal (∏ i, geoMass (z i)) := by
  rw [kernel, Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg fun i _ => geoMass_nonneg _]
  exact Finset.prod_congr rfl fun i _ => geo_singleton _

theorem lintegral_natAbs_kernel {d : ℕ} (i : Fin d) :
    ∫⁻ z, ((z i).natAbs : ℝ≥0∞) ∂kernel d = ENNReal.ofReal (12 / 5) := by
  rw [← lintegral_natAbs_geo]
  exact (measurePreserving_eval (fun _ : Fin d => geo) i).lintegral_comp
    (f := fun n : ℤ => (n.natAbs : ℝ≥0∞)) (measurable_of_countable _)

theorem geoMass_step {a b : ℤ} (h : b = a + 1 ∨ b = a - 1) : geoMass b ≤ 3 / 2 * geoMass a := by
  have h1 : a.natAbs ≤ b.natAbs + 1 := by omega
  have h2 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) h1
  rw [pow_succ] at h2
  unfold geoMass
  linarith

theorem kernel_singleton_step {d : ℕ} {x y : Fin d → ℤ} (h : (lattice d).Adj x y) :
    kernel d {y} ≤ ENNReal.ofReal (3 / 2) * kernel d {x} := by
  obtain ⟨i, h1, h2⟩ := lattice_adj.1 h
  rw [kernel_singleton, kernel_singleton, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => geoMass (x j)) (Finset.mem_univ i),
    Finset.prod_congr rfl fun j hj => by rw [h2 j (Finset.ne_of_mem_erase hj)], ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (geoMass_step h1)
    (Finset.prod_nonneg fun j _ => geoMass_nonneg _)

/-- Moving the base point by one step changes the mass seen from it by a factor of at most
`3/2`. -/
theorem kernel_shift_le {d : ℕ} {x y : Fin d → ℤ} (h : (lattice d).Adj x y)
    (D : Set (Fin d → ℤ)) :
    kernel d {z | y + z ∈ D} ≤ ENNReal.ofReal (3 / 2) * kernel d {z | x + z ∈ D} := by
  rw [← Measure.tsum_indicator_apply_singleton (kernel d) _ (Set.to_countable _).measurableSet,
    ← Measure.tsum_indicator_apply_singleton (kernel d) {z | x + z ∈ D}
      (Set.to_countable _).measurableSet, ← ENNReal.tsum_mul_left,
    ← (Equiv.addLeft (x - y)).tsum_eq]
  refine ENNReal.tsum_le_tsum fun z => ?_
  have h1 : y + (Equiv.addLeft (x - y)) z = x + z := by simp [← add_assoc]
  have h4 : (Equiv.addLeft (x - y)) z ∈ {z | y + z ∈ D} ↔ x + z ∈ D := by
    change y + (Equiv.addLeft (x - y)) z ∈ D ↔ _
    rw [h1]
  by_cases h3 : x + z ∈ D
  · rw [Set.indicator_of_mem (h4.2 h3), Set.indicator_of_mem (by exact h3)]
    refine kernel_singleton_step ?_
    have h2 := lattice_adj_add (z - y) h.symm
    simpa [Equiv.coe_addLeft, add_comm, sub_eq_add_neg, add_left_comm, add_assoc] using h2
  · rw [Set.indicator_of_notMem (fun h => h3 (h4.1 h))]
    exact zero_le

end AlonTorusSpine
