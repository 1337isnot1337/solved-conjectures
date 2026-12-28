import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Level sets of a function on a finite set

The averaging step used twice in the development: some level `t` in `[a, b)` is at least as good as
the average over all levels.
-/

namespace AlonTorusSpine

open MeasureTheory Finset

/-- For functions `u, M` on a finite set `F`, some `t ∈ [a, b)` satisfies
`(b - a) (#{u ≤ t < M} - c #{t < u}) ≤ ∑ |[a, b) ∩ [u, M)| - c ∑ |[a, b) ∩ (-∞, u)|`. -/
theorem exists_level {ι : Type*} (F : Finset ι) (u M : ι → ℝ) {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∃ t ∈ Set.Ico a b, (b - a) * ((#(F.filter fun x => u x ≤ t ∧ t < M x) : ℝ)
        - c * #(F.filter fun x => t < u x))
      ≤ ∑ x ∈ F, max (min b (M x) - max a (u x)) 0 - c * ∑ x ∈ F, max (min b (u x) - a) 0 := by
  classical
  let f : ℝ → ℝ := fun t => ∑ x ∈ F, (Set.Ico (u x) (M x)).indicator (fun _ => (1 : ℝ)) t
      - c * ∑ x ∈ F, (Set.Iio (u x)).indicator (fun _ => (1 : ℝ)) t
  have hfin : volume (Set.Ico a b) ≠ ⊤ := by simp
  have hint : ∀ s : Set ℝ, MeasurableSet s →
      IntegrableOn (s.indicator fun _ => (1 : ℝ)) (Set.Ico a b) := fun s hs =>
    (integrableOn_const (C := (1 : ℝ)) hfin).indicator hs
  have hval : ∀ s : Set ℝ, MeasurableSet s →
      ∫ t in Set.Ico a b, s.indicator (fun _ => (1 : ℝ)) t = volume.real (Set.Ico a b ∩ s) := by
    intro s hs
    rw [setIntegral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  have hf1 : IntegrableOn (fun t => ∑ x ∈ F,
      (Set.Ico (u x) (M x)).indicator (fun _ => (1 : ℝ)) t) (Set.Ico a b) :=
    integrable_finsetSum _ fun x _ => hint _ measurableSet_Ico
  have hf2 : IntegrableOn (fun t => ∑ x ∈ F,
      (Set.Iio (u x)).indicator (fun _ => (1 : ℝ)) t) (Set.Ico a b) :=
    integrable_finsetSum _ fun x _ => hint _ measurableSet_Iio
  have hfi : IntegrableOn f (Set.Ico a b) := hf1.sub (hf2.const_mul c)
  obtain ⟨t, ht, hle⟩ := exists_le_setAverage (μ := volume) (s := Set.Ico a b)
    (by simp [hab]) hfin hfi
  refine ⟨t, ht, ?_⟩
  have hI : ∫ t in Set.Ico a b, f t =
      ∑ x ∈ F, max (min b (M x) - max a (u x)) 0 - c * ∑ x ∈ F, max (min b (u x) - a) 0 := by
    simp only [f]
    rw [integral_sub hf1 (hf2.const_mul c), integral_const_mul,
      integral_finsetSum _ (fun x _ => hint _ measurableSet_Ico),
      integral_finsetSum _ (fun x _ => hint _ measurableSet_Iio)]
    congr 1
    · refine sum_congr rfl fun x _ => ?_
      rw [hval _ measurableSet_Ico, Set.Ico_inter_Ico, Real.volume_real_Ico]
    · congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [hval _ measurableSet_Iio, Set.Ico_inter_Iio, Real.volume_real_Ico]
  have hft : f t = (#(F.filter fun x => u x ≤ t ∧ t < M x) : ℝ)
      - c * #(F.filter fun x => t < u x) := by
    simp only [f, card_filter, Nat.cast_sum, Set.indicator_apply, Set.mem_Ico, Set.mem_Iio]
    congr 1
    · exact sum_congr rfl fun x _ => by split_ifs <;> simp
    · congr 1; exact sum_congr rfl fun x _ => by split_ifs <;> simp
  have hba : 0 < b - a := sub_pos.2 hab
  rw [setAverage_eq, Real.volume_real_Ico_of_le hab.le, smul_eq_mul, hI, hft] at hle
  calc _ ≤ (b - a) * ((b - a)⁻¹ * _) := mul_le_mul_of_nonneg_left hle hba.le
    _ = _ := by rw [mul_inv_cancel_left₀ hba.ne']

end AlonTorusSpine
