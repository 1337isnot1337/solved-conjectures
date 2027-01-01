import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Averages over the quotient by a cocompact lattice

Let `H` be a topological group with a compact open subgroup `K`, and let `τ : Γ → H` be a homomorphism
such that every `h` has exactly one translate `h τ(γ)` in `K`. Then the average over `K` of a function
that is invariant under right translations by `τ(Γ)` does not change when the function is translated
on the left. This is the invariant probability measure on `H / τ(Γ)` that is used in the last
paragraph of Section 2.
-/

open MeasureTheory Measure Set TopologicalSpace
open scoped ENNReal NNReal

namespace UniquenessThresholdSpanningTrees

variable {H Γ : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [Group Γ] [Countable Γ]

/-- The invariant average. -/
theorem exists_average (K : Subgroup H) (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H))
    (τ : Γ →* H) (hτ : ∀ h, ∃! γ, h * τ γ ∈ K) : ∃ m : Measure H, m K = 1 ∧
      ∀ F : H → ℝ≥0∞, Measurable F → (∀ h γ, F (h * τ γ) = F h) → ∀ g,
        ∫⁻ h in K, F (g * h) ∂m = ∫⁻ h in K, F h ∂m := by
  classical
  let K₀ : PositiveCompacts H := ⟨⟨K, hc⟩, ⟨1, by
    change (1 : H) ∈ interior (K : Set H)
    rw [ho.interior_eq]; exact one_mem K⟩⟩
  have : LocallyCompactSpace H := K₀.locallyCompactSpace_of_group
  let m := haarMeasure K₀
  have hK : m K = 1 := haarMeasure_self (K₀ := K₀)
  have hKm : MeasurableSet (K : Set H) := ho.measurableSet
  let Δ : H →* ℝ≥0 := modularCharacter
  have hΔ : ∀ g, m.map (· * g) = Δ g • m := fun g ↦ map_right_mul_eq_modularCharacterFun_smul m g
  have hr : ∀ g (φ : H → ℝ≥0∞), Measurable φ → ∫⁻ h, φ (h * g) ∂m = Δ g * ∫⁻ h, φ h ∂m :=
    fun g φ hφ ↦ by
      rw [← lintegral_map hφ (measurable_mul_const g), hΔ, lintegral_smul_measure]; rfl
  let χ : H → ℝ≥0∞ := (K : Set H).indicator 1
  have mχ : Measurable χ := measurable_one.indicator hKm
  have χ1 : ∀ {h}, h ∈ K → χ h = 1 := fun h ↦ indicator_of_mem (s := (K : Set H)) h _
  have χ0 : ∀ {h}, h ∉ K → χ h = 0 := fun h ↦ indicator_of_notMem (s := (K : Set H)) h _
  have hint : ∀ F : H → ℝ≥0∞, ∫⁻ h in K, F h ∂m = ∫⁻ h, χ h * F h ∂m := fun F ↦ by
    rw [← lintegral_indicator hKm]
    refine lintegral_congr fun h ↦ ?_
    by_cases hh : h ∈ K
    · rw [χ1 hh, one_mul, indicator_of_mem (s := (K : Set H)) hh]
    · rw [χ0 hh, zero_mul, indicator_of_notMem (s := (K : Set H)) hh]
  have hχ : ∫⁻ h, χ h ∂m = 1 := by
    rw [lintegral_indicator_one hKm]; exact hK
  have hΔK : ∀ k ∈ K, Δ k = 1 := fun k hk ↦ by
    have h1 := hr k χ mχ
    have h2 : ∀ h, χ (h * k) = χ h := fun h ↦ by
      by_cases hh : h ∈ K
      · rw [χ1 hh, χ1 (mul_mem hh hk)]
      · rw [χ0 hh, χ0 fun h' ↦ hh ((mul_mem_cancel_right hk).1 h')]
    simp only [h2] at h1
    rw [hχ, mul_one] at h1
    exact_mod_cast h1.symm
  have hsum : ∀ h, ∑' γ, χ (h * τ γ) = 1 := fun h ↦ by
    obtain ⟨γ, h1, h2⟩ := hτ h
    rw [tsum_eq_single γ fun γ' hne ↦ χ0 fun h' ↦ hne (h2 γ' h'), χ1 h1]
  have key : ∀ F : H → ℝ≥0∞, Measurable F → (∀ h γ, F (h * τ γ) = F h) → ∀ g,
      ∫⁻ h in K, F (g * h) ∂m = ((Δ g)⁻¹ : ℝ≥0) * ∫⁻ h in K, F h ∂m := by
    intro F mF hF g
    have mg : Measurable fun h ↦ χ (g⁻¹ * h) := mχ.comp (measurable_const_mul _)
    calc ∫⁻ h in K, F (g * h) ∂m = ∫⁻ h, χ (g⁻¹ * (g * h)) * F (g * h) ∂m := by
          rw [hint]; simp only [inv_mul_cancel_left]
      _ = ∫⁻ h, χ (g⁻¹ * h) * F h ∂m :=
          lintegral_mul_left_eq_self (fun h ↦ χ (g⁻¹ * h) * F h) g
      _ = ∫⁻ h, ∑' γ, χ (h * τ γ) * (χ (g⁻¹ * h) * F h) ∂m := by
          refine lintegral_congr fun h ↦ ?_
          rw [ENNReal.tsum_mul_right, hsum, one_mul]
      _ = ∑' γ, ∫⁻ h, χ (h * τ γ) * (χ (g⁻¹ * h) * F h) ∂m :=
          lintegral_tsum fun γ ↦ ((mχ.comp (measurable_mul_const _)).mul (mg.mul mF)).aemeasurable
      _ = ∑' γ, ((Δ g)⁻¹ : ℝ≥0) * ∫⁻ h, χ (g⁻¹ * h * τ γ⁻¹) * (χ h * F h) ∂m := by
          refine tsum_congr fun γ ↦ ?_
          let φ : H → ℝ≥0∞ := fun h ↦ χ (g⁻¹ * h * τ γ⁻¹) * (χ h * F h)
          have mφ : Measurable φ :=
            (mχ.comp ((measurable_const_mul _).mul_const _)).mul (mχ.mul mF)
          have h1 : ∀ h, χ (h * τ γ) * (χ (g⁻¹ * h) * F h) = φ (h * τ γ) := fun h ↦ by
            simp only [φ]
            rw [hF, map_inv, ← mul_assoc g⁻¹, mul_inv_cancel_right]; ring
          simp only [h1]
          rw [hr _ φ mφ]
          by_cases h2 : ∃ h, φ h ≠ 0
          · obtain ⟨h, h2⟩ := h2
            have h3 : h ∈ K := by
              by_contra h'; exact h2 (by simp only [φ]; rw [χ0 h', zero_mul, mul_zero])
            have h4 : g⁻¹ * h * τ γ⁻¹ ∈ K := by
              by_contra h'; exact h2 (by simp only [φ]; rw [χ0 h', zero_mul])
            have h5 := hΔK _ h4
            rw [map_mul, map_mul, hΔK h h3, mul_one, map_inv, map_inv, map_inv] at h5
            have h6 : Δ (τ γ) ≠ 0 := (Group.isUnit γ |>.map (Δ.comp τ)).ne_zero
            have h7 : Δ (τ γ) = (Δ g)⁻¹ := ((mul_inv_eq_one₀ h6).1 h5).symm
            rw [h7]
          · push Not at h2
            have h3 : ∫⁻ h, φ h ∂m = 0 := by simp only [h2]; exact lintegral_zero
            change _ = _ * ∫⁻ h, φ h ∂m
            rw [h3, mul_zero, mul_zero]
      _ = ((Δ g)⁻¹ : ℝ≥0) * ∫⁻ h, ∑' γ, χ (g⁻¹ * h * τ γ⁻¹) * (χ h * F h) ∂m := by
          rw [ENNReal.tsum_mul_left]
          congr 1
          exact (lintegral_tsum fun γ ↦ ((mχ.comp
            ((measurable_const_mul _).mul_const _)).mul (mχ.mul mF)).aemeasurable).symm
      _ = ((Δ g)⁻¹ : ℝ≥0) * ∫⁻ h in K, F h ∂m := by
          rw [hint]
          congr 1
          refine lintegral_congr fun h ↦ ?_
          have h1 := (Equiv.inv Γ).tsum_eq fun γ ↦ χ (g⁻¹ * h * τ γ)
          simp only [Equiv.inv_apply] at h1
          rw [ENNReal.tsum_mul_right, h1, hsum, one_mul]
  refine ⟨m, hK, fun F mF hF g ↦ ?_⟩
  have h1 := key (fun _ ↦ 1) measurable_const (fun _ _ ↦ rfl) g
  rw [setLIntegral_one, hK, mul_one] at h1
  rw [key F mF hF g, ← h1, one_mul]

end UniquenessThresholdSpanningTrees
