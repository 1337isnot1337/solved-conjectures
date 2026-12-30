import Conjectures.HausdorffMeasuresPlaneLine.Defs
import Conjectures.HausdorffMeasuresPlaneLine.Small
import Conjectures.HausdorffMeasuresPlaneLine.Product
import Conjectures.HausdorffMeasuresPlaneLine.Grid
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan

/-!
# A Borel function that agrees with `g` on most horizontal segments

The function `g` is only assumed to be measurable in the sense of Carathéodory. Its restrictions to
segments are Lebesgue measurable. Averages of `g` at random points of vertical segments give a Borel
function of two variables.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

/-- On a Borel set of finite length `g` agrees with a Borel function outside a null set. -/
theorem exists_borel_version {g : ℂ → ℝ} (hM : ∀ O : Set ℝ, MeasurableSet O → Cara 1 (g ⁻¹' O))
    {B : Set ℂ} (hB : MeasurableSet B) (hBf : μH[1] B ≠ ∞) :
    ∃ g₁ : ℂ → ℝ, Measurable g₁ ∧ μH[1] {x ∈ B | g x ≠ g₁ x} = 0 := by
  have h1 : AEMeasurable g ((μH[1] : Measure ℂ).restrict B) :=
    NullMeasurable.aemeasurable fun O hO => (hM O hO).nullMeasurableSet hB hBf
  refine ⟨h1.mk g, h1.measurable_mk, ?_⟩
  have h2 := h1.ae_eq_mk
  rw [Filter.EventuallyEq, ae_restrict_iff' hB, ae_iff] at h2
  convert h2 using 2
  ext x; simp

/-- The restriction of `g` to a segment is Lebesgue measurable. -/
theorem aemeasurable_segment {g : ℂ → ℝ} (hM : ∀ O : Set ℝ, MeasurableSet O → Cara 1 (g ⁻¹' O))
    {l : ℝ → ℂ} (hl : Isometry l) : AEMeasurable (fun t => g (l t)) (volume.restrict (Icc 0 1)) := by
  have hv : ∀ A : Set ℝ, μH[1] (l '' A) = volume A := fun A => by
    rw [hl.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]
  have hB : MeasurableSet (l '' Icc 0 1) := (isCompact_Icc.image hl.continuous).measurableSet
  obtain ⟨g₁, hg₁, h0⟩ := exists_borel_version hM hB (by rw [hv]; simp)
  refine ⟨fun t => g₁ (l t), hg₁.comp hl.continuous.measurable, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc, ae_iff, ← hv]
  refine measure_mono_null ?_ h0
  rintro _ ⟨t, ht, rfl⟩
  simp only [mem_ofPred_eq, Classical.not_imp] at ht
  exact ⟨mem_image_of_mem l ht.1, ht.2⟩

theorem isometry_horizontal (v : ℝ) : Isometry fun u : ℝ => (⟨u, v⟩ : ℂ) :=
  Isometry.of_dist_eq fun x y =>
    Complex.dist_of_im_eq (z := ⟨x, v⟩) (w := ⟨y, v⟩) rfl

theorem isometry_vertical (u : ℝ) : Isometry fun v : ℝ => (⟨u, v⟩ : ℂ) :=
  Isometry.of_dist_eq fun x y =>
    Complex.dist_of_re_eq (z := ⟨u, x⟩) (w := ⟨u, y⟩) rfl

/-- The averages of a bounded measurable function at random points converge. -/
theorem ae_average {h : I → ℝ} (hm : AEMeasurable h volume) {R : ℝ} (hR : ∀ x, |h x| ≤ R) :
    ∀ᵐ v ∂(prodM (volume : Measure I) ℕ),
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, h (v i)) / n) atTop (𝓝 (∫ x, h x)) := by
  set h' := hm.mk h
  have hh' : Measurable h' := hm.measurable_mk
  have hint : Integrable h volume :=
    Integrable.of_bound hm.aestronglyMeasurable R (ae_of_all _ hR)
  have he : ∀ i : ℕ, MeasurePreserving (fun v : ℕ → I => v i) (prodM volume ℕ) volume := fun i =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) i
  have hind := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I))
    (X := fun _ : ℕ => h') fun _ => hh'
  have h1 := ProbabilityTheory.strong_law_ae_real (μ := prodM (volume : Measure I) ℕ)
    (fun i v => h' (v i)) (((he 0).integrable_comp hh'.aestronglyMeasurable).2
      (hint.congr hm.ae_eq_mk)) (fun i j hij => hind.indepFun hij) fun i =>
      ⟨(hh'.comp (measurable_pi_apply i)).aemeasurable,
        (hh'.comp (measurable_pi_apply 0)).aemeasurable, by
        have e : ∀ j, (prodM (volume : Measure I) ℕ).map (fun v => h' (v j)) = volume.map h' :=
          fun j => by
            have h4 := Measure.map_map (μ := prodM (volume : Measure I) ℕ) hh'
              (measurable_pi_apply j)
            rw [(he j).map_eq] at h4
            exact h4.symm
        rw [e, e]⟩
  have h2 : ∀ᵐ v ∂(prodM (volume : Measure I) ℕ), ∀ i, h (v i) = h' (v i) :=
    ae_all_iff.2 fun i => (he i).quasiMeasurePreserving.ae hm.ae_eq_mk
  have h3 : ∫ v, h' (v 0) ∂(prodM (volume : Measure I) ℕ) = ∫ x, h x := by
    have h4 := integral_map (μ := prodM (volume : Measure I) ℕ) (f := h')
      (measurable_pi_apply 0).aemeasurable hh'.aestronglyMeasurable
    rw [(he 0).map_eq] at h4
    rw [← h4]
    exact (integral_congr_ae hm.ae_eq_mk).symm
  filter_upwards [h1, h2] with v hv1 hv2
  rw [h3] at hv1
  simpa only [hv2] using hv1

/-- The dyadic interval `[k / 2 ^ m, (k + 1) / 2 ^ m)`. -/
def dy (m k : ℕ) : Set ℝ := {v | (k : ℝ) ≤ 2 ^ m * v ∧ 2 ^ m * v < k + 1}

theorem dy_eq (m k : ℕ) : dy m k = Ico (k / 2 ^ m : ℝ) ((k + 1) / 2 ^ m) := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  ext v
  simp only [dy, mem_ofPred_eq, mem_Ico, div_le_iff₀' hp, lt_div_iff₀' hp]

theorem measurableSet_dy (m k : ℕ) : MeasurableSet (dy m k) := by
  rw [dy_eq]; exact measurableSet_Ico

/-- Lebesgue's differentiation theorem for dyadic intervals. -/
theorem ae_dyadic {F : ℝ → ℝ} (hF : Integrable F volume) : ∀ᵐ v ∂(volume : Measure ℝ), 0 ≤ v →
    Tendsto (fun m : ℕ => 2 ^ m * ∫ x in dy m ⌊2 ^ m * v⌋₊, F x) atTop (𝓝 (F v)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (volume : Measure ℝ)
    hF.locallyIntegrable 1] with v hv hv0
  have hδ : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => by
      simp only [mem_Ioi]; positivity⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).div_const 2
  have e : ∀ m : ℕ, Metric.closedBall (((⌊2 ^ m * v⌋₊ : ℝ) + 1 / 2) / 2 ^ m) ((1 / 2 : ℝ) ^ m / 2) =
      Icc ((⌊2 ^ m * v⌋₊ : ℝ) / 2 ^ m) ((⌊2 ^ m * v⌋₊ + 1) / 2 ^ m) := fun m => by
    rw [Real.closedBall_eq_Icc]
    congr 1 <;> rw [one_div, inv_pow] <;> field_simp <;> ring
  have h1 := hv (fun m : ℕ => ((⌊2 ^ m * v⌋₊ : ℝ) + 1 / 2) / 2 ^ m) _ hδ
    (Eventually.of_forall fun m => by
      have hp : (0 : ℝ) < 2 ^ m := by positivity
      rw [one_mul, e]
      exact ⟨(div_le_iff₀' hp).2 (Nat.floor_le (by positivity)),
        (le_div_iff₀' hp).2 (Nat.lt_floor_add_one _).le⟩)
  refine h1.congr fun m => ?_
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  rw [e, setAverage_eq, integral_Icc_eq_integral_Ico, dy_eq, smul_eq_mul,
    Real.volume_real_Icc_of_le (by gcongr; linarith)]
  congr 1
  field_simp
  ring

end HausdorffMeasuresPlaneLine
