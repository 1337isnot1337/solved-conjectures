import Conjectures.HausdorffMeasuresPlaneLine.BorelG
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Borel function `G`

The Borel function is the dyadic derivative of the averages of `arctan ∘ g` at one sequence of
random points.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

/-- The average of the values `φ i u` over those `i < n` for which `v i` lies in a dyadic
interval. -/
noncomputable def avg (φ : ℕ → ℝ → ℝ) (v : ℕ → I) (m k n : ℕ) (u : ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, (dy m k).indicator (fun _ => φ i u) (v i : ℝ)) / n

/-- The dyadic derivative of the limits of the averages. -/
noncomputable def dlim (φ : ℕ → ℝ → ℝ) (v : ℕ → I) (x : ℂ) : ℝ :=
  limsup (fun m : ℕ => 2 ^ m * limsup (fun n => avg φ v m ⌊2 ^ m * x.im⌋₊ n x.re) atTop) atTop

theorem measurable_dlim {φ : ℕ → ℝ → ℝ} (hφ : ∀ i, Measurable (φ i)) (v : ℕ → I) :
    Measurable (dlim φ v) := by
  have h1 : ∀ m k n, Measurable (avg φ v m k n) := fun m k n => by
    refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
    by_cases h : (v i : ℝ) ∈ dy m k
    · simp only [indicator_of_mem h]; exact hφ i
    · simp only [indicator_of_notMem h]; exact measurable_const
  have h2 : ∀ m, Measurable fun p : ℕ × ℝ => limsup (fun n => avg φ v m p.1 n p.2) atTop :=
    fun m => measurable_from_prod_countable_right fun k => Measurable.limsup fun n => h1 m k n
  have h4 : ∀ m : ℕ, Measurable fun x : ℂ =>
      limsup (fun n => avg φ v m ⌊2 ^ m * x.im⌋₊ n x.re) atTop := fun m => ?_
  · exact Measurable.limsup fun m => (h4 m).const_mul _
  have h3 : Measurable fun x : ℂ => (⌊2 ^ m * x.im⌋₊, x.re) :=
    (Nat.measurable_floor.comp (measurable_const.mul Complex.measurable_im)).prodMk
      Complex.measurable_re
  have h5 := (h2 m).comp h3
  simp only [Function.comp_def] at h5
  exact h5

/-- There is a Borel function that agrees with `g` at almost all points of a horizontal segment,
except for a small set of segments. -/
theorem exists_borel_on_lines {g : ℂ → ℝ} (hM : ∀ O : Set ℝ, MeasurableSet O → Cara 1 (g ⁻¹' O))
    {T : Type} (hT : NoCover T) {a : T → ℝ} (ha : Meets volume a) :
    ∃ G : ℂ → ℝ, Measurable G ∧ ∃ N : T → Set ℝ, (∀ t, volume (N t) = 0) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, (∀ t, v ∉ N t) →
        ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), g ⟨u, v⟩ = G ⟨u, v⟩ := by
  classical
  set f : ℂ → ℝ := fun x => Real.arctan (g x)
  have hfb : ∀ x, |f x| ≤ 2 := fun x => by
    have h1 := Real.neg_pi_div_two_lt_arctan (g x)
    have h2 := Real.arctan_lt_pi_div_two (g x)
    rw [abs_le]; constructor <;> linarith [Real.pi_lt_four]
  have hcoe : MeasurePreserving ((↑) : I → ℝ) volume (volume.restrict (Icc 0 1)) :=
    measurePreserving_subtype_coe measurableSet_Icc
  have hver : ∀ u : ℝ, AEMeasurable (fun v : ℝ => f ⟨u, v⟩) (volume.restrict (Icc 0 1)) := fun u =>
    Real.measurable_arctan.comp_aemeasurable (aemeasurable_segment hM (isometry_vertical u))
  have hhor : ∀ v : ℝ, AEMeasurable (fun u : ℝ => f ⟨u, v⟩) (volume.restrict (Icc 0 1)) := fun v =>
    Real.measurable_arctan.comp_aemeasurable (aemeasurable_segment hM (isometry_horizontal v))
  -- the functions whose averages are considered
  let h : ℝ → ℕ → ℕ → ℝ → ℝ := fun u m k => (dy m k).indicator fun v => f ⟨u, v⟩
  have hh : ∀ u m k, AEMeasurable (fun v : I => h u m k v) volume := fun u m k =>
    ((hver u).indicator (measurableSet_dy m k)).comp_quasiMeasurePreserving
      hcoe.quasiMeasurePreserving
  have hhb : ∀ u m k (v : I), |h u m k v| ≤ 2 := fun u m k v => by
    simp only [h, indicator_apply]
    split_ifs
    · exact hfb _
    · simp
  obtain ⟨v, -, hv⟩ := hT.exists_mem (X := ℕ → I) (μ := prodM volume ℕ) MeasurableSet.univ
    (by simp) (fun t => {v | ¬ ∀ p : ℕ × ℕ, Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, h (a t) p.1 p.2 (v i)) / n) atTop
        (𝓝 (∫ x : I, h (a t) p.1 p.2 x))}) fun t => ae_iff.1 (ae_all_iff.2 fun p =>
          ae_average (hh (a t) p.1 p.2) (hhb (a t) p.1 p.2))
  simp only [mem_ofPred_eq, not_not] at hv
  -- Borel versions of the horizontal sections
  let φ : ℕ → ℝ → ℝ := fun i => (hhor (v i)).mk _
  have hφ : ∀ i, Measurable (φ i) := fun i => (hhor (v i)).measurable_mk
  have hφe : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ i, f ⟨u, v i⟩ = φ i u :=
    ae_all_iff.2 fun i => (hhor (v i)).ae_eq_mk
  let G : ℂ → ℝ := fun x => Real.tan (dlim φ v x)
  have hG : Measurable G := by
    have h1 := measurable_dlim hφ v
    simp only [G, Real.tan_eq_sin_div_cos]
    exact (Real.measurable_sin.comp h1).div (Real.measurable_cos.comp h1)
  -- the vertical sections of the derivative
  have key : ∀ t, (∀ i, f ⟨a t, v i⟩ = φ i (a t)) →
      volume {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ g ⟨a t, y⟩ ≠ G ⟨a t, y⟩} = 0 := by
    intro t ht
    set F : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun y => f ⟨a t, y⟩
    have hF : Integrable F volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact Integrable.of_bound (hver (a t)).aestronglyMeasurable 2 (ae_of_all _ fun y => hfb _)
    have h1 : ∀ m k, limsup (fun n => avg φ v m k n (a t)) atTop = ∫ x in dy m k, F x := by
      intro m k
      have h2 := hv t (m, k)
      have h3 : ∀ n, avg φ v m k n (a t) = (∑ i ∈ Finset.range n, h (a t) m k (v i)) / n := by
        intro n
        simp only [avg, h]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [indicator_apply, ht i]
      simp only [h3]
      rw [h2.limsup_eq, hcoe.integral_comp (MeasurableEmbedding.subtype_coe measurableSet_Icc),
        ← integral_indicator measurableSet_Icc, ← integral_indicator (measurableSet_dy m k)]
      congr 1; ext x
      simp only [h, F, indicator_apply]
      split_ifs <;> rfl
    have h4 := ae_dyadic hF
    rw [ae_iff] at h4
    refine measure_mono_null (fun y hy => ?_) h4
    simp only [mem_ofPred_eq, Classical.not_imp]
    refine ⟨hy.1.1, fun hlim => hy.2 ?_⟩
    have h5 : dlim φ v ⟨a t, y⟩ = F y := by
      simp only [dlim, h1]
      exact hlim.limsup_eq
    simp only [G, h5, F, indicator_of_mem hy.1, f, Real.tan_arctan]
  refine ⟨G, hG, fun t => {y | (∀ i, f ⟨a t, v i⟩ = φ i (a t)) ∧ y ∈ Icc (0 : ℝ) 1 ∧
    g ⟨a t, y⟩ ≠ G ⟨a t, y⟩}, fun t => ?_, fun y hy hyN => ?_⟩
  · by_cases ht : ∀ i, f ⟨a t, v i⟩ = φ i (a t)
    · exact measure_mono_null (fun y hy => hy.2) (key t ht)
    · simp [ht]
  · rw [ae_iff]
    refine ha.null measurableSet_Icc ?_ hφe fun t _ ht hat => hyN t ⟨ht, hy, hat⟩
    have h1 : AEMeasurable (fun u : ℝ => G ⟨u, y⟩) (volume.restrict (Icc 0 1)) :=
      (hG.comp (isometry_horizontal y).continuous.measurable).aemeasurable
    exact (nullMeasurableSet_eq_fun (aemeasurable_segment hM (isometry_horizontal y)) h1).compl

end HausdorffMeasuresPlaneLine
