import Conjectures.PisotRajchmanNormality.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Volumes of slabs and of their projections to the torus
-/

open MeasureTheory Filter Topology Finset Set
open scoped ENNReal

namespace PisotRajchmanNormality

variable {κ : Type*} [Fintype κ]

/-- The projection of a real vector to the torus. -/
noncomputable def toTorus (p : κ → ℝ) : UnitAddTorus κ := fun j => (p j : UnitAddCircle)

omit [Fintype κ] in
lemma continuous_toTorus : Continuous (toTorus (κ := κ)) :=
  continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (continuous_apply j)

lemma measurePreserving_toTorus : MeasurePreserving (toTorus (κ := κ))
    (Measure.pi fun _ => volume.restrict (Set.Ioc (0 : ℝ) 1)) volume := by
  have h : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) volume := by
    simpa using UnitAddCircle.measurePreserving_mk 0
  exact measurePreserving_pi _ _ fun _ => h

/-- The Haar measure of the projection of a set is at most its volume. -/
lemma volume_image_toTorus_le {S : Set (κ → ℝ)}
    (hS' : MeasurableSet (toTorus '' S)) : volume (toTorus '' S) ≤ volume S := by
  classical
  set Q : Set (κ → ℝ) := Set.univ.pi fun _ => Set.Ioc (0 : ℝ) 1 with hQ
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  let c : (κ → ℤ) → (κ → ℝ) := fun m j => m j
  have h1 : volume (toTorus '' S) = volume (toTorus ⁻¹' (toTorus '' S) ∩ Q) := by
    rw [← measurePreserving_toTorus.measure_preimage hS'.nullMeasurableSet, ← Measure.restrict_pi_pi,
      Measure.restrict_apply (continuous_toTorus.measurable hS')]
    rfl
  have h2 : toTorus ⁻¹' (toTorus '' S) ∩ Q ⊆ ⋃ m : κ → ℤ, (fun p => p + c m) ⁻¹' S ∩ Q := by
    rintro p ⟨⟨q, hq, hqp⟩, hpQ⟩
    have : ∀ j, ∃ m : ℤ, q j = p j + m := by
      intro j
      have h3 : (q j : UnitAddCircle) = p j := congrFun hqp j
      rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem] at h3
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h3
      refine ⟨-m, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hm
      push_cast; linarith
    choose m hm using this
    refine Set.mem_iUnion.2 ⟨m, ?_, hpQ⟩
    have : p + c m = q := funext fun j => (hm j).symm
    change p + c m ∈ S
    rwa [this]
  have h3 : ∀ m : κ → ℤ, volume ((fun p => p + c m) ⁻¹' S ∩ Q)
      = volume.restrict S ((fun p => p - c m) ⁻¹' Q) := by
    intro m
    have hm : MeasurableSet ((fun p => p - c m) ⁻¹' Q) := (measurable_sub_const (c m)) hQm
    rw [Measure.restrict_apply hm, ← measure_preimage_add_right volume (c m)
      ((fun p => p - c m) ⁻¹' Q ∩ S)]
    congr 1
    ext p
    simp [and_comm]
  rw [h1]
  refine (measure_mono h2).trans ((measure_iUnion_le _).trans ?_)
  simp only [h3]
  refine (tsum_measure_le_measure_univ (fun m => ((measurable_sub_const (c m)) hQm).nullMeasurableSet)
    ?_).trans (by simp)
  intro m m' hmm
  refine Disjoint.aedisjoint (Set.disjoint_left.2 fun p hp hp' => hmm (funext fun j => ?_))
  have h4 := hp j (Set.mem_univ j)
  have h5 := hp' j (Set.mem_univ j)
  simp only [Pi.sub_apply, Set.mem_Ioc, c] at h4 h5
  have h6 : ((m j : ℝ)) < m' j + 1 := by linarith
  have h7 : ((m' j : ℝ)) < m j + 1 := by linarith
  have h8 : m j < m' j + 1 := by exact_mod_cast h6
  have h9 : m' j < m j + 1 := by exact_mod_cast h7
  omega

variable {ι : Type*} [Fintype ι]

/-- The slab of all `p` with `|p j| ≤ R` whose image under the map `ℓ` lies in `F`. -/
def slab (l : (κ → ℝ) → (ι → ℝ)) (R : ℝ) (F : Set (ι → ℝ)) : Set (κ → ℝ) :=
  {p | l p ∈ F ∧ ∀ j, |p j| ≤ R}

omit [Fintype κ] [Fintype ι] in
lemma isCompact_slab {l : (κ → ℝ) → (ι → ℝ)} (hl : Continuous l) (R : ℝ) {F : Set (ι → ℝ)}
    (hF : IsClosed F) : IsCompact (slab l R F) := by
  have h1 : slab l R F ⊆ Set.univ.pi fun _ => Set.Icc (-R) R := fun p hp j _ => abs_le.1 (hp.2 j)
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ h1
  have : slab l R F = l ⁻¹' F ∩ ⋂ j, {p : κ → ℝ | |p j| ≤ R} := by
    ext p; simp [slab]
  rw [this]
  exact (hF.preimage hl).inter (isClosed_iInter fun j =>
    isClosed_le (continuous_apply j).abs continuous_const)

/-- A slab has volume at most a constant times the volume of the base, by averaging over
translations along a right inverse `V` of `ℓ`. -/
lemma volume_slab_le {l : (κ → ℝ) → (ι → ℝ)} {V : (ι → ℝ) → (κ → ℝ)} (hl : Continuous l)
    (hV : Continuous V) (hlV : ∀ p τ, l (p - V τ) = l p - τ) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : Set (ι → ℝ), IsClosed F → volume (slab l R F) ≤ C * volume F := by
  set I : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 with hI
  have hIc : IsCompact I := isCompact_univ_pi fun _ => isCompact_Icc
  have hI1 : volume I = 1 := by rw [hI, volume_pi_pi]; simp
  obtain ⟨R', hR'⟩ : ∃ R', ∀ τ ∈ I, ‖V τ‖ ≤ R' := hIc.exists_bound_of_continuousOn hV.continuousOn
  set B : Set (κ → ℝ) := Set.univ.pi fun _ => Set.Icc (-(R + R')) (R + R') with hB
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  refine ⟨volume B, (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne, fun F hF => ?_⟩
  have hSm : MeasurableSet (slab l R F) := (isCompact_slab hl R hF).isClosed.measurableSet
  have e1 : volume (slab l R F)
      = ∫⁻ τ in I, ∫⁻ p, (slab l R F).indicator (1 : (κ → ℝ) → ℝ≥0∞) (p - V τ) := by
    have : ∀ τ, ∫⁻ p, (slab l R F).indicator (1 : (κ → ℝ) → ℝ≥0∞) (p - V τ)
        = volume (slab l R F) := fun τ => by
      rw [lintegral_sub_right_eq_self (fun p => (slab l R F).indicator (1 : (κ → ℝ) → ℝ≥0∞) p),
        lintegral_indicator_one hSm]
    simp only [this, lintegral_const, Measure.restrict_apply_univ, hI1, mul_one]
  rw [e1, lintegral_lintegral_swap]
  · calc _ ≤ ∫⁻ p, B.indicator (fun _ => volume F) p := by
          refine lintegral_mono fun p => ?_
          by_cases hp : p ∈ B
          · rw [Set.indicator_of_mem hp]
            calc _ ≤ ∫⁻ τ in I, F.indicator (1 : (ι → ℝ) → ℝ≥0∞) (l p - τ) := by
                  refine lintegral_mono fun τ => ?_
                  by_cases h : p - V τ ∈ slab l R F
                  · have : l p - τ ∈ F := by rw [← hlV]; exact h.1
                    simp [this, h]
                  · simp [h]
              _ ≤ ∫⁻ τ, F.indicator (1 : (ι → ℝ) → ℝ≥0∞) (l p - τ) := setLIntegral_le_lintegral _ _
              _ = volume F := by
                  rw [lintegral_sub_left_eq_self (fun τ => F.indicator (1 : (ι → ℝ) → ℝ≥0∞) τ),
                    lintegral_indicator_one hF.measurableSet]
          · rw [Set.indicator_of_notMem hp, nonpos_iff_eq_zero]
            refine (setLIntegral_congr_fun hIc.isClosed.measurableSet fun τ hτ => ?_).trans
              lintegral_zero
            refine Set.indicator_of_notMem (fun h => hp fun j _ => ?_) _
            have h1 := h.2 j
            have h2 := (norm_le_pi_norm (V τ) j).trans (hR' τ hτ)
            rw [Real.norm_eq_abs] at h2
            rw [Pi.sub_apply] at h1
            rw [abs_le] at h1 h2
            constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = _ := by rw [lintegral_indicator_const hBm, mul_comm]
  · have : Measurable fun z : (ι → ℝ) × (κ → ℝ) => z.2 - V z.1 := by
      have := hV.measurable
      fun_prop
    exact ((measurable_one.indicator hSm).comp this).aemeasurable

end PisotRajchmanNormality
