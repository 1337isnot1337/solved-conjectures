import Conjectures.GrinshpanRadialInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Changes of time for radial curves

Monotone absolutely continuous changes of time preserve absolute
continuity. For pulling back almost-everywhere identities, a C¹ left
inverse on the compact image interval suffices. We prove the null-set
assertion directly from the interval construction of Lebesgue measure.
-/

namespace Grinshpan.Flow.Radial.Clock
open Set Filter MeasureTheory
open scoped ENNReal NNReal
noncomputable section

variable {a b c d : ℝ} {g : ℝ → ℝ}

private theorem disjoint (hg : Monotone g ∨ Antitone g) {x y u v : ℝ}
    (h : Disjoint (uIoc x y) (uIoc u v)) :
    Disjoint (uIoc (g x) (g y)) (uIoc (g u) (g v)) := by
  simp only [uIoc,Ioc_disjoint_Ioc] at h ⊢
  rcases hg with hm|hm
  · simpa only [hm.map_min,hm.map_max] using hm h
  simpa only [hm.map_min,hm.map_max] using hm h

theorem ac {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f c d)
    (hg : AbsolutelyContinuousOnInterval g a b) (hm : Monotone g ∨ Antitone g)
    (hs : MapsTo g (uIcc a b) (uIcc c d)) :
    AbsolutelyContinuousOnInterval (fun x => f (g x)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf hg ⊢
  intro ε hε
  obtain ⟨δ,hδ,h₁⟩ := hf ε hε
  obtain ⟨η,hη,h₂⟩ := hg δ hδ
  refine ⟨η,hη,?_⟩
  intro E hE he
  refine h₁ (E.1,fun i => (g (E.2 i).1,g (E.2 i).2)) ⟨?_,?_⟩ (h₂ E hE he)
  · exact fun i hi => ⟨hs (hE.1 i hi).1,hs (hE.1 i hi).2⟩
  exact fun _ hi _ hj hij => disjoint hm (hE.2 hi hj hij)

private theorem length (s : Set ℝ) : Metric.ediam s ≤ StieltjesFunction.id.length s := by
  rw [StieltjesFunction.length_eq]
  refine le_iInf fun x => le_iInf fun y => le_iInf fun h => ?_
  have hu : s ⊆ Ioc x y := fun z hz => h ⟨hz,not_isBot z⟩
  simpa using Metric.ediam_mono hu

private theorem image_zero {K : ℝ≥0} {s : Set ℝ} (hg : LipschitzOnWith K g s)
    (hs : volume s = 0) : volume (g '' s) = 0 := by
  suffices h : volume (g '' s) ≤ ((K:ℝ≥0∞)+1) * volume s by simpa [hs] using h
  have h₀ : (K:ℝ≥0∞)+1 ≠ 0 := by simp
  have h₁ : (K:ℝ≥0∞)+1 ≠ ⊤ := by finiteness
  rw [Real.volume_val s,StieltjesFunction.measure]
  change volume (g '' s) ≤ ((K:ℝ≥0∞)+1) * StieltjesFunction.id.outer s
  simp only [StieltjesFunction.outer,OuterMeasure.ofFunction_apply,
    ENNReal.mul_iInf_of_ne h₀ h₁]
  refine le_iInf fun t => le_iInf fun ht => ?_
  have hu : g '' s ⊆ ⋃ i, g '' (t i ∩ s) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
    exact mem_iUnion.mpr ⟨i,x,⟨hi,hx⟩,rfl⟩
  rw [← ENNReal.tsum_mul_left]
  refine (measure_mono hu).trans ((measure_iUnion_le _).trans ?_)
  apply ENNReal.tsum_le_tsum
  intro i
  refine (Real.volume_le_diam _).trans (Metric.ediam_image_le_iff.mpr ?_)
  intro x hx y hy
  refine (hg hx.2 hy.2).trans (mul_le_mul' (by simp) ?_)
  exact (Metric.ediam_le_iff.mp (length (t i)) x hx.1 y hy.1)

theorem ae {f : ℝ → ℝ} {P : ℝ → Prop} (hp : ∀ᵐ y ∂volume, P y)
    (hf : ContDiffOn ℝ 1 f (uIcc c d)) (hs : MapsTo g (uIcc a b) (uIcc c d))
    (hi : LeftInvOn f g (uIcc a b)) :
    ∀ᵐ x ∂volume, x ∈ uIcc a b → P (g x) := by
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hz : volume ({y | ¬ P y} ∩ uIcc c d) = 0 :=
    measure_mono_null inter_subset_left (ae_iff.mp hp)
  apply ae_iff.mpr
  refine measure_mono_null ?_ (image_zero (hK.mono inter_subset_right) hz)
  intro x hx
  have hu := not_imp.mp hx
  exact ⟨g x,⟨hu.2,hs hu.1⟩,hi hu.1⟩

def shift (ρ x : ℝ) := 1 - ρ + ρ*x

variable {ρ x : ℝ}

theorem shift_zero (ρ : ℝ) : shift ρ 0 = 1-ρ := by simp [shift]
theorem shift_one (ρ : ℝ) : shift ρ 1 = 1 := by simp [shift]

theorem shift_mem (hρ : 0 < ρ) (hl : ρ ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) :
    shift ρ x ∈ Icc (0:ℝ) 1 := by
  unfold shift
  exact ⟨add_nonneg (sub_nonneg.mpr hl) (mul_nonneg hρ.le hx.1),
    by linarith only [mul_le_mul_of_nonneg_left hx.2 hρ.le]⟩

theorem shift_pos (hρ : 0 < ρ) (hl : ρ ≤ 1) (hx : x ∈ Ioc (0:ℝ) 1) :
    shift ρ x ∈ Ioc (0:ℝ) 1 :=
  ⟨add_pos_of_nonneg_of_pos (sub_nonneg.mpr hl) (mul_pos hρ hx.1),
    (shift_mem hρ hl (Ioc_subset_Icc_self hx)).2⟩

private theorem maps (hρ : 0 < ρ) (hl : ρ ≤ 1) :
    MapsTo (shift ρ) (uIcc (0:ℝ) 1) (uIcc (0:ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  exact fun _ => shift_mem hρ hl

theorem shift_ac {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hρ : 0 < ρ) (hl : ρ ≤ 1) :
    AbsolutelyContinuousOnInterval (fun x => f (shift ρ x)) 0 1 := by
  refine ac hf (ContDiffOn.absolutelyContinuousOnInterval ?_) (.inl ?_) (maps hρ hl)
  · unfold shift
    fun_prop
  exact fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h hρ.le) _

theorem shift_ae {P : ℝ → Prop} (hp : ∀ᵐ y ∂volume, y ∈ Ioc (0:ℝ) 1 → P y)
    (hρ : 0 < ρ) (hl : ρ ≤ 1) : ∀ᵐ x ∂volume, x ∈ Ioc (0:ℝ) 1 → P (shift ρ x) := by
  have hi : LeftInvOn (fun y => (y-(1-ρ))/ρ) (shift ρ) (uIcc (0:ℝ) 1) := by
    intro t _
    simp [shift,hρ.ne']
  filter_upwards [ae hp (by simp only [div_eq_mul_inv]; fun_prop) (maps hρ hl) hi] with t ht ht'
  exact ht (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self ht')
    (shift_pos hρ hl ht')

theorem shift_deriv (ρ x : ℝ) : HasDerivAt (shift ρ) ρ x := by
  unfold shift
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul ρ).const_add (1-ρ))

end
end Grinshpan.Flow.Radial.Clock
