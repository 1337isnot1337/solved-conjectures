import Conjectures.NonpowerWordMergerCriterion

/-! Transferring an identity along transformations converging to the
identity. Uniform absolute continuity of their laws suffices. Closed
subsets of measurable events avoid any continuity assumption on a density. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.WeaklyRegular] {T : ℕ → X → X}

def SmallPreimages (μ : Measure X) (T : ℕ → X → X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ s, MeasurableSet s →
    μ s < δ → ∀ k, μ (T k ⁻¹' s) ≤ ε

theorem recurrent_event (hp : SmallPreimages μ T)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun k => T k x) atTop (𝓝 x)) {E : Set X} (he : MeasurableSet E) :
    ∀ᵐ x ∂μ, (∀ k, T k x ∈ E) → x ∈ E := by
  rw [ae_iff]
  by_contra hn
  let A := {x | ¬ ((∀ k, T k x ∈ E) → x ∈ E)}
  obtain ⟨ε,hε,hA⟩ := exists_between (show 0 < μ A from pos_iff_ne_zero.mpr hn)
  obtain ⟨δ,hδ,hp'⟩ := hp ε hε
  obtain ⟨F,hFE,hF,hfew⟩ := he.exists_isClosed_sdiff_lt (measure_ne_top μ E) hδ.ne'
  let D (n : ℕ) := {x | ∀ k ≥ n, T k x ∈ E \ F}
  have hD : Monotone D := fun _ _ h _ hx k hk => hx k (h.trans hk)
  have ha : A ≤ᵐ[μ] ⋃ n, D n := by
    filter_upwards [ht] with x hx
    intro h
    change ¬ ((∀ k, T k x ∈ E) → x ∈ E) at h
    have hb := not_imp.mp h
    have hc : x ∈ Fᶜ := fun hh => hb.2 (hFE hh)
    obtain ⟨n,hn⟩ := eventually_atTop.mp (hx.eventually (hF.isOpen_compl.mem_nhds hc))
    exact Set.mem_iUnion.mpr ⟨n,fun k hk => ⟨hb.1 k,hn k hk⟩⟩
  apply hA.not_ge
  refine (measure_mono_ae ha).trans ?_
  rw [hD.measure_iUnion]
  exact iSup_le fun n => (measure_mono (show D n ⊆ T n ⁻¹' (E \ F) from
    fun _ h => h n le_rfl)).trans (hp' _ (he.diff hF.measurableSet) hfew n)

theorem tail_transfer (hp : SmallPreimages μ T)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun k => T k x) atTop (𝓝 x))
    {a b : X → ℝ≥0∞} (hb : Measurable b) (h : ∀ᵐ x ∂μ, ∀ k, a x = b (T k x)) :
    a =ᵐ[μ] b := by
  let v := fun q : ℚ => ((q : ℝ).toNNReal : ℝ≥0∞)
  have he (s : Set ℝ≥0∞) (hs : MeasurableSet s) :
      ∀ᵐ x ∂μ, a x ∈ s → b x ∈ s := by
    filter_upwards [h,recurrent_event hp ht (hb hs)] with x hx hy
    exact fun ha => hy (fun k => show b (T k x) ∈ s from hx k ▸ ha)
  have hlo := ae_all_iff.mpr (fun q => he (Set.Iio (v q)) measurableSet_Iio)
  have hhi := ae_all_iff.mpr (fun q => he (Set.Ioi (v q)) measurableSet_Ioi)
  filter_upwards [hlo,hhi] with x hl hh
  rcases lt_trichotomy (a x) (b x) with hab | hab | hab
  · obtain ⟨q,_,h1,h2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hab
    exact (h2.not_gt (hl q h1)).elim
  · exact hab
  obtain ⟨q,_,h1,h2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hab
  exact (h1.not_gt (hh q h2)).elim

end
end FerayNonpower
