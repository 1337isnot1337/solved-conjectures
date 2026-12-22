import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Conjectures.BukhRate.Sample

/-!
# Measurable avoiding sets from random fields

The positivity set of a sample of a random field without correlations at the forbidden distances
has no forbidden pair outside a null set. Its density-one points form an avoiding set. By the
reverse Fatou inequality some sample has upper density at least the mean of the field.
-/

noncomputable section

open Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace BukhRate

variable {d : ℕ}

/-- The centred cube of half side `R`. -/
def cube (d : ℕ) (R : ℝ) : Set (Eu d) := {x | ∀ i, |x i| ≤ R}

theorem cube_eq (R : ℝ) : cube d R =
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.pi Set.univ fun _ => Set.Icc (-R) R := by
  ext x
  simp only [cube, Set.mem_ofPred_eq, abs_le, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left, Set.mem_Icc]
  rfl

theorem measurableSet_cube (R : ℝ) : MeasurableSet (cube d R) := by
  rw [cube_eq]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

theorem volume_cube {R : ℝ} (hR : 0 ≤ R) : volume (cube d R) = ENNReal.ofReal ((2 * R) ^ d) := by
  rw [cube_eq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith)]
  congr 2
  ring

theorem volume_real_cube {R : ℝ} (hR : 0 ≤ R) : volume.real (cube d R) = (2 * R) ^ d := by
  rw [measureReal_def, volume_cube hR, ENNReal.toReal_ofReal (by positivity)]

theorem volume_cube_ne_top (R : ℝ) : volume (cube d R) ≠ ∞ := by
  rcases le_total 0 R with h | h
  · rw [volume_cube h]
    exact ENNReal.ofReal_ne_top
  · refine ne_top_of_le_ne_top (b := volume (cube d 0)) ?_ (measure_mono fun x hx i => (hx i).trans h)
    rw [volume_cube le_rfl]
    exact ENNReal.ofReal_ne_top

/-- The proportion of a centred cube occupied by a set. -/
def dens (S : Set (Eu d)) (R : ℝ) : ℝ := volume.real (S ∩ cube d R) / volume.real (cube d R)

theorem dens_nonneg (S : Set (Eu d)) (R : ℝ) : 0 ≤ dens S R := by unfold dens; positivity

theorem dens_le_one (S : Set (Eu d)) (R : ℝ) : dens S R ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono Set.inter_subset_right (volume_cube_ne_top R)) (by positivity)

/-- The upper density of a set, over centred cubes. -/
def upperDensity (S : Set (Eu d)) : ℝ := limsup (dens S) atTop

theorem dens_bdd (S : Set (Eu d)) : IsBoundedUnder (· ≤ ·) atTop (dens S) :=
  ⟨1, eventually_map.mpr (.of_forall (dens_le_one S))⟩

theorem dens_cobdd (S : Set (Eu d)) : IsCoboundedUnder (· ≤ ·) atTop (dens S) :=
  IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (.of_forall (dens_nonneg S))⟩

theorem upperDensity_le_one (S : Set (Eu d)) : upperDensity S ≤ 1 :=
  limsup_le_of_le (dens_cobdd S) (.of_forall (dens_le_one S))

theorem le_upperDensity {S : Set (Eu d)} {a : ℝ} (h : ∀ c < a, ∃ᶠ R in atTop, c ≤ dens S R) :
    a ≤ upperDensity S :=
  le_of_forall_lt_imp_le_of_dense fun c hc => le_limsup_of_frequently_le (h c hc) (dens_bdd S)

theorem frequently_lt_dens {S : Set (Eu d)} {c : ℝ} (h : c < upperDensity S) :
    ∃ᶠ R in atTop, c < dens S R := frequently_lt_of_lt_limsup (dens_cobdd S) h

theorem upperDensity_le {S : Set (Eu d)} {c : ℝ} (h : ∀ᶠ R in atTop, dens S R ≤ c) :
    upperDensity S ≤ c := limsup_le_of_le (dens_cobdd S) h

/-- Density-one points of a set with almost no pairs at a dense set of displacements avoid all
the limiting distances. -/
theorem exists_avoiding_subset (D : Set ℝ) (A : Set (Eu d)) (hA : MeasurableSet A) (Z : Set (Eu d))
    (hZ : {z : Eu d | ‖z‖ ∈ D} ⊆ closure Z) (h : ∀ z ∈ Z, volume {x | x ∈ A ∧ x + z ∈ A} = 0) :
    ∃ S ⊆ A, MeasurableSet S ∧ Avoids D S ∧ volume (A \ S) = 0 := by
  let G : Set (Eu d) := {x | Tendsto (fun r => volume (A ∩ closedBall x r) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 1)}
  have hG : volume (A ∩ Gᶜ) = 0 := by
    have h1 := (ae_restrict_iff' hA).mp
      (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (Eu d)) A)
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp h1)
    exact fun h2 => hx.2 (h2 hx.1)
  let N := toMeasurable volume (A ∩ Gᶜ)
  refine ⟨A \ N, Set.sdiff_subset, hA.diff (measurableSet_toMeasurable _ _), ?_, ?_⟩
  · intro x hx y hy hxy
    have hgood (w : Eu d) (hw : w ∈ A \ N) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        3 / 4 < volume.real (A ∩ closedBall w r) / volume.real (closedBall w r) := by
      have hwG : w ∈ G := by
        by_contra hc
        exact hw.2 (subset_toMeasurable _ _ ⟨hw.1, hc⟩)
      have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hwG
      rw [ENNReal.toReal_one] at h1
      filter_upwards [h1.eventually_const_lt (show (3 / 4 : ℝ) < 1 by norm_num)] with r hr
      simp only [Function.comp_apply, ENNReal.toReal_div, ← measureReal_def] at hr
      exact hr
    obtain ⟨r, ⟨h1, h2⟩, hr⟩ :=
      (((hgood x hx).and (hgood y hy)).and self_mem_nhdsWithin).exists
    have hr0 : (0 : ℝ) < r := hr
    let κ := volume.real (ball (0 : Eu d) 1)
    have hκ : 0 < κ :=
      ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    have hvol (w : Eu d) (s : ℝ) (hs : 0 ≤ s) : volume.real (closedBall w s) = s ^ d * κ := by
      rw [measureReal_def, Measure.addHaar_closedBall _ _ hs, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin]
      rfl
    have hp : 0 < r ^ d := by positivity
    obtain ⟨η, h3, hη⟩ : ∃ η : ℝ, (r + η) ^ d < 3 / 2 * r ^ d ∧ 0 < η := by
      have h4 : Tendsto (fun η : ℝ => (r + η) ^ d) (𝓝[>] 0) (𝓝 (r ^ d)) := by
        have h5 : Continuous fun η : ℝ => (r + η) ^ d := by fun_prop
        have h6 := h5.tendsto 0
        rw [add_zero] at h6
        exact h6.mono_left nhdsWithin_le_nhds
      exact ((h4.eventually_lt_const (show r ^ d < 3 / 2 * r ^ d by linarith)).and
        self_mem_nhdsWithin).exists
    have hz : y - x ∈ closure Z := hZ (by
      change ‖y - x‖ ∈ D
      rwa [← dist_eq_norm, dist_comm])
    obtain ⟨z, hzZ, hzd⟩ := Metric.mem_closure_iff.mp hz η hη
    let E₁ := A ∩ closedBall x r
    let E₂ := (fun w => w + z) ⁻¹' (A ∩ closedBall y r)
    have hE₂ : MeasurableSet E₂ :=
      (measurable_add_const z) (hA.inter measurableSet_closedBall)
    have hsub : E₁ ∪ E₂ ⊆ closedBall x (r + η) := by
      rintro w (hw | hw)
      · exact closedBall_subset_closedBall (by linarith) hw.2
      · have h4 : ‖w + z - y‖ ≤ r := by simpa [dist_eq_norm] using hw.2
        rw [mem_closedBall, dist_eq_norm]
        calc ‖w - x‖ = ‖(w + z - y) + (y - x - z)‖ := by congr 1; abel
          _ ≤ r + η := (norm_add_le _ _).trans (by
              gcongr
              rw [← dist_eq_norm]
              exact hzd.le)
    have hint : volume.real (E₁ ∩ E₂) = 0 := by
      have h4 : E₁ ∩ E₂ ⊆ {x | x ∈ A ∧ x + z ∈ A} := fun w hw => ⟨hw.1.1, hw.2.1⟩
      rw [measureReal_def, measure_mono_null h4 (h z hzZ), ENNReal.toReal_zero]
    have hfin₁ : volume E₁ ≠ ∞ := (measure_mono Set.inter_subset_right).trans_lt
      measure_closedBall_lt_top |>.ne
    have hE₂' : volume E₂ = volume (A ∩ closedBall y r) := measure_preimage_add_right _ _ _
    have hfin₂ : volume E₂ ≠ ∞ := by
      rw [hE₂']
      exact ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
    have hadd := measureReal_union_add_inter (μ := (volume : Measure (Eu d))) (s := E₁) hE₂ hfin₁ hfin₂
    have hle : volume.real (E₁ ∪ E₂) ≤ (r + η) ^ d * κ := by
      rw [← hvol x _ (by linarith)]
      exact measureReal_mono hsub measure_closedBall_lt_top.ne
    have h5 : volume.real E₂ = volume.real (A ∩ closedBall y r) := by
      rw [measureReal_def, hE₂', measureReal_def]
    rw [hvol _ _ hr0.le, lt_div_iff₀ (by positivity)] at h1 h2
    have h6 : (r + η) ^ d * κ < 3 / 2 * r ^ d * κ := by gcongr
    rw [hint, h5] at hadd
    change volume.real (E₁ ∪ E₂) + 0 = volume.real (A ∩ closedBall x r) + _ at hadd
    linarith
  · refine measure_mono_null (fun x hx => ?_) ((measure_toMeasurable (A ∩ Gᶜ)).trans hG)
    by_contra hc
    exact hx.2 ⟨hx.1, hc⟩

/-- **Realization.** A random field without correlations at the forbidden distances yields a
measurable avoiding set of upper density at least its mean. -/
theorem IsField.exists_avoiding {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Eu d → Ω → ℝ} {φ : Eu d → ℝ} {a : ℝ} (hX : IsField ν X φ a) (D : Set ℝ)
    (hφ : ∀ z : Eu d, ‖z‖ ∈ D → φ z = 0) :
    ∃ S : Set (Eu d), MeasurableSet S ∧ Avoids D S ∧ a ≤ upperDensity S := by
  have := hX.prob
  have hsec (ω : Ω) : Measurable fun x => X x ω := hX.meas.comp measurable_prodMk_right
  have hsec' (x : Eu d) : Measurable fun ω => X x ω := hX.meas.comp measurable_prodMk_left
  obtain ⟨Z, hZsub, hZc, hZd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace {z : Eu d | ‖z‖ ∈ D}).exists_countable_dense_subset
  have hnull : ∀ᵐ ω ∂ν, ∀ z ∈ Z, volume {x | 0 < X x ω ∧ 0 < X (x + z) ω} = 0 := by
    rw [ae_ball_iff hZc]
    intro z hz
    have hm : Measurable fun p : Eu d × Ω => X p.1 p.2 * X (p.1 + z) p.2 :=
      hX.meas.mul (hX.meas.comp ((measurable_fst.add_const z).prodMk measurable_snd))
    have h1 : ∀ᵐ x ∂(volume : Measure (Eu d)), ∀ᵐ ω ∂ν, X x ω * X (x + z) ω = 0 := by
      refine .of_forall fun x => ?_
      have h2 := hX.cov x (x + z)
      rw [add_sub_cancel_left, hφ z (hZsub hz), integral_eq_zero_iff_of_nonneg
        (fun ω => mul_nonneg (hX.nonneg _ _) (hX.nonneg _ _))] at h2
      · exact h2
      · refine Integrable.of_bound ((hsec' x).mul (hsec' _)).aestronglyMeasurable 1
          (.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hX.nonneg _ _) (hX.nonneg _ _))]
        exact (mul_le_of_le_one_left (hX.nonneg _ _) (hX.le_one _ _)).trans (hX.le_one _ _)
    have h3 := (Measure.ae_ae_comm (p := fun x ω => X x ω * X (x + z) ω = 0)
      (hm (measurableSet_singleton 0))).mp h1
    filter_upwards [h3] with ω hω
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hω)
    exact (mul_pos hx.1 hx.2).ne'
  -- averages over cubes
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    (∫⁻ x in cube d (n + 1), ENNReal.ofReal (X x ω)) / volume (cube d (n + 1))
  have hQ0 (n : ℕ) : volume (cube d (n + 1)) ≠ 0 := by
    rw [volume_cube (by positivity), Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hf (n : ℕ) : Measurable (f n) := by
    refine Measurable.div_const ?_ _
    exact Measurable.lintegral_prod_left' (f := fun p : Eu d × Ω => ENNReal.ofReal (X p.1 p.2))
      hX.meas.ennreal_ofReal
  have hmean (n : ℕ) : ∫⁻ ω, f n ω ∂ν = ENNReal.ofReal a := by
    simp only [f, div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (hQ0 n)), lintegral_lintegral_swap
      (hX.meas.comp measurable_swap).ennreal_ofReal.aemeasurable]
    have h1 (x : Eu d) : ∫⁻ ω, ENNReal.ofReal (X x ω) ∂ν = ENNReal.ofReal a := by
      rw [← hX.mean x, ofReal_integral_eq_lintegral_ofReal _ (.of_forall (hX.nonneg x))]
      exact Integrable.of_bound (hsec' x).aestronglyMeasurable 1
        (.of_forall fun ω => by rw [Real.norm_of_nonneg (hX.nonneg _ _)]; exact hX.le_one _ _)
    simp only [h1, lintegral_const, Measure.restrict_apply_univ]
    rw [mul_assoc, ENNReal.mul_inv_cancel (hQ0 n) (volume_cube_ne_top _), mul_one]
  have hle (n : ℕ) (ω : Ω) : f n ω ≤ ENNReal.ofReal (dens {x | 0 < X x ω} (n + 1)) := by
    have hms : MeasurableSet {x | 0 < X x ω} := measurableSet_lt measurable_const (hsec ω)
    have hpos : 0 < volume.real (cube d (n + 1)) :=
      ENNReal.toReal_pos (hQ0 n) (volume_cube_ne_top _)
    rw [dens, ENNReal.ofReal_div_of_pos hpos,
      ofReal_measureReal (volume_cube_ne_top _),
      ofReal_measureReal (measure_ne_top_of_subset Set.inter_subset_right (volume_cube_ne_top _))]
    refine ENNReal.div_le_div_right ?_ _
    calc ∫⁻ x in cube d (n + 1), ENNReal.ofReal (X x ω)
        ≤ ∫⁻ x in cube d (n + 1), {x | 0 < X x ω}.indicator (fun _ => 1) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : 0 < X x ω
          · rw [Set.indicator_of_mem (show x ∈ {x | 0 < X x ω} from hx)]
            exact ENNReal.ofReal_le_one.mpr (hX.le_one _ _)
          · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hx)]
            exact zero_le
      _ = volume ({x | 0 < X x ω} ∩ cube d (n + 1)) := by
          rw [lintegral_indicator hms, setLIntegral_one, Measure.restrict_apply hms]
  have hone (n : ℕ) (ω : Ω) : f n ω ≤ 1 :=
    (hle n ω).trans (ENNReal.ofReal_le_one.mpr (dens_le_one _ _))
  have hfatou : ENNReal.ofReal a ≤ ∫⁻ ω, limsup (fun n => f n ω) atTop ∂ν := by
    have h1 := limsup_lintegral_le (μ := ν) (fun _ => 1) hf (fun n => .of_forall (hone n)) (by simp)
    simpa only [hmean, limsup_const] using h1
  have hint : ∫⁻ ω, limsup (fun n => f n ω) atTop ∂ν ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂ν) (by simp) (lintegral_mono fun ω => ?_)
    exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun n => hone n ω)
  obtain ⟨ω, hω, hlim⟩ := exists_notMem_null_lintegral_le hint (ae_iff.mp hnull)
  have hω' : ∀ z ∈ Z, volume {x | 0 < X x ω ∧ 0 < X (x + z) ω} = 0 := not_not.mp hω
  obtain ⟨S, hS, hSm, hSD, hS0⟩ := exists_avoiding_subset D {x | 0 < X x ω}
    (measurableSet_lt measurable_const (hsec ω)) Z hZd hω'
  refine ⟨S, hSm, hSD, le_upperDensity fun c hc => ?_⟩
  have hdens (R : ℝ) : dens S R = dens {x | 0 < X x ω} R := by
    unfold dens
    congr 1
    refine measureReal_congr ?_
    have h1 : S =ᵐ[volume] {x | 0 < X x ω} := by
      have h2 : S ≤ᵐ[volume] {x | 0 < X x ω} := Eventually.of_forall hS
      exact EventuallyLE.antisymm h2 (ae_le_set.mpr hS0)
    exact h1.inter (ae_eq_refl _)
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact Frequently.of_forall fun R => hc0.le.trans (dens_nonneg S R)
  · have h1 : ENNReal.ofReal c < limsup (fun n => f n ω) atTop :=
      ((ENNReal.ofReal_lt_ofReal_iff (hc0.trans_lt hc)).mpr hc).trans_le (hfatou.trans hlim)
    have h2 := frequently_lt_of_lt_limsup (by isBoundedDefault) h1
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine h3.frequently (h2.mono fun n hn => ?_)
    rw [hdens]
    have h4 := hn.trans_le (hle n ω)
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mp h4).le

/-- **Finite configurations against measurable sets.** For every number `c` either a finite
family gives the bound `c`, or some measurable avoiding set has upper density at least `c`. -/
theorem bound_or_exists (hd : 2 ≤ d) (D : Set ℝ) (hD : ∀ r ∈ D, 0 < r) (c : ℝ) :
    Bound d D c ∨ ∃ S : Set (Eu d), MeasurableSet S ∧ Avoids D S ∧ c ≤ upperDensity S := by
  by_cases h : Bound d D c
  · exact Or.inl h
  · obtain ⟨Ω, _, ν, X, φ, a, hX, hca, hφ⟩ := exists_field_of_not_bound hd D hD c h
    obtain ⟨S, h1, h2, h3⟩ := hX.exists_avoiding D hφ
    exact Or.inr ⟨S, h1, h2, hca.trans h3⟩

end BukhRate
