import Conjectures.SimmonsWeissHausdorff.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Prod

/-!
# `SL₂(ℤ)` is a lattice in `SL₂(ℝ)`

Haar measure on `SL₂(ℝ)` is obtained from Lebesgue measure on the cone of `2 × 2` matrices
with determinant in `(0, 1]`; the set of reduced bases has finite measure.
-/

open Filter Topology MeasureTheory Matrix
open scoped ENNReal MatrixGroups

namespace SimmonsWeissHausdorff

/-- A `2 × 2` matrix as its two columns. -/
abbrev Cols := (ℝ × ℝ) × (ℝ × ℝ)

def cdet (m : Cols) : ℝ := m.1.1 * m.2.2 - m.2.1 * m.1.2

lemma continuous_cdet : Continuous cdet := by unfold cdet; fun_prop

/-- The unimodular matrix proportional to `m`, when `det m > 0`. -/
noncomputable def toSL (m : Cols) : G2 :=
  if h : 0 < cdet m then
    (⟨!![m.1.1 / √(cdet m), m.2.1 / √(cdet m); m.1.2 / √(cdet m), m.2.2 / √(cdet m)], by
      have hs : √(cdet m) ≠ 0 := (Real.sqrt_pos.2 h).ne'
      rw [det_fin_two_of]
      field_simp
      rw [Real.sq_sqrt h.le]
      rfl⟩ : G2)
  else 1

lemma toSL_coe {m : Cols} (h : 0 < cdet m) : (toSL m).1 =
    !![m.1.1 / √(cdet m), m.2.1 / √(cdet m); m.1.2 / √(cdet m), m.2.2 / √(cdet m)] := by
  exact congrArg Subtype.val (dite_eq_left h)

lemma continuous_toSL_restrict : Continuous fun m : {m : Cols | 0 < cdet m} => toSL m.1 := by
  refine SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.2 ?_
  have hs : ∀ m : {m : Cols | 0 < cdet m}, √(cdet m.1) ≠ 0 := fun m => (Real.sqrt_pos.2 m.2).ne'
  have hc : Continuous fun m : {m : Cols | 0 < cdet m} => √(cdet m.1) :=
    (continuous_cdet.comp continuous_subtype_val).sqrt
  have : Continuous fun m : {m : Cols | 0 < cdet m} =>
      !![m.1.1.1 / √(cdet m.1), m.1.2.1 / √(cdet m.1);
        m.1.1.2 / √(cdet m.1), m.1.2.2 / √(cdet m.1)] := by
    have d : ∀ f : Cols → ℝ, Continuous f →
        Continuous fun m : {m : Cols | 0 < cdet m} => f m.1 / √(cdet m.1) := fun f hf =>
      (hf.comp continuous_subtype_val).div hc hs
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact d (fun m => m.1.1) (by fun_prop)
    · exact d (fun m => m.2.1) (by fun_prop)
    · exact d (fun m => m.1.2) (by fun_prop)
    · exact d (fun m => m.2.2) (by fun_prop)
  exact this.congr fun m => (toSL_coe m.2).symm

def cone : Set Cols := {m | 0 < cdet m ∧ cdet m ≤ 1}

lemma measurableSet_cone : MeasurableSet cone :=
  (measurableSet_lt measurable_const continuous_cdet.measurable).inter
    (measurableSet_le continuous_cdet.measurable measurable_const)

instance : MeasurableSpace G2 := borel _

instance : BorelSpace G2 := ⟨rfl⟩

lemma measurable_toSL : Measurable toSL := by
  have hs : MeasurableSet {m : Cols | 0 < cdet m} :=
    measurableSet_lt measurable_const continuous_cdet.measurable
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · exact continuous_toSL_restrict.measurable
  · have : Set.domRestrict {m : Cols | 0 < cdet m}ᶜ toSL = fun _ => 1 := by
      funext m
      have h : ¬ 0 < cdet m.1 := m.2
      simp [Set.domRestrict, toSL, h]
    rw [this]
    exact measurable_const

/-- Haar measure on `SL₂(ℝ)`. -/
noncomputable def haarSL : Measure G2 := (volume.restrict cone).map toSL

instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Left multiplication on both columns. -/
def act (g : G2) (m : Cols) : Cols :=
  ((g.1 0 0 * m.1.1 + g.1 0 1 * m.1.2, g.1 1 0 * m.1.1 + g.1 1 1 * m.1.2),
    (g.1 0 0 * m.2.1 + g.1 0 1 * m.2.2, g.1 1 0 * m.2.1 + g.1 1 1 * m.2.2))

lemma cdet_act (g : G2) (m : Cols) : cdet (act g m) = cdet m := by
  have h := det_two g
  unfold cdet act
  linear_combination (m.1.1 * m.2.2 - m.2.1 * m.1.2) * h

lemma measurePreserving_act (g : G2) : MeasurePreserving (act g) volume volume := by
  set A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) g.1
    with hA
  have hdet : LinearMap.det A = 1 := by rw [hA, LinearMap.det_toLin]; exact g.2
  have h1 : MeasurePreserving A volume volume := by
    refine ⟨A.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact one_ne_zero),
      hdet]
    simp
  have h2 : act g = Prod.map A A := by
    funext m
    have : ∀ v : ℝ × ℝ, A v = (g.1 0 0 * v.1 + g.1 0 1 * v.2, g.1 1 0 * v.1 + g.1 1 1 * v.2) := by
      intro v
      rw [hA]
      conv_lhs => rw [Matrix.eta_fin_two g.1]
      exact Matrix.toLin_finTwoProd_apply _ _ _ _ _
    simp [act, Prod.map, this]
  rw [h2]
  exact h1.prod h1

lemma toSL_act (g : G2) {m : Cols} (h : 0 < cdet m) : toSL (act g m) = g * toSL m := by
  have h' : 0 < cdet (act g m) := by rwa [cdet_act]
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, toSL_coe h, toSL_coe h', cdet_act]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, act] <;> ring

instance : haarSL.IsMulLeftInvariant := by
  refine ⟨fun g => ?_⟩
  have hm : Measurable fun x : G2 => g * x := (continuous_const_mul g).measurable
  have hp := (measurePreserving_act g).restrict_preimage measurableSet_cone
  have hc : act g ⁻¹' cone = cone := by
    ext m
    simp [cone, cdet_act]
  rw [hc] at hp
  unfold haarSL
  rw [Measure.map_map hm measurable_toSL]
  conv_rhs => rw [← hp.map_eq, Measure.map_map measurable_toSL hp.measurable]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_cone] with m hm'
  exact (toSL_act g hm'.1).symm

/-- The columns of `m ∈ cone` are `√(det m)` times those of `toSL m`. -/
lemma cone_entries {m : Cols} (h : m ∈ cone) :
    m.1.1 = √(cdet m) * (toSL m).1 0 0 ∧ m.2.1 = √(cdet m) * (toSL m).1 0 1 ∧
      m.1.2 = √(cdet m) * (toSL m).1 1 0 ∧ m.2.2 = √(cdet m) * (toSL m).1 1 1 := by
  have hs : √(cdet m) ≠ 0 := (Real.sqrt_pos.2 h.1).ne'
  rw [toSL_coe h.1]
  simp [mul_div_cancel₀ _ hs]

instance : IsFiniteMeasureOnCompacts haarSL := by
  refine ⟨fun K hK => ?_⟩
  have hbd : ∀ i j : Fin 2, ∃ B : ℝ, ∀ g ∈ K, |g.1 i j| ≤ B := fun i j => by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_entry i j).continuousOn
    exact ⟨B, fun g hg => by simpa using hB g hg⟩
  choose B hB using hbd
  set M := ∑ i, ∑ j, |B i j| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBM : ∀ i j, B i j ≤ M := fun i j =>
    le_trans (le_abs_self _) (le_trans (Finset.single_le_sum (f := fun j => |B i j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) (Finset.single_le_sum
      (f := fun i => ∑ j, |B i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)))
  rw [haarSL, Measure.map_apply measurable_toSL hK.isClosed.measurableSet,
    Measure.restrict_apply (measurable_toSL hK.isClosed.measurableSet)]
  have hsub : toSL ⁻¹' K ∩ cone ⊆ Metric.closedBall 0 M := by
    rintro m ⟨hm, hc⟩
    have h1 : √(cdet m) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact hc.2
    have key : ∀ i j, |√(cdet m) * (toSL m).1 i j| ≤ M := by
      intro i j
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) h1) ?_
      exact le_trans (hB i j _ hm) (hBM i j)
    obtain ⟨e1, e2, e3, e4⟩ := cone_entries hc
    rw [mem_closedBall_zero_iff]
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨⟨by rw [e1]; exact key 0 0, by rw [e3]; exact key 1 0⟩,
      by rw [e2]; exact key 0 1, by rw [e4]; exact key 1 1⟩
  exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top

instance : haarSL.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨g, hg⟩ => ?_⟩
  set V : Set Cols := {m | 0 < cdet m ∧ cdet m < 1 ∧ toSL m ∈ U} with hV
  have hVo : IsOpen V := by
    have h1 : IsOpen {m : Cols | 0 < cdet m} := isOpen_lt continuous_const continuous_cdet
    have h2 := h1.isOpenMap_subtype_val _ (hU.preimage continuous_toSL_restrict)
    have : V = (Subtype.val '' ((fun m : {m : Cols | 0 < cdet m} => toSL m.1) ⁻¹' U))
        ∩ {m | cdet m < 1} := by
      ext m
      constructor
      · rintro ⟨a, b, c⟩
        exact ⟨⟨⟨m, a⟩, c, rfl⟩, b⟩
      · rintro ⟨⟨x, hx, rfl⟩, b⟩
        exact ⟨x.2, b, hx⟩
    rw [this]
    exact h2.inter (isOpen_lt continuous_cdet continuous_const)
  set m : Cols := ((g.1 0 0 / 2, g.1 1 0 / 2), (g.1 0 1 / 2, g.1 1 1 / 2)) with hm
  have hdm : cdet m = 1 / 4 := by
    have := det_two g
    simp only [cdet, hm]
    linear_combination (1 / 4 : ℝ) * this
  have hsq : √(cdet m) = 1 / 2 := by
    rw [hdm, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htm : toSL m = g := by
    refine Subtype.ext ?_
    rw [toSL_coe (by rw [hdm]; norm_num), hsq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hm]
  have hmV : m ∈ V := ⟨by rw [hdm]; norm_num, by rw [hdm]; norm_num, by rw [htm]; exact hg⟩
  have hpos := hVo.measure_pos volume ⟨m, hmV⟩
  have hsub : V ⊆ toSL ⁻¹' U ∩ cone := fun x hx => ⟨hx.2.2, hx.1, hx.2.1.le⟩
  rw [haarSL, Measure.map_apply measurable_toSL hU.measurableSet,
    Measure.restrict_apply (measurable_toSL hU.measurableSet)]
  exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne'

instance : haarSL.IsHaarMeasure where

lemma isClosed_reduced : IsClosed {g : G2 | Reduced g} := by
  have h := fun i j => continuous_entry i j
  refine IsClosed.and (isClosed_le ?_ ?_) (isClosed_le ?_ ?_)
  · exact (((h 0 0).mul (h 0 1)).add ((h 1 0).mul (h 1 1))).abs
  · exact (((h 0 0).pow 2).add ((h 1 0).pow 2)).div_const 2
  · exact ((h 0 0).pow 2).add ((h 1 0).pow 2)
  · exact ((h 0 1).pow 2).add ((h 1 1).pow 2)

lemma haarSL_reduced_lt_top : haarSL {g : G2 | Reduced g} < ⊤ := by
  set r : ℝ × ℝ → ℝ := fun v => v.1 ^ 2 + v.2 ^ 2 with hr
  set T : Set Cols := {m | |m.1.1 * m.2.1 + m.1.2 * m.2.2| ≤ r m.1 / 2 ∧ r m.1 ≤ 2 ∧
    0 < cdet m ∧ cdet m ≤ 1} with hT
  have hsub : toSL ⁻¹' {g : G2 | Reduced g} ∩ cone ⊆ T := by
    rintro m ⟨hm, hc⟩
    have hred : Reduced (toSL m) := hm
    obtain ⟨b1, -⟩ := reduced_bounds _ hred
    obtain ⟨e1, e2, e3, e4⟩ := cone_entries hc
    have hs2 : √(cdet m) ^ 2 = cdet m := Real.sq_sqrt hc.1.le
    have er : r m.1 = cdet m * ((toSL m).1 0 0 ^ 2 + (toSL m).1 1 0 ^ 2) := by
      simp only [hr]
      rw [e1, e3]
      linear_combination ((toSL m).1 0 0 ^ 2 + (toSL m).1 1 0 ^ 2) * hs2
    have ei : m.1.1 * m.2.1 + m.1.2 * m.2.2
        = cdet m * ((toSL m).1 0 0 * (toSL m).1 0 1 + (toSL m).1 1 0 * (toSL m).1 1 1) := by
      conv_rhs => rw [← hs2]
      rw [e1, e2, e3, e4, hs2]
      linear_combination ((toSL m).1 0 0 * (toSL m).1 0 1
        + (toSL m).1 1 0 * (toSL m).1 1 1) * hs2
    refine ⟨?_, ?_, hc⟩
    · rw [ei, er, abs_mul, abs_of_pos hc.1, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hred.1 hc.1.le
    · rw [er]
      refine le_trans (mul_le_of_le_one_left ?_ hc.2) b1
      positivity
  have hTm : MeasurableSet T := by
    have hr' : Measurable fun m : Cols => r m.1 := by simp only [hr]; fun_prop
    refine (measurableSet_le (by fun_prop) (hr'.div_const 2)).inter
      ((measurableSet_le hr' measurable_const).inter measurableSet_cone)
  have hbox : ∀ v : ℝ × ℝ, volume (Prod.mk v ⁻¹' T)
      ≤ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2).indicator (fun _ => 1) v := by
    intro v
    by_cases hv : r v ≤ 2 ∧ r v ≠ 0
    swap
    · have : Prod.mk v ⁻¹' T = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun w hw => ?_
        obtain ⟨-, h2, h3, -⟩ := hw
        refine hv ⟨h2, fun h0 => ?_⟩
        have h0' : v.1 ^ 2 + v.2 ^ 2 = 0 := h0
        have a : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        have b : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        simp [cdet, a, b] at h3
      rw [this]
      simp
    obtain ⟨h2, h0⟩ := hv
    have hr0 : 0 < r v := lt_of_le_of_ne (by simp only [hr]; positivity) (Ne.symm h0)
    have hmem : v ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2 := by
      have h2' : v.1 ^ 2 + v.2 ^ 2 ≤ 2 := h2
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    rw [Set.indicator_of_mem hmem]
    set f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
      Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![v.1, v.2; -v.2, v.1] with hf
    have hdet : LinearMap.det f = r v := by
      rw [hf, LinearMap.det_toLin, det_fin_two_of]
      simp only [hr]
      ring
    have happ : ∀ w : ℝ × ℝ, f w = (v.1 * w.1 + v.2 * w.2, -v.2 * w.1 + v.1 * w.2) := fun w =>
      Matrix.toLin_finTwoProd_apply _ _ _ _ _
    have hs : Prod.mk v ⁻¹' T ⊆ f ⁻¹' (Set.Icc (-(r v / 2)) (r v / 2) ×ˢ Set.Ioc 0 1) := by
      intro w hw
      obtain ⟨h1, -, h3, h4⟩ := hw
      rw [Set.mem_preimage, happ]
      have e : -v.2 * w.1 + v.1 * w.2 = cdet (v, w) := by unfold cdet; ring
      exact ⟨abs_le.1 h1, by rw [e]; exact ⟨h3, h4⟩⟩
    refine le_trans (measure_mono hs) ?_
    rw [Measure.addHaar_preimage_linearMap volume (by rw [hdet]; exact h0), hdet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc,
      abs_inv, abs_of_pos hr0, sub_zero, ENNReal.ofReal_one, mul_one,
      show r v / 2 - -(r v / 2) = r v by ring, ← ENNReal.ofReal_mul (inv_nonneg.2 hr0.le),
      inv_mul_cancel₀ h0, ENNReal.ofReal_one]
  rw [haarSL, Measure.map_apply measurable_toSL isClosed_reduced.measurableSet,
    Measure.restrict_apply (measurable_toSL isClosed_reduced.measurableSet)]
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
  refine lt_of_le_of_lt (lintegral_mono hbox) ?_
  rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), setLIntegral_one]
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

/-- `SL₂(ℤ)` is a lattice in `SL₂(ℝ)`. -/
theorem isLatticeSL_Lam : IsLatticeSL Lam := by
  refine ⟨inferInstance, haarSL, inferInstance, {g | Reduced g}, isClosed_reduced.measurableSet,
    fun g => ?_, haarSL_reduced_lt_top⟩
  obtain ⟨γ, hγ⟩ := exists_reduced g
  exact ⟨ι γ, ⟨γ, rfl⟩, hγ⟩

end SimmonsWeissHausdorff
