import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-!
# The Arista–Rivero uniqueness conjecture

Let `X` be a real Lévy process and `ζ` an independent lifetime, exponential of rate `q > 0` or
identically infinite when `q = 0`. Let `U` be the potential measure of `X` killed at `ζ` and
`I = ∫₀^ζ exp (X_s) ds`. For a probability measure `μ` on `(0, ∞)` consider

  (2) `∫₀^∞ g(t) μ((t, ∞)) dt = ∫ U(dy) e^y ∫ g(e^y x) μ(dx)`.

* `renewalEquation_law`: if `I` is almost surely finite, its law satisfies (2) for every
  nonnegative Borel function `g`.
* `law_eq_of_renewalEquation`: if `μ` satisfies (2) for `g(t) = z exp (-z t)`, `z > 0`, then `I` is
  almost surely finite and `μ` is its law.
* `exists_solution_iff`, `existsUnique_solution`: a probability solution exists exactly when `I` is
  almost surely finite, and it is then unique.
* `densityEquation_iff_renewalEquation`, `densityEquation_iff_law`, `densityEquation_unique`,
  `densityEquation_unique_unkilled`: the density equation (1) of Arista and Rivero, its equivalence
  with (2), and the uniqueness of its probability density solutions.
* `stability_formula`, `stability`, `stability_density`: the stability estimate for Laplace
  transforms.

The process is a genuine Lévy process (`IsLevyProcess`): independent and stationary increments,
start at zero and càdlàg paths, the last two almost surely. Joint measurability is derived from the
right continuity of the paths (`aemeasurable_uncurry`). The left limits are used only to know that
`∫₀^s exp (X_u) du` is finite for finite `s`. The Markov property at a fixed time is proved from
independent and stationary increments (`IsLevyProcess.indepFun_stop_shift`,
`IsLevyProcess.map_shift`). Integrals of nonnegative functions are lower Lebesgue integrals, so
`U` may have infinite mass and `I` may be infinite.

In the uniqueness proof the two sides of the cancellation are kept as sums of nonnegative terms
(`pot_cancel`), so no finiteness is needed there.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AristaRiveroUniqueness

noncomputable section

/-! ### Lebesgue measure on the half-line -/

/-- Lebesgue measure on the half-line `ℝ≥0` of times. -/
def leb : Measure ℝ≥0 := (volume : Measure ℝ).comap NNReal.toReal

lemma leb_eq_map : leb = (volume.restrict (Ici (0 : ℝ))).map Real.toNNReal := by
  have he : MeasurableEmbedding NNReal.toReal := MeasurableEmbedding.subtype_coe measurableSet_Ici
  ext s hs
  rw [leb, he.comap_apply, Measure.map_apply measurable_real_toNNReal hs,
    Measure.restrict_apply (measurable_real_toNNReal hs)]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨by simpa using hy, y.2⟩
  · rintro ⟨h1, h2⟩; exact ⟨x.toNNReal, h1, Real.coe_toNNReal x h2⟩

instance : SFinite leb := by rw [leb_eq_map]; infer_instance

/-- Integration over `ℝ≥0` is integration over the positive reals. -/
lemma lintegral_nnreal (h : ℝ → ℝ≥0∞) :
    ∫⁻ s, h s ∂leb = ∫⁻ t in Ioi (0 : ℝ), h t := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici]
  exact lintegral_subtype_comap (μ := (volume : Measure ℝ)) (measurableSet_Ici (a := (0 : ℝ))) h

/-- Lebesgue measure of an initial segment of the half-line. -/
lemma leb_Iio (s : ℝ≥0) : leb (Iio s) = (s : ℝ≥0∞) := by
  have h := lintegral_nnreal ((Iio (s : ℝ)).indicator 1)
  rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Real.volume_Ioo] at h
  rw [← lintegral_indicator_one measurableSet_Iio]
  simp only [sub_zero, ENNReal.ofReal_coe_nnreal] at h
  rw [← h]
  rfl

instance : NullSingletonClass leb where
  measure_singleton a := by
    have h := lintegral_nnreal (({(a : ℝ)} : Set ℝ).indicator 1)
    rw [lintegral_indicator_one (measurableSet_singleton _)] at h
    rw [← lintegral_indicator_one (measurableSet_singleton _)]
    have h0 : (volume.restrict (Ioi (0 : ℝ))) {(a : ℝ)} = 0 :=
      measure_singleton _
    rw [h0] at h
    rw [← h]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x = a <;> simp [hx]

/-- Shifting the time variable. -/
lemma lintegral_shift (s : ℝ≥0) (g : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ u, g (s + u) ∂leb = ∫⁻ t in Ici s, g t ∂leb := by
  have h1 := lintegral_nnreal (fun x ↦ g (s + x.toNNReal))
  have h2 := lintegral_nnreal ((Ici (s : ℝ)).indicator (fun x ↦ g x.toNNReal))
  simp only [Real.toNNReal_coe] at h1
  rw [h1, ← lintegral_indicator measurableSet_Ici]
  have e : (fun t ↦ (Ici s).indicator g t)
      = fun t : ℝ≥0 ↦ (Ici (s : ℝ)).indicator (fun x ↦ g x.toNNReal) t := by
    ext t; by_cases ht : s ≤ t <;> simp [ht]
  rw [e, h2, setLIntegral_congr Ioi_ae_eq_Ici, setLIntegral_congr Ioi_ae_eq_Ici,
    ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
  refine Eq.trans ?_ (lintegral_add_left_eq_self _ (s : ℝ))
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : 0 ≤ x
  · have : (0 : ℝ) ≤ s + x := by positivity
    simp [hx, this, Real.toNNReal_add]
  · by_cases h : (0 : ℝ) ≤ s + x
    · simp [h, hx]
    · simp [h, hx]

/-! ### Change of variable by the running integral -/

/-- For an atomless measure on the half-line that is finite on bounded intervals, the running mass
`s ↦ ν [0, s)` carries `ν` to Lebesgue measure on `[0, ν univ)`. -/
theorem lintegral_cumul {ν : Measure ℝ≥0} [NullSingletonClass ν] (hfin : ∀ s, ν (Iio s) ≠ ⊤)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, g (ν (Iio s)).toReal ∂ν = ∫⁻ a in {a : ℝ | 0 ≤ a ∧ ENNReal.ofReal a < ν univ}, g a := by
  set F : ℝ≥0 → ℝ := fun s ↦ (ν (Iio s)).toReal with hF
  have hmono : Monotone F := fun a b hab ↦
    ENNReal.toReal_mono (hfin b) (measure_mono (Iio_subset_Iio hab))
  have hFm : Measurable F := hmono.measurable
  have hSm : MeasurableSet {a : ℝ | 0 ≤ a ∧ ENNReal.ofReal a < ν univ} :=
    (measurableSet_Ici (a := (0 : ℝ))).inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hvol : ∀ c : ℝ, (volume.restrict {a : ℝ | 0 ≤ a ∧ ENNReal.ofReal a < ν univ}) (Iio c)
      = min (ENNReal.ofReal c) (ν univ) := by
    intro c
    rw [Measure.restrict_apply measurableSet_Iio]
    have hne : min (ENNReal.ofReal c) (ν univ) ≠ ⊤ := by simp
    have : Iio c ∩ {a : ℝ | 0 ≤ a ∧ ENNReal.ofReal a < ν univ}
        = Ico 0 (min (ENNReal.ofReal c) (ν univ)).toReal := by
      ext a
      simp only [mem_inter_iff, mem_Iio, mem_ofPred_eq, mem_Ico]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2 hne).1 (lt_min ?_ h3)⟩
        exact (ENNReal.ofReal_lt_ofReal_iff (h2.trans_lt h1)).2 h1
      · rintro ⟨h1, h2⟩
        have := (ENNReal.ofReal_lt_iff_lt_toReal h1 hne).2 h2
        rw [lt_min_iff] at this
        exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg h1).1 this.1, h1, this.2⟩
    rw [this, Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal hne]
  have hmap : ∀ c : ℝ, (ν.map F) (Iio c) = min (ENNReal.ofReal c) (ν univ) := by
    intro c
    rw [Measure.map_apply hFm measurableSet_Iio]
    rcases le_or_gt c 0 with hc | hc
    · have : F ⁻¹' Iio c = ∅ := by
        ext s; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
        exact hc.trans ENNReal.toReal_nonneg
      simp [this, ENNReal.ofReal_of_nonpos hc]
    have hlt : ∀ s, F s < c ↔ ν (Iio s) < ENNReal.ofReal c := fun s ↦
      (ENNReal.lt_ofReal_iff_toReal_lt (hfin s)).symm
    have huniv : ∀ a : ℝ≥0, ν (Iio a) ≤ ν univ := fun a ↦ measure_mono (subset_univ _)
    by_cases hall : ∀ s, F s < c
    · have h1 : F ⁻¹' Iio c = univ := by ext s; simp [hall s]
      have h2 : ν univ ≤ ENNReal.ofReal c := by
        have : (univ : Set ℝ≥0) = ⋃ n : ℕ, Iio (n : ℝ≥0) := by
          ext x; simpa using exists_nat_gt x
        rw [this, Monotone.measure_iUnion]
        · exact iSup_le fun n ↦ ((hlt _).1 (hall _)).le
        · exact fun a b hab ↦ Iio_subset_Iio (by exact_mod_cast hab)
      rw [h1, min_eq_right h2]
    · push Not at hall
      set T := {s : ℝ≥0 | c ≤ F s} with hT
      have hTne : T.Nonempty := hall
      set a := sInf T with ha
      have hbdd : BddBelow T := OrderBot.bddBelow _
      have hIio : ∀ s < a, F s < c := fun s hs ↦ by
        by_contra h
        exact absurd (csInf_le hbdd (not_lt.1 h : s ∈ T)) (not_le.2 hs)
      have hgt : ∀ s, a < s → c ≤ F s := fun s hs ↦ by
        obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt hTne hs
        exact le_trans ht (hmono hts.le)
      have hle : ν (Iio a) ≤ ENNReal.ofReal c := by
        rcases eq_or_ne a 0 with h0 | h0
        · have : Iio a = ∅ := by rw [h0]; ext; simp
          simp [this]
        obtain ⟨u, hu1, hu2, hu3⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
        have : Iio a = ⋃ n : ℕ, Iio (u n) := by
          ext x
          simp only [mem_Iio, mem_iUnion]
          constructor
          · intro hx
            exact ((hu3.eventually (lt_mem_nhds hx)).exists)
          · rintro ⟨n, hn⟩; exact hn.trans (hu2 n).2
        rw [this, Monotone.measure_iUnion]
        · exact iSup_le fun n ↦ ((hlt _).1 (hIio _ (hu2 n).2)).le
        · exact fun i j hij ↦ Iio_subset_Iio (hu1.monotone hij)
      have hge : ENNReal.ofReal c ≤ ν (Iio a) := by
        rw [measure_congr (Iio_ae_eq_Iic (a := a) (μ := ν))]
        obtain ⟨u, hu1, hu2, hu3⟩ := exists_seq_strictAnti_tendsto' (show a < a + 1 by simp)
        have : Iic a = ⋂ n : ℕ, Iio (u n) := by
          ext x
          simp only [mem_Iic, mem_iInter, mem_Iio]
          constructor
          · intro hx n; exact hx.trans_lt (hu2 n).1
          · intro hx; exact ge_of_tendsto' hu3 fun n ↦ (hx n).le
        rw [this, Antitone.measure_iInter]
        · exact le_iInf fun n ↦ ENNReal.ofReal_le_of_le_toReal (hgt _ (hu2 n).1)
        · exact fun i j hij ↦ Iio_subset_Iio (hu1.antitone hij)
        · exact fun n ↦ measurableSet_Iio.nullMeasurableSet
        · exact ⟨0, hfin _⟩
      have heq := le_antisymm hle hge
      have h1 : ν (F ⁻¹' Iio c) = ν (Iio a) := by
        apply le_antisymm
        · rw [measure_congr (Iio_ae_eq_Iic (a := a) (μ := ν))]
          exact measure_mono fun s hs ↦ by
            by_contra h
            exact absurd (hgt s (not_le.1 h)) (not_le.2 hs)
        · exact measure_mono fun s hs ↦ hIio s hs
      rw [h1, min_eq_left (hge.trans (huniv a)), heq]
  have key : ν.map F = volume.restrict {a : ℝ | 0 ≤ a ∧ ENNReal.ofReal a < ν univ} := by
    refine Measure.ext_of_generateFrom_of_iUnion (range Iio) (fun n : ℕ ↦ Iio (n : ℝ)) ?_
      isPiSystem_Iio ?_ (fun n ↦ mem_range_self _) ?_ ?_
    · rw [← borel_eq_generateFrom_Iio]; exact BorelSpace.measurable_eq
    · ext x; simpa using exists_nat_gt x
    · intro n; rw [hmap]; simp
    · rintro _ ⟨c, rfl⟩; rw [hmap, hvol]
  rw [← key, lintegral_map hg hFm]

/-! ### The survival weight -/

/-- The extended exponential `c ↦ exp (-c)`, with value `0` at `∞`. -/
def en (c : ℝ≥0∞) : ℝ≥0∞ := if c = ⊤ then 0 else ENNReal.ofReal (Real.exp (-c.toReal))

lemma en_top : en ⊤ = 0 := by simp [en]

lemma en_ofReal {x : ℝ} (hx : 0 ≤ x) :
    en (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp (-x)) := by
  simp [en, ENNReal.toReal_ofReal hx]

lemma measurable_en : Measurable en :=
  Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

lemma en_le_one (c : ℝ≥0∞) : en c ≤ 1 := by
  unfold en; split_ifs
  · simp
  · exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by simp))

lemma en_ne_top (c : ℝ≥0∞) : en c ≠ ⊤ := ((en_le_one c).trans_lt ENNReal.one_lt_top).ne

lemma lintegral_Ioi_exp (m : ℝ) :
    ∫⁻ a in Ioi m, ENNReal.ofReal (Real.exp (-a)) = ENNReal.ofReal (Real.exp (-m)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi m)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_neg_Ioi]

/-- Total mass of the exponential law on `[0, M)`. -/
lemma lintegral_exp_add_en (M : ℝ≥0∞) :
    (∫⁻ a in {a : ℝ | 0 ≤ a ∧ ENNReal.ofReal a < M}, ENNReal.ofReal (Real.exp (-a))) + en M = 1 := by
  have h0 := lintegral_Ioi_exp 0
  rw [neg_zero, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_congr Ioi_ae_eq_Ici] at h0
  rcases eq_or_ne M ⊤ with rfl | hM
  · rw [en_top, ← h0]
    refine (add_zero _).trans ?_
    congr 2
    ext a; simp
  · have hs : {a : ℝ | 0 ≤ a ∧ ENNReal.ofReal a < M} = Ico 0 M.toReal := by
      ext a
      simp only [mem_ofPred_eq, mem_Ico, and_congr_right_iff]
      exact fun ha ↦ ENNReal.ofReal_lt_iff_lt_toReal ha hM
    rw [hs, en, ite_eq_right hM, ← lintegral_Ioi_exp, setLIntegral_congr Ioi_ae_eq_Ici, ← h0,
      ← Ico_union_Ici_eq_Ici (a := (0 : ℝ)) ENNReal.toReal_nonneg,
      lintegral_union measurableSet_Ici]
    exact disjoint_left.2 fun x hx hx' ↦ absurd hx.2 (not_lt.2 hx')

/-- The running integral of a rate `ρ` weighted by its survival factor. -/
theorem lintegral_survival {ρ : ℝ≥0 → ℝ≥0∞} (hρ : Measurable ρ)
    (hfin : ∀ s : ℝ≥0, ∫⁻ u in Iio s, ρ u ∂leb ≠ ⊤) (T : ℝ≥0∞) :
    ∫⁻ s in {s : ℝ≥0 | (s : ℝ≥0∞) < T}, ρ s * en (∫⁻ u in Iio s, ρ u ∂leb) ∂leb
      + en (∫⁻ s in {s : ℝ≥0 | (s : ℝ≥0∞) < T}, ρ s ∂leb) = 1 := by
  set B := {s : ℝ≥0 | (s : ℝ≥0∞) < T} with hB
  have hBm : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  set ν := (leb.restrict B).withDensity ρ with hν
  have hνs : ∀ s, ν (Iio s) = ∫⁻ u in Iio s ∩ B, ρ u ∂leb := fun s ↦ by
    rw [hν, withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hνB : ∀ s ∈ B, ν (Iio s) = ∫⁻ u in Iio s, ρ u ∂leb := fun s hs ↦ by
    rw [hνs, inter_eq_left.2]
    intro u hu
    exact lt_trans (ENNReal.coe_lt_coe.2 hu) hs
  have hf : ∀ s, ν (Iio s) ≠ ⊤ := fun s ↦ by
    rw [hνs]
    exact ((lintegral_mono_set inter_subset_left).trans_lt (hfin s).lt_top).ne
  have : NullSingletonClass ν := inferInstance
  have h := lintegral_cumul hf (g := fun a ↦ ENNReal.ofReal (Real.exp (-a))) (by fun_prop)
  have hun : ν univ = ∫⁻ s in B, ρ s ∂leb := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm : Measurable fun s ↦ ν (Iio s) :=
    Monotone.measurable fun a b hab ↦ measure_mono (Iio_subset_Iio hab)
  have h2 : ∫⁻ s in B, ρ s * en (∫⁻ u in Iio s, ρ u ∂leb) ∂leb
      = ∫⁻ s, ENNReal.ofReal (Real.exp (-(ν (Iio s)).toReal)) ∂ν := by
    have hm' : Measurable fun s ↦ ENNReal.ofReal (Real.exp (-(ν (Iio s)).toReal)) :=
      hm.ennreal_toReal.neg.exp.ennreal_ofReal
    conv_rhs => rw [hν]
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ hm']
    refine setLIntegral_congr_fun hBm fun s hs ↦ ?_
    simp only [Pi.mul_apply]
    rw [← hνB s hs, en, ite_eq_right (hf s)]
  rw [h2, h, ← hun]
  exact lintegral_exp_add_en _

/-- Integration along the remaining integral of a rate `ρ`, when the whole integral is finite. -/
theorem lintegral_remaining {ρ : ℝ≥0 → ℝ≥0∞} (hρ : Measurable ρ) {B : Set ℝ≥0}
    (hBm : MeasurableSet B) (hfin : ∫⁻ u in B, ρ u ∂leb ≠ ⊤) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s in B, ρ s * g (∫⁻ u in Ici s ∩ B, ρ u ∂leb).toReal ∂leb
      = ∫⁻ t in Ioo 0 (∫⁻ u in B, ρ u ∂leb).toReal, g t := by
  set ν := (leb.restrict B).withDensity ρ with hν
  have hνs : ∀ s, ν (Ici s) = ∫⁻ u in Ici s ∩ B, ρ u ∂leb := fun s ↦ by
    rw [hν, withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hun : ν univ = ∫⁻ s in B, ρ s ∂leb := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : IsFiniteMeasure ν := ⟨by rw [hun]; exact hfin.lt_top⟩
  have : NullSingletonClass ν := inferInstance
  set M := (ν univ).toReal with hM
  have h := lintegral_cumul (ν := ν) (fun s ↦ measure_ne_top _ _) (g := fun a ↦ g (M - a))
    (by fun_prop)
  have hm : Measurable fun s ↦ ν (Iio s) :=
    Monotone.measurable fun a b hab ↦ measure_mono (Iio_subset_Iio hab)
  have h2 : ∫⁻ s in B, ρ s * g (∫⁻ u in Ici s ∩ B, ρ u ∂leb).toReal ∂leb
      = ∫⁻ s, g (M - (ν (Iio s)).toReal) ∂ν := by
    have hm' : Measurable fun s ↦ g (M - (ν (Iio s)).toReal) :=
      hg.comp (measurable_const.sub hm.ennreal_toReal)
    conv_rhs => rw [hν]
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ hm']
    refine setLIntegral_congr_fun hBm fun s hs ↦ ?_
    simp only [Pi.mul_apply]
    rw [← hνs s, ← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) (measure_ne_top _ _)]
  rw [h2, h, ← hun]
  have hs : {a : ℝ | 0 ≤ a ∧ ENNReal.ofReal a < ν univ} = Ico 0 M := by
    ext a
    simp only [mem_ofPred_eq, mem_Ico, and_congr_right_iff]
    exact fun ha ↦ ENNReal.ofReal_lt_iff_lt_toReal ha (measure_ne_top _ _)
  rw [hs, ← lintegral_indicator measurableSet_Ico,
    setLIntegral_congr (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := M)),
    ← lintegral_indicator measurableSet_Ioc, ← lintegral_sub_left_eq_self _ M]
  refine lintegral_congr fun x ↦ ?_
  simp only [indicator, mem_Ico, mem_Ioc, sub_sub_cancel]
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### Uniqueness of the Laplace transform -/

lemma continuousOn_complexMGF_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    ContinuousOn (complexMGF id μ) {z : ℂ | z.re ≤ 0} := by
  unfold complexMGF
  refine continuousOn_of_dominated (bound := fun _ ↦ 1) (fun z _ ↦ by fun_prop) ?_
    (integrable_const _) (ae_of_all _ fun x ↦ by fun_prop)
  intro z hz
  filter_upwards [hμ] with x hx
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonpos_of_nonpos_of_nonneg hz hx

/-- A finite measure carried by the nonnegative reals is determined by its Laplace transform at
positive arguments. The analytic-continuation outline follows
`TauCeti.Measure.ext_of_mgf_eqOn_Iio` (Tau Ceti project, Apache 2.0). -/
theorem ext_of_laplace {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ t < 0, mgf id μ t = mgf id ν t) : μ = ν := by
  have hsub (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
      Iio (0 : ℝ) ⊆ interior (integrableExpSet id ρ) := by
    refine interior_maximal (fun t ht ↦ ?_) isOpen_Iio
    refine Integrable.of_bound (C := 1) (by fun_prop) ?_
    filter_upwards [hρ] with x hx
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) hx
  have hEq : EqOn (complexMGF id μ) (complexMGF id ν) {z : ℂ | z.re < 0} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := ((-1 : ℝ) : ℂ))
      (analyticOnNhd_complexMGF.mono fun z hz ↦ hsub μ hμ hz)
      (analyticOnNhd_complexMGF.mono fun z hz ↦ hsub ν hν hz)
      (convex_halfSpace_re_lt 0).isPreconnected (by simp) ?_
    have hfr : ∃ᶠ t : ℝ in 𝓝[≠] (-1), complexMGF id μ t = complexMGF id ν t := by
      refine Eventually.frequently ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
        with t ht
      rw [complexMGF_ofReal, complexMGF_ofReal, h t ht]
    refine Tendsto.frequently ?_ hfr
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto (-1)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using fun h' ↦ ht (by exact_mod_cast h')
  have hcl : EqOn (complexMGF id μ) (complexMGF id ν) {z : ℂ | z.re ≤ 0} := by
    refine hEq.of_subset_closure (continuousOn_complexMGF_nonneg hμ)
      (continuousOn_complexMGF_nonneg hν) (fun z hz ↦ le_of_lt (show z.re < 0 from hz)) ?_
    rw [Complex.closure_setOfPred_re_lt]
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact hcl (by simp)

/-! ### Lévy processes and the Markov property at a fixed time -/

/-- A real Lévy process on `(Ω, P)`: measurable random variables indexed by the half-line, starting
at zero almost surely, with independent and stationary increments, and with almost surely càdlàg
paths. -/
structure IsLevyProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    Prop where
  measurable : ∀ t, Measurable (X t)
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  indep : HasIndepIncrements X P
  stationary : ∀ s t, IdentDistrib (fun ω ↦ X (s + t) ω - X s ω) (X t) P P
  cadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω

/-- The path stopped at time `s`; it carries the information up to time `s`. -/
def stop (s : ℝ≥0) (x : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ := x (min u s)

/-- The increments of the path after time `s`. -/
def shift (s : ℝ≥0) (x : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ := x (s + u) - x s

lemma measurable_stop (s : ℝ≥0) : Measurable (stop s) :=
  .of_eval fun _ ↦ measurable_pi_apply _

lemma measurable_shift (s : ℝ≥0) : Measurable (shift s) :=
  .of_eval fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- A nonempty finite set of times is listed by a monotone sequence. -/
lemma exists_grid (F : Finset ℝ≥0) (hF : F.Nonempty) :
    ∃ (N : ℕ) (τ : ℕ → ℝ≥0), Monotone τ ∧ (∀ x ∈ F, ∃ m ≤ N, τ m = x) ∧ ∀ m, τ m ∈ F := by
  have hc : 0 < F.card := hF.card_pos
  refine ⟨F.card - 1, fun n ↦ F.orderEmbOfFin rfl ⟨min n (F.card - 1), by omega⟩, ?_, ?_, ?_⟩
  · intro a b hab
    refine (F.orderEmbOfFin rfl).monotone ?_
    simp only [Fin.mk_le_mk]; omega
  · intro x hx
    have : x ∈ Set.range (F.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨m, rfl⟩ := this
    have hm : (m : ℕ) ≤ F.card - 1 := Nat.le_sub_one_of_lt m.2
    refine ⟨m, hm, ?_⟩
    exact congrArg _ (Fin.ext (min_eq_left hm))
  · intro m; exact Finset.orderEmbOfFin_mem _ _ _

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma IsLevyProcess.measurable_path (hX : IsLevyProcess X P) : Measurable fun ω t ↦ X t ω :=
  .of_eval hX.measurable

/-- The increments after a fixed time are independent of the path up to that time. -/
theorem IsLevyProcess.indepFun_stop_shift (hX : IsLevyProcess X P) (s : ℝ≥0) :
    IndepFun (fun ω ↦ stop s fun t ↦ X t ω) (fun ω ↦ shift s fun t ↦ X t ω) P := by
  refine IndepFun.process_indepFun_process (X := fun u ω ↦ X (min u s) ω)
    (Y := fun u ω ↦ X (s + u) ω - X s ω) (fun _ ↦ hX.measurable _)
    (fun _ ↦ (hX.measurable _).sub (hX.measurable _)) fun I J ↦ ?_
  classical
  obtain ⟨N, τ, hτ, hτF, -⟩ := exists_grid
    ({0, s} ∪ (I.image (min · s) ∪ J.image (s + ·))) ⟨0, by simp⟩
  obtain ⟨m₀, -, hm₀⟩ := hτF 0 (by simp)
  have hτ0 : τ 0 = 0 := le_antisymm ((hτ (Nat.zero_le m₀)).trans hm₀.le) (zero_le)
  obtain ⟨k, hkN, hk⟩ := hτF s (by simp)
  have hp : ∀ i : I, ∃ m ≤ k, τ m = min i.1 s := fun i ↦ by
    obtain ⟨m, -, hm⟩ := hτF (min i.1 s) (by
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl ⟨i.1, i.2, rfl⟩))
    rcases le_total m k with h | h
    · exact ⟨m, h, hm⟩
    · refine ⟨k, le_rfl, le_antisymm ((hτ h).trans hm.le) ?_⟩
      rw [hk]; exact min_le_right _ _
  have hq : ∀ j : J, ∃ m, k ≤ m ∧ m ≤ N ∧ τ m = s + j.1 := fun j ↦ by
    obtain ⟨m, hmN, hm⟩ := hτF (s + j.1) (by
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr ⟨j.1, j.2, rfl⟩))
    rcases le_total k m with h | h
    · exact ⟨m, h, hmN, hm⟩
    · refine ⟨k, le_rfl, hkN, le_antisymm ?_ (hm.symm.le.trans (hτ h))⟩
      rw [hk]; exact le_self_add
  choose p hpk hp using hp
  choose q hkq hqN hq using hq
  set D : ℕ → Ω → ℝ := fun i ω ↦ X (τ (i + 1)) ω - X (τ i) ω with hD
  have hDi : iIndepFun D P := hX.indep.nat hτ
  have hDm : ∀ i, Measurable (D i) := fun i ↦ (hX.measurable _).sub (hX.measurable _)
  have hind := hDi.indepFun_finset (Finset.range k) (Finset.Ico k N)
    (Finset.disjoint_left.2 fun a ha hb ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega) hDm
  let φ : (Finset.range k → ℝ) → (I → ℝ) := fun d i ↦
    ∑ m ∈ Finset.range (p i), if h : m ∈ Finset.range k then d ⟨m, h⟩ else 0
  let ψ : (Finset.Ico k N → ℝ) → (J → ℝ) := fun d j ↦
    ∑ m ∈ Finset.Ico k (q j), if h : m ∈ Finset.Ico k N then d ⟨m, h⟩ else 0
  have hφ : Measurable φ := .of_eval fun i ↦
    Finset.measurable_sum _ fun m _ ↦ by
      split_ifs <;> fun_prop
  have hψ : Measurable ψ := .of_eval fun j ↦
    Finset.measurable_sum _ fun m _ ↦ by
      split_ifs <;> fun_prop
  refine (hind.comp hφ hψ).congr ?_ ?_
  · filter_upwards [hX.zero] with ω hω
    ext i
    simp only [Function.comp_apply, φ]
    rw [Finset.sum_congr rfl (g := fun m ↦ D m ω) fun m hm ↦ dite_eq_left (by
      have := hpk i; simp only [Finset.mem_range] at hm ⊢; omega)]
    simp only [hD]
    rw [Finset.sum_range_sub fun m ↦ X (τ m) ω, hτ0, hω, sub_zero, hp]
  · refine ae_of_all _ fun ω ↦ ?_
    ext j
    simp only [Function.comp_apply, ψ]
    rw [Finset.sum_congr rfl (g := fun m ↦ D m ω) fun m hm ↦ dite_eq_left (by
      have := hqN j; simp only [Finset.mem_Ico] at hm ⊢; omega)]
    simp only [hD]
    rw [Finset.sum_Ico_eq_sub _ (hkq j), Finset.sum_range_sub fun m ↦ X (τ m) ω,
      Finset.sum_range_sub fun m ↦ X (τ m) ω, hq, hk]
    ring

/-- The increments after a fixed time have the law of the whole process. -/
theorem IsLevyProcess.map_shift (hX : IsLevyProcess X P) (s : ℝ≥0) :
    P.map (fun ω ↦ shift s fun t ↦ X t ω) = P.map (fun ω t ↦ X t ω) := by
  refine (map_eq_iff_forall_finset_map_restrict_eq
    (X := fun u ω ↦ X (s + u) ω - X s ω) (Y := X)
    ((measurable_shift s).comp hX.measurable_path).aemeasurable
    hX.measurable_path.aemeasurable).2 fun I ↦ ?_
  classical
  obtain ⟨N, τ, hτ, hτF, -⟩ := exists_grid (insert 0 I) ⟨0, by simp⟩
  obtain ⟨m₀, -, hm₀⟩ := hτF 0 (by simp)
  have hτ0 : τ 0 = 0 := le_antisymm ((hτ (Nat.zero_le m₀)).trans hm₀.le) (zero_le)
  have hp : ∀ i : I, ∃ m ≤ N, τ m = i.1 := fun i ↦ hτF i.1 (by simp)
  choose p hpN hp using hp
  set D : Fin N → Ω → ℝ := fun i ω ↦ X (τ (i + 1)) ω - X (τ i) ω with hD
  set E : Fin N → Ω → ℝ := fun i ω ↦ X (s + τ (i + 1)) ω - X (s + τ i) ω with hE
  have hDi : iIndepFun D P := (hX.indep.nat hτ).precomp Fin.val_injective
  have hEi : iIndepFun E P :=
    (hX.indep.nat (t := fun n ↦ s + τ n) fun a b h ↦ add_le_add_right (hτ h) s).precomp
      Fin.val_injective
  have hDm : ∀ i, Measurable (D i) := fun i ↦ (hX.measurable _).sub (hX.measurable _)
  have hEm : ∀ i, Measurable (E i) := fun i ↦ (hX.measurable _).sub (hX.measurable _)
  have hlaw : P.map (fun ω i ↦ E i ω) = P.map (fun ω i ↦ D i ω) := by
    rw [hEi.map_fun_eq_pi_map fun i ↦ (hEm i).aemeasurable,
      hDi.map_fun_eq_pi_map fun i ↦ (hDm i).aemeasurable]
    congr 1
    ext i : 1
    have hle : τ i ≤ τ (i + 1) := hτ (Nat.le_succ _)
    have e1 := (hX.stationary (s + τ i) (τ (i + 1) - τ i)).map_eq
    have e2 := (hX.stationary (τ i) (τ (i + 1) - τ i)).map_eq
    rw [add_assoc, add_tsub_cancel_of_le hle] at e1
    rw [add_tsub_cancel_of_le hle] at e2
    exact e1.trans e2.symm
  let φ : (Fin N → ℝ) → (I → ℝ) := fun d i ↦
    ∑ m ∈ Finset.range (p i), if h : m < N then d ⟨m, h⟩ else 0
  have hφ : Measurable φ := .of_eval fun i ↦
    Finset.measurable_sum _ fun m _ ↦ by
      split_ifs <;> fun_prop
  have h1 : (fun ω ↦ I.restrict fun u ↦ X (s + u) ω - X s ω) = φ ∘ fun ω i ↦ E i ω := by
    ext ω i
    simp only [Function.comp_apply, φ, Finset.restrict]
    rw [Finset.sum_congr rfl (g := fun m ↦ X (s + τ (m + 1)) ω - X (s + τ m) ω)
      fun m hm ↦ dite_eq_left (by
        have := hpN i; simp only [Finset.mem_range] at hm ⊢; omega)]
    rw [Finset.sum_range_sub fun m ↦ X (s + τ m) ω, hτ0, hp, add_zero]
  have h2 : (fun ω ↦ I.restrict fun u ↦ X u ω) =ᵐ[P] φ ∘ fun ω i ↦ D i ω := by
    filter_upwards [hX.zero] with ω hω
    ext i
    simp only [Function.comp_apply, φ, Finset.restrict]
    rw [Finset.sum_congr rfl (g := fun m ↦ X (τ (m + 1)) ω - X (τ m) ω)
      fun m hm ↦ dite_eq_left (by
        have := hpN i; simp only [Finset.mem_range] at hm ⊢; omega)]
    rw [Finset.sum_range_sub fun m ↦ X (τ m) ω, hτ0, hp, hω, sub_zero]
  rw [Measure.map_congr h2, h1, ← Measure.map_map hφ (.of_eval hEm),
    ← Measure.map_map hφ (.of_eval hDm), hlaw]

/-- **Markov property at a fixed time**, in integrated form: in a nonnegative functional of the
path up to `s` and of the increments after `s`, these increments may be replaced by an independent
copy of the process. -/
theorem IsLevyProcess.lintegral_markov (hX : IsLevyProcess X P) (s : ℝ≥0)
    {F : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (stop s fun t ↦ X t ω, shift s fun t ↦ X t ω) ∂P
      = ∫⁻ ω, ∫⁻ ω', F (stop s fun t ↦ X t ω, fun t ↦ X t ω') ∂P ∂P := by
  have hm1 : Measurable fun ω ↦ stop s fun t ↦ X t ω := (measurable_stop s).comp hX.measurable_path
  have hm2 : Measurable fun ω ↦ shift s fun t ↦ X t ω :=
    (measurable_shift s).comp hX.measurable_path
  have h := (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).1
    (hX.indepFun_stop_shift s)
  have : IsProbabilityMeasure (P.map fun ω t ↦ X t ω) :=
    (Measure.isProbabilityMeasure_map_iff hX.measurable_path.aemeasurable).2 inferInstance
  rw [← lintegral_map (f := F) hF (hm1.prodMk hm2), h, hX.map_shift,
    lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hm1]
  refine lintegral_congr fun ω ↦ ?_
  exact lintegral_map (hF.comp measurable_prodMk_left) hX.measurable_path

/-! ### The exponential of a path -/

/-- The rational times `(⌊(n+1)t⌋+1)/(n+1)`, which are larger than `t` and tend to `t`. -/
def nextTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌊(n + 1) * t⌋₊ : ℝ≥0) + 1) / (n + 1)

lemma tendsto_nextTime (t : ℝ≥0) : Tendsto (fun n ↦ nextTime n t) atTop (𝓝[>] t) := by
  have hlt : ∀ n : ℕ, t < nextTime n t := fun n ↦ by
    rw [nextTime, lt_div_iff₀ (by positivity), mul_comm]
    exact Nat.lt_floor_add_one _
  have hle : ∀ n : ℕ, nextTime n t ≤ t + 1 / (n + 1) := fun n ↦ by
    rw [nextTime, add_div]
    gcongr
    rw [div_le_iff₀ (by positivity), mul_comm t]
    exact Nat.floor_le (zero_le)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hlt⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n ↦ (hlt n).le) hle
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))

/-- A version of `exp (x t)` that is jointly measurable in the path and the time. It agrees with
`exp (x t)` at every time where the path `x` is right-continuous. -/
def expPath (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  liminf (fun n ↦ ENNReal.ofReal (Real.exp (x (nextTime n t)))) atTop

lemma measurable_expPath : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0 ↦ expPath p.1 p.2 := by
  refine Measurable.liminf fun n ↦ ?_
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  have h1 : Measurable fun q : (ℝ≥0 → ℝ) × ℕ ↦ q.1 (((q.2 : ℝ≥0) + 1) / (n + 1)) :=
    measurable_from_prod_countable_left fun k ↦
      measurable_pi_apply (((k : ℝ≥0) + 1) / (n + 1))
  have h2 : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0 ↦ (p.1, ⌊((n : ℝ≥0) + 1) * p.2⌋₊) :=
    measurable_fst.prodMk (Measurable.nat_floor (measurable_snd.const_mul _))
  exact h1.comp h2

lemma expPath_eq {x : ℝ≥0 → ℝ} {t : ℝ≥0} (h : ContinuousWithinAt x (Ioi t) t) :
    expPath x t = ENNReal.ofReal (Real.exp (x t)) :=
  Tendsto.liminf_eq <| (ENNReal.continuous_ofReal.tendsto _).comp <|
    (Real.continuous_exp.tendsto _).comp <| h.tendsto.comp (tendsto_nextTime t)

attribute [irreducible] expPath

lemma expPath_stop {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x) {s t : ℝ≥0} (hts : t < s) :
    expPath (stop s x) t = expPath x t := by
  have he : stop s x =ᶠ[𝓝 t] x := by
    filter_upwards [Iio_mem_nhds hts] with u hu
    simp [stop, min_eq_left (le_of_lt (show u < s from hu))]
  rw [expPath_eq (hx t), expPath_eq, he.eq_of_nhds]
  exact (hx t).congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds

lemma expPath_stop_self {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x) (s : ℝ≥0) :
    expPath (stop s x) s = expPath x s := by
  have he : ∀ u ∈ Ioi s, stop s x u = x s := fun u hu ↦ by
    simp [stop, min_eq_right (le_of_lt (show s < u from hu))]
  rw [expPath_eq (hx s), expPath_eq]
  · simp [stop]
  · exact continuousWithinAt_const.congr he (by simp [stop])

lemma expPath_shift {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x) (s u : ℝ≥0) :
    expPath x s * expPath (shift s x) u = expPath x (s + u) := by
  have h : ContinuousWithinAt (shift s x) (Ioi u) u := by
    have h1 : Tendsto (fun v ↦ s + v) (𝓝[>] u) (𝓝[>] (s + u)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact add_lt_add_right (show u < v from hv) s
    exact ((hx (s + u)).tendsto.comp h1).sub tendsto_const_nhds
  rw [expPath_eq (hx s), expPath_eq h, expPath_eq (hx (s + u)),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, shift]
  congr 2; ring

lemma measurable_expPath_right (x : ℝ≥0 → ℝ) : Measurable (expPath x) :=
  measurable_expPath.comp (measurable_prodMk_left (x := x))

/-- A càdlàg path has finite exponential integral over bounded intervals. -/
lemma lintegral_expPath_ne_top {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (s : ℝ≥0) :
    ∫⁻ u in Iio s, expPath x u ∂leb ≠ ⊤ := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hx
    (isCompact_Icc (a := 0) (b := s))).bddAbove
  have : ∫⁻ u in Iio s, expPath x u ∂leb ≤ ∫⁻ _ in Iio s, ENNReal.ofReal (Real.exp C) ∂leb := by
    refine setLIntegral_mono measurable_const fun u hu ↦ ?_
    rw [expPath_eq (hx.isRightContinuous u)]
    gcongr
    exact hC ⟨u, ⟨zero_le, le_of_lt hu⟩, rfl⟩
  refine (this.trans_lt ?_).ne
  rw [setLIntegral_const, leb_Iio]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top

/-! ### Exponential lifetimes -/

/-- The law of the lifetime: a point mass at `∞` for rate `0`, and the exponential law of rate `q`
otherwise. -/
def lifetimeLaw (q : ℝ≥0) : Measure ℝ≥0∞ :=
  if q = 0 then Measure.dirac ⊤ else (expMeasure q).map ENNReal.ofReal

/-- The survival probability `exp (-q s)`. -/
def surv (q s : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(q * s)))

@[fun_prop]
lemma measurable_surv (q : ℝ≥0) : Measurable (surv q) := by unfold surv; fun_prop

lemma surv_add (q s u : ℝ≥0) : surv q (s + u) = surv q s * surv q u := by
  rw [surv, surv, surv, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; push_cast; ring

instance (q : ℝ≥0) : IsProbabilityMeasure (lifetimeLaw q) := by
  unfold lifetimeLaw
  split_ifs with h
  · infer_instance
  · have : IsProbabilityMeasure (expMeasure q) :=
      isProbabilityMeasure_expMeasure (by exact_mod_cast pos_iff_ne_zero.2 h)
    exact (Measure.isProbabilityMeasure_map_iff ENNReal.measurable_ofReal.aemeasurable).2 this

/-- **Lack of memory**: after survival to `s`, the residual lifetime has the original law. -/
theorem lintegral_memoryless (q s : ℝ≥0) {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, (Ioi (s : ℝ≥0∞)).indicator (fun z ↦ φ (z - s)) z ∂lifetimeLaw q
      = surv q s * ∫⁻ z, φ z ∂lifetimeLaw q := by
  have hm : Measurable ((Ioi (s : ℝ≥0∞)).indicator fun z ↦ φ (z - s)) :=
    (hφ.comp (measurable_id.sub_const _)).indicator measurableSet_Ioi
  unfold lifetimeLaw
  split_ifs with h
  · rw [lintegral_dirac' _ hm, lintegral_dirac' _ hφ]
    simp [h, surv]
  · rw [lintegral_map hm ENNReal.measurable_ofReal, lintegral_map hφ ENNReal.measurable_ofReal]
    have he : expMeasure q = volume.withDensity (exponentialPDF q) := rfl
    have hpm : Measurable (exponentialPDF q) :=
      (measurable_exponentialPDFReal q).ennreal_ofReal
    have hint : ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ →
        ∫⁻ a, ψ a ∂expMeasure q = ∫⁻ a, (exponentialPDF q * ψ) a := fun ψ hψ ↦ by
      rw [he, lintegral_withDensity_eq_lintegral_mul _ hpm hψ]
    have h1 := hint _ (hm.comp ENNReal.measurable_ofReal)
    have h2 := hint _ (hφ.comp ENNReal.measurable_ofReal)
    refine h1.trans (Eq.trans ?_ (congrArg (surv q s * ·) h2.symm))
    rw [← lintegral_const_mul _ (hpm.mul (hφ.comp ENNReal.measurable_ofReal)),
      ← lintegral_add_left_eq_self _ (s : ℝ)]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))] with x hx
    have hx0 : x ≠ 0 := hx
    simp only [Pi.mul_apply, Function.comp_apply]
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · have h1 : ¬ (s : ℝ≥0∞) < ENNReal.ofReal (s + x) := by
        rw [not_lt, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      rw [indicator_of_notMem (by simpa using h1), exponentialPDF_of_neg hx]
      simp
    · have h1 : (s : ℝ≥0∞) < ENNReal.ofReal (s + x) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
      have h2 : ENNReal.ofReal (s + x) - s = ENNReal.ofReal x := by
        rw [ENNReal.ofReal_add (NNReal.coe_nonneg s) hx.le, ENNReal.ofReal_coe_nnreal,
          ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]
      rw [indicator_of_mem (show _ ∈ Ioi _ from h1), h2, exponentialPDF_eq, exponentialPDF_eq,
        ite_eq_left (by positivity), ite_eq_left hx.le, surv, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 2
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring

/-- The survival probability of the lifetime. -/
lemma lifetimeLaw_Ioi (q s : ℝ≥0) : lifetimeLaw q (Ioi (s : ℝ≥0∞)) = surv q s := by
  have h := lintegral_memoryless q s (φ := fun _ ↦ 1) measurable_const
  rw [lintegral_one, measure_univ, mul_one] at h
  rw [← h, ← lintegral_indicator_one measurableSet_Ioi]
  rfl

/-- `ζ` is a lifetime of rate `q` for the process `X`: a `[0, ∞]`-valued random variable that is
independent of the whole process, identically `∞` (almost surely) when `q = 0` and exponentially
distributed with rate `q` when `q > 0`. -/
structure IsLifetime {Ω : Type*} {mΩ : MeasurableSpace Ω} (ζ : Ω → ℝ≥0∞) (X : ℝ≥0 → Ω → ℝ)
    (q : ℝ≥0) (P : Measure Ω) : Prop where
  measurable : Measurable ζ
  law : P.map ζ = lifetimeLaw q
  indep : IndepFun (fun ω t ↦ X t ω) ζ P

/-- The set of times before the lifetime `z`. -/
def alive (z : ℝ≥0∞) : Set ℝ≥0 := {s | (s : ℝ≥0∞) < z}

lemma measurableSet_alive (z : ℝ≥0∞) : MeasurableSet (alive z) :=
  measurableSet_lt measurable_coe_nnreal_ennreal measurable_const

lemma alive_coe (s : ℝ≥0) : alive s = Iio s := by ext u; simp [alive]

/-- The exponential integral of a path up to the lifetime `z`. -/
def total (x : ℝ≥0 → ℝ) (z : ℝ≥0∞) : ℝ≥0∞ := ∫⁻ u in alive z, expPath x u ∂leb

lemma measurable_total : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0∞ ↦ total p.1 p.2 := by
  have h : Measurable fun p : ((ℝ≥0 → ℝ) × ℝ≥0∞) × ℝ≥0 ↦
      {p : ((ℝ≥0 → ℝ) × ℝ≥0∞) × ℝ≥0 | (p.2 : ℝ≥0∞) < p.1.2}.indicator
        (fun p ↦ expPath p.1.1 p.2) p :=
    (measurable_expPath.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd)
        (measurable_snd.comp measurable_fst))
  have h2 := h.lintegral_prod_right' (ν := leb)
  refine (congrArg Measurable (funext fun p ↦ ?_)).mp h2
  rw [total, ← lintegral_indicator (measurableSet_alive _)]
  rfl

attribute [local fun_prop] measurable_en

@[local fun_prop]
lemma measurable_expPath_comp {α : Type*} {mα : MeasurableSpace α} {f : α → ℝ≥0 → ℝ} {g : α → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ expPath (f a) (g a) :=
  measurable_expPath.comp (hf.prodMk hg)

@[local fun_prop]
lemma measurable_total_comp {α : Type*} {mα : MeasurableSpace α} {f : α → ℝ≥0 → ℝ} {g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ total (f a) (g a) :=
  measurable_total.comp (hf.prodMk hg)

lemma total_stop {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x) (s : ℝ≥0) :
    total (stop s x) s = total x s := by
  rw [total, total, alive_coe]
  exact setLIntegral_congr_fun measurableSet_Iio fun u hu ↦ expPath_stop hx hu

/-- The exponential integral between `s` and the lifetime factors through the path after `s`. -/
lemma lintegral_remaining_eq {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x) (s : ℝ≥0) (z : ℝ≥0∞) :
    ∫⁻ u in Ici s ∩ alive z, expPath x u ∂leb = expPath x s * total (shift s x) (z - s) := by
  rw [inter_comm, ← setLIntegral_indicator (measurableSet_alive z), ← lintegral_shift, total,
    ← lintegral_const_mul _ (measurable_expPath_right _),
    ← lintegral_indicator (measurableSet_alive _)]
  refine lintegral_congr fun u ↦ ?_
  have hiff : s + u ∈ alive z ↔ u ∈ alive (z - s) := by
    simp only [alive, mem_ofPred_eq, ENNReal.coe_add]
    exact lt_tsub_iff_left.symm
  by_cases h : u ∈ alive (z - s)
  · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h), expPath_shift hx]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' ↦ h (hiff.1 h')]

/-- The survival identity along one càdlàg path. -/
lemma survival_total {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {c : ℝ≥0∞} (hc : c ≠ ⊤) (z : ℝ≥0∞) :
    ∫⁻ s in alive z, c * expPath x s * en (c * total x s) ∂leb + en (c * total x z) = 1 := by
  have h := lintegral_survival (ρ := fun s ↦ c * expPath x s)
    ((measurable_expPath_right x).const_mul c) (fun s ↦ by
      rw [lintegral_const_mul _ (measurable_expPath_right x)]
      exact ENNReal.mul_ne_top hc (lintegral_expPath_ne_top hx s)) z
  simp only [lintegral_const_mul _ (measurable_expPath_right x)] at h
  simp only [total, alive_coe]
  exact h

/-! ### The resolvent cancellation -/

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {q : ℝ≥0}

/-- The lifetime can be integrated separately from the path. -/
lemma IsLifetime.lintegral_pair (hζ : IsLifetime ζ X q P) (hX : IsLevyProcess X P)
    {Φ : (ℝ≥0 → ℝ) × ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun t ↦ X t ω, ζ ω) ∂P = ∫⁻ z, ∫⁻ ω, Φ (fun t ↦ X t ω, z) ∂P ∂lifetimeLaw q := by
  have hY := hX.measurable_path
  have h := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable
    hζ.measurable.aemeasurable).1 hζ.indep
  have : IsProbabilityMeasure (P.map fun ω t ↦ X t ω) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  rw [← lintegral_map (f := Φ) hΦ (hY.prodMk hζ.measurable), h, hζ.law,
    lintegral_prod_symm _ hΦ.aemeasurable]
  exact lintegral_congr fun z ↦ lintegral_map (hΦ.comp measurable_prodMk_right) hY

/-- Integrating out the lifetime in an additive functional of the path. -/
lemma IsLifetime.lintegral_alive (hζ : IsLifetime ζ X q P) (hX : IsLevyProcess X P)
    {h : (ℝ≥0 → ℝ) × ℝ≥0 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ∫⁻ s in alive (ζ ω), h (fun t ↦ X t ω, s) ∂leb ∂P
      = ∫⁻ s, surv q s * ∫⁻ ω, h (fun t ↦ X t ω, s) ∂P ∂leb := by
  have hY := hX.measurable_path
  have hζm := hζ.measurable
  have hS : MeasurableSet {p : Ω × ℝ≥0 | (p.2 : ℝ≥0∞) < ζ p.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hm : Measurable fun p : Ω × ℝ≥0 ↦
      {p : Ω × ℝ≥0 | (p.2 : ℝ≥0∞) < ζ p.1}.indicator (fun p ↦ h (fun t ↦ X t p.1, p.2)) p :=
    (hh.comp ((hY.comp measurable_fst).prodMk measurable_snd)).indicator hS
  calc _ = ∫⁻ ω, ∫⁻ s, {p : Ω × ℝ≥0 | (p.2 : ℝ≥0∞) < ζ p.1}.indicator
        (fun p ↦ h (fun t ↦ X t p.1, p.2)) (ω, s) ∂leb ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [← lintegral_indicator (measurableSet_alive _)]
        rfl
    _ = ∫⁻ s, ∫⁻ ω, {p : Ω × ℝ≥0 | (p.2 : ℝ≥0∞) < ζ p.1}.indicator
        (fun p ↦ h (fun t ↦ X t p.1, p.2)) (ω, s) ∂P ∂leb := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun s ↦ ?_
        have h1 := hζ.lintegral_pair hX (Φ := fun p ↦
          (Ioi (s : ℝ≥0∞)).indicator (fun _ ↦ h (p.1, s)) p.2) (by
            have : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0∞ ↦ h (p.1, s) :=
              hh.comp (measurable_fst.prodMk measurable_const)
            exact this.indicator (measurable_snd measurableSet_Ioi))
        refine Eq.trans h1 ?_
        have h2 : ∀ z, ∫⁻ ω, (Ioi (s : ℝ≥0∞)).indicator (fun _ ↦ h (fun t ↦ X t ω, s)) z ∂P
            = (Ioi (s : ℝ≥0∞)).indicator (fun _ ↦ ∫⁻ ω, h (fun t ↦ X t ω, s) ∂P) z := fun z ↦ by
          by_cases hz : z ∈ Ioi (s : ℝ≥0∞) <;> simp [hz]
        simp only [h2]
        rw [lintegral_indicator_const measurableSet_Ioi, lifetimeLaw_Ioi, mul_comm]

/-- The potential operator `V h (c) = E ∫₀^ζ r h(r) ds` with `r = c exp (X_s)`, after the lifetime
has been integrated out. -/
def pot (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (q : ℝ≥0) (h : ℝ≥0∞ → ℝ≥0∞) (c : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s, surv q s *
    ∫⁻ ω, c * expPath (fun t ↦ X t ω) s * h (c * expPath (fun t ↦ X t ω) s) ∂P ∂leb

lemma measurable_pot (hX : IsLevyProcess X P) {h : ℝ≥0∞ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (pot X P q h) := by
  have hY := hX.measurable_path
  unfold pot
  have h1 : Measurable fun p : (ℝ≥0∞ × ℝ≥0) × Ω ↦
      p.1.1 * expPath (fun t ↦ X t p.2) p.1.2 * h (p.1.1 * expPath (fun t ↦ X t p.2) p.1.2) := by
    have : Measurable fun p : (ℝ≥0∞ × ℝ≥0) × Ω ↦ expPath (fun t ↦ X t p.2) p.1.2 :=
      measurable_expPath_comp (hY.comp measurable_snd) (by fun_prop)
    fun_prop
  have h2 := h1.lintegral_prod_right' (ν := P)
  have h3 : Measurable fun p : ℝ≥0∞ × ℝ≥0 ↦ surv q p.2 *
      ∫⁻ ω, p.1 * expPath (fun t ↦ X t ω) p.2 * h (p.1 * expPath (fun t ↦ X t ω) p.2) ∂P :=
    ((measurable_surv q).comp measurable_snd).mul h2
  exact h3.lintegral_prod_right' (ν := leb)

/-- One step of the cancellation: at a fixed time `s`, the potential started from the current rate
is the potential of the remaining path. This is equation (4) of the text, inside an expectation. -/
lemma pot_markov (hX : IsLevyProcess X P) {h : ℝ≥0∞ → ℝ≥0∞} (hh : Measurable h) (c : ℝ≥0∞)
    (s : ℝ≥0) :
    ∫⁻ ω, c * expPath (fun t ↦ X t ω) s * en (c * total (fun t ↦ X t ω) s)
        * pot X P q h (c * expPath (fun t ↦ X t ω) s) ∂P
      = ∫⁻ u, surv q u * ∫⁻ ω, c * expPath (fun t ↦ X t ω) s * en (c * total (fun t ↦ X t ω) s)
        * (c * expPath (fun t ↦ X t ω) (s + u) * h (c * expPath (fun t ↦ X t ω) (s + u))) ∂P
          ∂leb := by
  have hY := hX.measurable_path
  let G : ℝ≥0 → (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun u p ↦
    c * expPath p.1 s * en (c * total p.1 s)
      * (c * expPath p.1 s * expPath p.2 u * h (c * expPath p.1 s * expPath p.2 u))
  have hG : ∀ u, Measurable (G u) := fun u ↦ by
    have h1 : Measurable fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ expPath p.1 s :=
      measurable_expPath_comp measurable_fst measurable_const
    have h2 : Measurable fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ expPath p.2 u :=
      measurable_expPath_comp measurable_snd measurable_const
    have h3 : Measurable fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ total p.1 s :=
      measurable_total_comp measurable_fst measurable_const
    fun_prop
  have hae : ∀ᵐ ω ∂P, expPath (stop s fun t ↦ X t ω) s = expPath (fun t ↦ X t ω) s ∧
      total (stop s fun t ↦ X t ω) s = total (fun t ↦ X t ω) s ∧
      ∀ u, expPath (fun t ↦ X t ω) s * expPath (shift s fun t ↦ X t ω) u
        = expPath (fun t ↦ X t ω) (s + u) := by
    filter_upwards [hX.cadlag] with ω hω
    exact ⟨expPath_stop_self hω.isRightContinuous s, total_stop hω.isRightContinuous s,
      expPath_shift hω.isRightContinuous s⟩
  have hR : ∀ u, ∫⁻ ω, c * expPath (fun t ↦ X t ω) s * en (c * total (fun t ↦ X t ω) s)
        * (c * expPath (fun t ↦ X t ω) (s + u) * h (c * expPath (fun t ↦ X t ω) (s + u))) ∂P
      = ∫⁻ ω, ∫⁻ ω', G u (fun t ↦ X t ω, fun t ↦ X t ω') ∂P ∂P := fun u ↦ by
    calc _ = ∫⁻ ω, G u (stop s fun t ↦ X t ω, shift s fun t ↦ X t ω) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with ω hω
          simp only [G, hω.1, hω.2.1, mul_assoc c, hω.2.2 u]
      _ = _ := by
          rw [hX.lintegral_markov s (hG u)]
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with ω hω
          simp only [G, hω.1, hω.2.1]
  simp only [hR]
  have hYs : Measurable fun ω ↦ expPath (fun t ↦ X t ω) s :=
    measurable_expPath_comp hY measurable_const
  have hTs : Measurable fun ω ↦ total (fun t ↦ X t ω) s :=
    measurable_total_comp hY measurable_const
  have hJ : Measurable fun p : (Ω × ℝ≥0) × Ω ↦ G p.1.2 (fun t ↦ X t p.1.1, fun t ↦ X t p.2) := by
    have h2 : Measurable fun p : (Ω × ℝ≥0) × Ω ↦ expPath (fun t ↦ X t p.2) p.1.2 :=
      measurable_expPath_comp (hY.comp measurable_snd) (by fun_prop)
    have h3 : Measurable fun p : (Ω × ℝ≥0) × Ω ↦ expPath (fun t ↦ X t p.1.1) s :=
      hYs.comp (measurable_fst.comp measurable_fst)
    have h4 : Measurable fun p : (Ω × ℝ≥0) × Ω ↦ total (fun t ↦ X t p.1.1) s :=
      hTs.comp (measurable_fst.comp measurable_fst)
    simp only [G]
    fun_prop
  have hJ2 := hJ.lintegral_prod_right' (ν := P)
  have hJ3 : Measurable fun p : Ω × ℝ≥0 ↦ surv q p.2 *
      ∫⁻ ω', G p.2 (fun t ↦ X t p.1, fun t ↦ X t ω') ∂P :=
    ((measurable_surv q).comp measurable_snd).mul hJ2
  have hconst : ∀ u, surv q u * ∫⁻ ω, ∫⁻ ω', G u (fun t ↦ X t ω, fun t ↦ X t ω') ∂P ∂P
      = ∫⁻ ω, surv q u * ∫⁻ ω', G u (fun t ↦ X t ω, fun t ↦ X t ω') ∂P ∂P := fun u ↦
    (lintegral_const_mul _ (hJ2.comp measurable_prodMk_right)).symm
  simp only [hconst]
  rw [← lintegral_lintegral_swap (f := fun ω u ↦ surv q u *
    ∫⁻ ω', G u (fun t ↦ X t ω, fun t ↦ X t ω') ∂P) hJ3.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  have hin : Measurable fun p : ℝ≥0 × Ω ↦ c * expPath (fun t ↦ X t ω) s *
      expPath (fun t ↦ X t p.2) p.1 * h (c * expPath (fun t ↦ X t ω) s *
        expPath (fun t ↦ X t p.2) p.1) := by
    have : Measurable fun p : ℝ≥0 × Ω ↦ expPath (fun t ↦ X t p.2) p.1 :=
      measurable_expPath_comp (hY.comp measurable_snd) measurable_fst
    fun_prop
  have hin2 : Measurable fun u ↦ surv q u * ∫⁻ ω', c * expPath (fun t ↦ X t ω) s *
      expPath (fun t ↦ X t ω') u * h (c * expPath (fun t ↦ X t ω) s *
        expPath (fun t ↦ X t ω') u) ∂P :=
    (measurable_surv q).mul (hin.lintegral_prod_right' (ν := P))
  rw [pot, ← lintegral_const_mul _ hin2]
  refine lintegral_congr fun u ↦ ?_
  have hin3 : Measurable fun ω' ↦ c * expPath (fun t ↦ X t ω) s *
      expPath (fun t ↦ X t ω') u * h (c * expPath (fun t ↦ X t ω) s *
        expPath (fun t ↦ X t ω') u) := hin.comp (measurable_prodMk_left (x := u))
  simp only [G]
  rw [lintegral_const_mul _ hin3]
  ring

/-- **The resolvent cancellation.** Weighting the potential by the survival factor of a second
killing and adding the weighted function returns the potential itself. No finiteness is needed. -/
theorem pot_cancel (hX : IsLevyProcess X P) {h : ℝ≥0∞ → ℝ≥0∞} (hh : Measurable h) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) :
    ∫⁻ s, surv q s * ∫⁻ ω, c * expPath (fun t ↦ X t ω) s * en (c * total (fun t ↦ X t ω) s)
      * (pot X P q h (c * expPath (fun t ↦ X t ω) s) + h (c * expPath (fun t ↦ X t ω) s)) ∂P ∂leb
      = pot X P q h c := by
  have hY := hX.measurable_path
  set r : Ω → ℝ≥0 → ℝ≥0∞ := fun ω s ↦ c * expPath (fun t ↦ X t ω) s with hr
  set a : Ω → ℝ≥0 → ℝ≥0∞ := fun ω s ↦ en (c * total (fun t ↦ X t ω) s) with ha
  have hrm : Measurable fun p : Ω × ℝ≥0 ↦ r p.1 p.2 :=
    (measurable_expPath_comp (hY.comp measurable_fst) measurable_snd).const_mul c
  have ham : Measurable fun p : Ω × ℝ≥0 ↦ a p.1 p.2 :=
    measurable_en.comp ((measurable_total_comp (hY.comp measurable_fst)
      (measurable_coe_nnreal_ennreal.comp measurable_snd)).const_mul c)
  have hVm := measurable_pot (q := q) hX hh
  have hsec : ∀ (s : ℝ≥0), Measurable fun ω : Ω ↦ (ω, s) := fun s ↦ measurable_prodMk_right
  -- the part with the potential
  have h1 : ∫⁻ s, surv q s * ∫⁻ ω, r ω s * a ω s * pot X P q h (r ω s) ∂P ∂leb
      = ∫⁻ t, surv q t * ∫⁻ ω, r ω t * h (r ω t) * ∫⁻ s in Iio t, r ω s * a ω s ∂leb ∂P ∂leb := by
    let K : ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun s t ↦
      surv q t * ∫⁻ ω, r ω s * a ω s * (r ω t * h (r ω t)) ∂P
    have hK3 : Measurable fun p : (ℝ≥0 × ℝ≥0) × Ω ↦
        r p.2 p.1.1 * a p.2 p.1.1 * (r p.2 p.1.2 * h (r p.2 p.1.2)) := by
      have e1 : Measurable fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ r p.2 p.1.1 :=
        hrm.comp (g := fun p : Ω × ℝ≥0 ↦ r p.1 p.2)
          (f := fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ (p.2, p.1.1)) (by fun_prop)
      have e2 : Measurable fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ r p.2 p.1.2 :=
        hrm.comp (g := fun p : Ω × ℝ≥0 ↦ r p.1 p.2)
          (f := fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ (p.2, p.1.2)) (by fun_prop)
      have e3 : Measurable fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ a p.2 p.1.1 :=
        ham.comp (g := fun p : Ω × ℝ≥0 ↦ a p.1 p.2)
          (f := fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ (p.2, p.1.1)) (by fun_prop)
      exact (e1.mul e3).mul (e2.mul (hh.comp e2))
    have hKm : Measurable fun p : ℝ≥0 × ℝ≥0 ↦ K p.1 p.2 :=
      ((measurable_surv q).comp measurable_snd).mul (hK3.lintegral_prod_right' (ν := P))
    calc _ = ∫⁻ s, ∫⁻ u, K s (s + u) ∂leb ∂leb := by
          refine lintegral_congr fun s ↦ ?_
          rw [show ∫⁻ ω, r ω s * a ω s * pot X P q h (r ω s) ∂P = _ from pot_markov hX hh c s,
            ← lintegral_const_mul]
          · refine lintegral_congr fun u ↦ ?_
            simp only [K, r, a, surv_add, mul_assoc]
          · have := (hK3.lintegral_prod_right' (ν := P)).comp
              (g := fun p : ℝ≥0 × ℝ≥0 ↦ ∫⁻ ω, r ω p.1 * a ω p.1 * (r ω p.2 * h (r ω p.2)) ∂P)
              (f := fun u : ℝ≥0 ↦ (s, s + u)) (by fun_prop)
            exact (measurable_surv q).mul this
      _ = ∫⁻ s, ∫⁻ t, (Ici s).indicator (K s) t ∂leb ∂leb := by
          refine lintegral_congr fun s ↦ ?_
          rw [lintegral_shift s (K s), lintegral_indicator measurableSet_Ici]
      _ = ∫⁻ t, ∫⁻ s, (Ici s).indicator (K s) t ∂leb ∂leb := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          have : Measurable fun p : ℝ≥0 × ℝ≥0 ↦
              {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}.indicator (fun p ↦ K p.1 p.2) p :=
            hKm.indicator (measurableSet_le measurable_fst measurable_snd)
          exact this
      _ = _ := by
          refine lintegral_congr fun t ↦ ?_
          have e : ∀ s, (Ici s).indicator (K s) t = (Iic t).indicator (fun s ↦ K s t) s :=
            fun s ↦ by by_cases hs : s ≤ t <;> simp [hs]
          simp only [e]
          rw [lintegral_indicator measurableSet_Iic, ← setLIntegral_congr Iio_ae_eq_Iic]
          simp only [K]
          rw [lintegral_const_mul]
          swap
          · exact (hK3.lintegral_prod_right' (ν := P)).comp
              (g := fun p : ℝ≥0 × ℝ≥0 ↦ ∫⁻ ω, r ω p.1 * a ω p.1 * (r ω p.2 * h (r ω p.2)) ∂P)
              (f := fun s : ℝ≥0 ↦ (s, t)) (by fun_prop)
          congr 1
          rw [lintegral_lintegral_swap]
          · refine lintegral_congr fun ω ↦ ?_
            have hra : Measurable fun s ↦ r ω s * a ω s :=
              (hrm.mul ham).comp (measurable_prodMk_left (x := ω))
            rw [lintegral_mul_const _ hra, mul_comm]
          · exact (hK3.comp (f := fun p : ℝ≥0 × Ω ↦ ((p.1, t), p.2)) (by fun_prop)).aemeasurable
  have hsplit : ∀ s, ∫⁻ ω, r ω s * a ω s * (pot X P q h (r ω s) + h (r ω s)) ∂P
      = ∫⁻ ω, r ω s * a ω s * pot X P q h (r ω s) ∂P
        + ∫⁻ ω, r ω s * h (r ω s) * a ω s ∂P := fun s ↦ by
    have e1 : Measurable fun ω ↦ r ω s := hrm.comp (hsec s)
    have e2 : Measurable fun ω ↦ a ω s := ham.comp (hsec s)
    have e3 : Measurable fun ω ↦ r ω s * a ω s * pot X P q h (r ω s) :=
      (e1.mul e2).mul (hVm.comp e1)
    rw [← lintegral_add_left e3]
    refine lintegral_congr fun ω ↦ ?_
    ring
  have hm2 : Measurable fun p : ℝ≥0 × Ω ↦ r p.2 p.1 * h (r p.2 p.1) * a p.2 p.1 := by
    have e1 : Measurable fun p : ℝ≥0 × Ω ↦ r p.2 p.1 := hrm.comp measurable_swap
    have e2 : Measurable fun p : ℝ≥0 × Ω ↦ a p.2 p.1 := ham.comp measurable_swap
    exact (e1.mul (hh.comp e1)).mul e2
  have hm3 : Measurable fun s ↦ surv q s * ∫⁻ ω, r ω s * h (r ω s) * a ω s ∂P :=
    (measurable_surv q).mul (hm2.lintegral_prod_right' (ν := P))
  calc _ = ∫⁻ s, (surv q s * ∫⁻ ω, r ω s * a ω s * pot X P q h (r ω s) ∂P
        + surv q s * ∫⁻ ω, r ω s * h (r ω s) * a ω s ∂P) ∂leb :=
        lintegral_congr fun s ↦ by rw [← mul_add, ← hsplit s]
    _ = ∫⁻ s, surv q s * ∫⁻ ω, r ω s * a ω s * pot X P q h (r ω s) ∂P ∂leb
        + ∫⁻ s, surv q s * ∫⁻ ω, r ω s * h (r ω s) * a ω s ∂P ∂leb :=
        lintegral_add_right _ hm3
    _ = _ := by
        rw [h1, ← lintegral_add_right _ hm3, pot]
        refine lintegral_congr fun t ↦ ?_
        have hm4 : Measurable fun ω ↦ r ω t * h (r ω t) * a ω t :=
          hm2.comp (measurable_prodMk_left (x := t))
        rw [← mul_add, ← lintegral_add_right _ hm4]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hX.cadlag] with ω hω
        have hs := survival_total hω hc (t : ℝ≥0∞)
        rw [alive_coe] at hs
        rw [← mul_add]
        change _ * (∫⁻ s in Iio t, r ω s * a ω s ∂leb + a ω t) = _
        rw [hs, mul_one]

end Process

/-! ### The exponential functional, the potential measure and equation (2) -/

/-- The exponential functional `I = ∫₀^ζ exp (X_s) ds`, with values in `[0, ∞]`. -/
def expFunctional {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in alive (ζ ω), ENNReal.ofReal (Real.exp (X s ω)) ∂leb

/-- The potential measure `U(B) = E ∫₀^ζ 1_{X_s ∈ B} ds`, as the image under `(ω, s) ↦ X_s(ω)` of
the product measure restricted to `s < ζ(ω)`. See `potential_apply`. -/
def potential {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (P : Measure Ω) : Measure ℝ :=
  ((P.prod leb).restrict {p | (p.2 : ℝ≥0∞) < ζ p.1}).map fun p ↦ X p.2 p.1

/-- The law of the exponential functional, as a measure on the real line. -/
def expFunctionalLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (P : Measure Ω) : Measure ℝ :=
  P.map fun ω ↦ (expFunctional X ζ ω).toReal

/-- `μ` is a probability measure on `(0, ∞)`. -/
structure IsPositiveLaw (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  pos : μ (Iic 0) = 0

/-- Equation (2) for the test function `g`:
`∫₀^∞ g(t) μ((t, ∞)) dt = ∫ U(dy) e^y ∫_{(0, ∞)} g(e^y x) μ(dx)`. -/
def RenewalEquation (U μ : Measure ℝ) (g : ℝ → ℝ≥0∞) : Prop :=
  ∫⁻ t in Ioi (0 : ℝ), g t * μ (Ioi t)
    = ∫⁻ y, ENNReal.ofReal (Real.exp y) * ∫⁻ x in Ioi (0 : ℝ), g (Real.exp y * x) ∂μ ∂U

/-- The exponential test function `t ↦ z exp (-z t)`. -/
def expTest (z t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (z * Real.exp (-(z * t)))

lemma measurable_expTest (z : ℝ) : Measurable (expTest z) := by unfold expTest; fun_prop

/-- The Laplace transform with an extended argument. -/
def lap (μ : Measure ℝ) (c : ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, en (c * ENNReal.ofReal x) ∂μ

lemma measurable_lap (μ : Measure ℝ) [SFinite μ] : Measurable (lap μ) := by
  have h : Measurable fun p : ℝ≥0∞ × ℝ ↦ en (p.1 * ENNReal.ofReal p.2) := by fun_prop
  exact h.lintegral_prod_right' (ν := μ)

lemma lap_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ≥0∞) : lap μ c ≤ 1 :=
  (lintegral_mono fun _ ↦ en_le_one _).trans (by simp)

lemma IsPositiveLaw.ae_pos {μ : Measure ℝ} (hμ : IsPositiveLaw μ) : ∀ᵐ x ∂μ, 0 < x := by
  rw [ae_iff]; simpa [Iic, not_lt] using hμ.pos

lemma IsPositiveLaw.restrict {μ : Measure ℝ} (hμ : IsPositiveLaw μ) : μ.restrict (Ioi 0) = μ :=
  Measure.restrict_eq_self_of_ae_mem hμ.ae_pos

/-- Tonelli's theorem for the tail of a law. -/
lemma lintegral_tail {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in Ioi (0 : ℝ), g t * μ (Ioi t) = ∫⁻ x, (∫⁻ t in Ioo 0 x, g t) ∂μ := by
  have hm : Measurable fun p : ℝ × ℝ ↦ {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ g p.1) p :=
    (hg.comp measurable_fst).indicator (measurableSet_lt measurable_fst measurable_snd)
  calc _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ g p.1) (t, x) ∂μ := by
        refine lintegral_congr fun t ↦ ?_
        rw [← lintegral_indicator_const measurableSet_Ioi]
        rfl
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ g p.1) (t, x)) ∂μ :=
        lintegral_lintegral_swap (f := fun t x ↦ {p : ℝ × ℝ | p.1 < p.2}.indicator
          (fun p ↦ g p.1) (t, x)) hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun x ↦ ?_
        rw [← Ioi_inter_Iio, inter_comm, ← setLIntegral_indicator measurableSet_Iio]
        rfl

lemma lintegral_expTest_add {z : ℝ} (hz : 0 < z) (x : ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t < x}.indicator (expTest z) t)
      + en (ENNReal.ofReal z * leb (alive x)) = 1 := by
  have h := lintegral_survival (ρ := fun _ ↦ ENNReal.ofReal z) measurable_const (fun s ↦ by
    rw [setLIntegral_const, leb_Iio]; exact ENNReal.mul_ne_top (by simp) (by simp)) x
  simp only [setLIntegral_const, leb_Iio] at h
  rw [← h, ← lintegral_nnreal]
  change _ = ∫⁻ s in alive x, ENNReal.ofReal z * en (ENNReal.ofReal z * s) ∂leb + _
  rw [← lintegral_indicator (measurableSet_alive x)]
  congr 1
  refine lintegral_congr fun s ↦ ?_
  have e : ENNReal.ofReal z * en (ENNReal.ofReal z * s) = expTest z s := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hz.le, en_ofReal (by positivity),
      ← ENNReal.ofReal_mul hz.le, expTest]
  by_cases hs : (s : ℝ≥0∞) < x
  · rw [indicator_of_mem (by simpa using hs), indicator_of_mem (show s ∈ alive x from hs), e]
  · rw [indicator_of_notMem (by simpa using hs), indicator_of_notMem (show s ∉ alive x from hs)]

lemma leb_alive_ofReal (x : ℝ) : leb (alive (ENNReal.ofReal x)) = ENNReal.ofReal x := by
  rw [ENNReal.ofReal, alive_coe, leb_Iio]

/-- The left side of (2) for the exponential test function is `1 - f(z)`. -/
lemma lintegral_tail_expTest {μ : Measure ℝ} (hμ : IsPositiveLaw μ) {z : ℝ} (hz : 0 < z) :
    (∫⁻ t in Ioi (0 : ℝ), expTest z t * μ (Ioi t)) + lap μ (ENNReal.ofReal z) = 1 := by
  have := hμ.prob
  have hm : Measurable fun x ↦ en (ENNReal.ofReal z * ENNReal.ofReal x) := by fun_prop
  rw [lintegral_tail (measurable_expTest z), lap, ← lintegral_add_right _ hm,
    ← (measure_univ : μ univ = 1), ← lintegral_one]
  refine lintegral_congr_ae ?_
  filter_upwards [hμ.ae_pos] with x hx
  have h := lintegral_expTest_add hz (ENNReal.ofReal x)
  rw [leb_alive_ofReal] at h
  rw [← h]
  congr 1
  have e : {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal x} = Iio x := by
    ext t; simp [ENNReal.ofReal_lt_ofReal_iff hx]
  rw [e, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio]

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {q : ℝ≥0}

omit [IsProbabilityMeasure P] in
lemma IsLevyProcess.ae_expPath (hX : IsLevyProcess X P) :
    ∀ᵐ ω ∂P, ∀ s, expPath (fun t ↦ X t ω) s = ENNReal.ofReal (Real.exp (X s ω)) := by
  filter_upwards [hX.cadlag] with ω hω s
  exact expPath_eq (hω.isRightContinuous s)

omit [IsProbabilityMeasure P] in
lemma IsLevyProcess.ae_total (hX : IsLevyProcess X P) (ζ : Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂P, total (fun t ↦ X t ω) (ζ ω) = expFunctional X ζ ω := by
  filter_upwards [hX.ae_expPath] with ω hω
  simp only [total, expFunctional, hω]

omit [IsProbabilityMeasure P] in
lemma aemeasurable_expFunctional (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P) :
    AEMeasurable (expFunctional X ζ) P :=
  ⟨_, measurable_total_comp hX.measurable_path hζ.measurable,
    (hX.ae_total ζ).mono fun _ h ↦ h.symm⟩

omit [IsProbabilityMeasure P] in
/-- Joint measurability of the process, up to a null set, from right continuity of the paths. -/
lemma aemeasurable_uncurry (hX : IsLevyProcess X P) :
    AEMeasurable (fun p : Ω × ℝ≥0 ↦ X p.2 p.1) (P.prod leb) := by
  have hY := hX.measurable_path
  have hm : Measurable fun p : Ω × ℝ≥0 ↦ expPath (fun t ↦ X t p.1) p.2 :=
    measurable_expPath_comp (hY.comp measurable_fst) measurable_snd
  refine ⟨fun p ↦ Real.log (expPath (fun t ↦ X t p.1) p.2).toReal,
    Real.measurable_log.comp hm.ennreal_toReal, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hX.ae_expPath] with p hp
  rw [hp, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

omit [IsProbabilityMeasure P] in
lemma measurableSet_before (hζ : IsLifetime ζ X q P) :
    MeasurableSet {p : Ω × ℝ≥0 | (p.2 : ℝ≥0∞) < ζ p.1} :=
  measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd)
    (hζ.measurable.comp measurable_fst)

omit [IsProbabilityMeasure P] in
/-- Integration against the potential measure. -/
theorem lintegral_potential (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂potential X ζ P = ∫⁻ ω, ∫⁻ s in alive (ζ ω), h (X s ω) ∂leb ∂P := by
  have hS := measurableSet_before hζ
  have hu := aemeasurable_uncurry hX
  have hm : AEMeasurable ({p : Ω × ℝ≥0 | (p.2 : ℝ≥0∞) < ζ p.1}.indicator
      fun p ↦ h (X p.2 p.1)) (P.prod leb) := (hh.comp_aemeasurable hu).indicator hS
  rw [potential, lintegral_map' hh.aemeasurable hu.restrict, ← lintegral_indicator hS,
    lintegral_prod _ hm]
  refine lintegral_congr fun ω ↦ ?_
  rw [← lintegral_indicator (measurableSet_alive _)]
  rfl

omit [IsProbabilityMeasure P] in
/-- The potential measure is `U(B) = E ∫₀^ζ 1_{X_s ∈ B} ds`. -/
theorem potential_apply (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P) {B : Set ℝ}
    (hB : MeasurableSet B) :
    potential X ζ P B
      = ∫⁻ ω, ∫⁻ s in alive (ζ ω), B.indicator (fun _ ↦ 1) (X s ω) ∂leb ∂P := by
  rw [← lintegral_potential hX hζ (measurable_const.indicator hB)]
  exact (lintegral_indicator_one hB).symm

/-- Integration against the potential measure, after integrating out the lifetime. -/
lemma lintegral_potential_surv (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂potential X ζ P = ∫⁻ s, surv q s * ∫⁻ ω, h (X s ω) ∂P ∂leb := by
  have hlog : ∀ᵐ ω ∂P, ∀ s, Real.log (expPath (fun t ↦ X t ω) s).toReal = X s ω := by
    filter_upwards [hX.ae_expPath] with ω hω s
    rw [hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hm : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0 ↦ h (Real.log (expPath p.1 p.2).toReal) :=
    hh.comp (Real.measurable_log.comp measurable_expPath.ennreal_toReal)
  have h1 := hζ.lintegral_alive hX hm
  rw [lintegral_potential hX hζ hh]
  refine Eq.trans (lintegral_congr_ae ?_) (h1.trans (lintegral_congr fun s ↦ ?_))
  · filter_upwards [hlog] with ω hω
    simp only [hω]
  · congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hlog] with ω hω
    simp only [hω]

/-- The right side of (2) for the exponential test function is the potential of the Laplace
transform. -/
lemma lintegral_potential_expTest (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {μ : Measure ℝ} (hμ : IsPositiveLaw μ) {z : ℝ} (hz : 0 < z) :
    ∫⁻ y, ENNReal.ofReal (Real.exp y) * ∫⁻ x in Ioi (0 : ℝ), expTest z (Real.exp y * x) ∂μ
        ∂potential X ζ P = pot X P q (lap μ) (ENNReal.ofReal z) := by
  have := hμ.prob
  have hr : ∀ y, ENNReal.ofReal (Real.exp y) * ∫⁻ x in Ioi (0 : ℝ), expTest z (Real.exp y * x) ∂μ
      = ENNReal.ofReal z * ENNReal.ofReal (Real.exp y)
        * lap μ (ENNReal.ofReal z * ENNReal.ofReal (Real.exp y)) := fun y ↦ by
    have hm : Measurable fun x ↦ en (ENNReal.ofReal z * ENNReal.ofReal (Real.exp y)
      * ENNReal.ofReal x) := by fun_prop
    rw [hμ.restrict, mul_comm (ENNReal.ofReal z) (ENNReal.ofReal (Real.exp y)), mul_assoc, lap,
      mul_comm (ENNReal.ofReal (Real.exp y)) (ENNReal.ofReal z), ← lintegral_const_mul _ hm]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hμ.ae_pos] with x hx
    rw [← ENNReal.ofReal_mul hz.le, ← ENNReal.ofReal_mul (by positivity),
      en_ofReal (by positivity), ← ENNReal.ofReal_mul hz.le, expTest]
    ring_nf
  simp only [hr]
  have hm : Measurable fun y ↦ ENNReal.ofReal z * ENNReal.ofReal (Real.exp y)
      * lap μ (ENNReal.ofReal z * ENNReal.ofReal (Real.exp y)) := by
    have := measurable_lap μ
    fun_prop
  rw [lintegral_potential_surv hX hζ hm, pot]
  refine lintegral_congr fun s ↦ ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hX.ae_expPath] with ω hω
  rw [hω]

/-- Equation (3): equation (2) for exponential test functions in terms of Laplace transforms. -/
lemma lap_add_pot (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {μ : Measure ℝ} (hμ : IsPositiveLaw μ) {z : ℝ} (hz : 0 < z)
    (h : RenewalEquation (potential X ζ P) μ (expTest z)) :
    pot X P q (lap μ) (ENNReal.ofReal z) + lap μ (ENNReal.ofReal z) = 1 := by
  rw [← lintegral_potential_expTest hX hζ hμ hz, ← h, lintegral_tail_expTest hμ hz]

/-- The survival identity after integration over the path and the lifetime. -/
lemma mass_add_en (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ∫⁻ s, surv q s * ∫⁻ ω, c * expPath (fun t ↦ X t ω) s * en (c * total (fun t ↦ X t ω) s) ∂P ∂leb
      + ∫⁻ ω, en (c * expFunctional X ζ ω) ∂P = 1 := by
  have hY := hX.measurable_path
  have hm : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0 ↦ c * expPath p.1 p.2 * en (c * total p.1 p.2) := by
    fun_prop
  have hm2 : Measurable fun ω ↦ en (c * total (fun t ↦ X t ω) (ζ ω)) :=
    measurable_en.comp ((measurable_total_comp hY hζ.measurable).const_mul c)
  have e : ∫⁻ ω, en (c * expFunctional X ζ ω) ∂P
      = ∫⁻ ω, en (c * total (fun t ↦ X t ω) (ζ ω)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hX.ae_total ζ] with ω hω
    rw [hω]
  rw [e, ← hζ.lintegral_alive hX hm, ← lintegral_add_right _ hm2,
    ← (measure_univ : P univ = 1), ← lintegral_one]
  refine lintegral_congr_ae ?_
  filter_upwards [hX.cadlag] with ω hω
  exact survival_total hω hc (ζ ω)

/-- Any solution of (3) is the Laplace transform of the exponential functional. -/
theorem lintegral_en_expFunctional (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {h : ℝ≥0∞ → ℝ≥0∞} (hh : Measurable h)
    (heq : ∀ z : ℝ, 0 < z → pot X P q h (ENNReal.ofReal z) + h (ENNReal.ofReal z) = 1)
    {z : ℝ} (hz : 0 < z) :
    ∫⁻ ω, en (ENNReal.ofReal z * expFunctional X ζ ω) ∂P = h (ENNReal.ofReal z) := by
  have h1 := pot_cancel (q := q) hX hh (c := ENNReal.ofReal z) ENNReal.ofReal_ne_top
  have h2 := mass_add_en hX hζ (c := ENNReal.ofReal z) ENNReal.ofReal_ne_top
  have h3 : ∫⁻ s, surv q s * ∫⁻ ω, ENNReal.ofReal z * expPath (fun t ↦ X t ω) s
        * en (ENNReal.ofReal z * total (fun t ↦ X t ω) s) ∂P ∂leb
      = pot X P q h (ENNReal.ofReal z) := by
    rw [← h1]
    refine lintegral_congr fun s ↦ ?_
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hX.ae_expPath] with ω hω
    have := heq (z * Real.exp (X s ω)) (by positivity)
    rw [ENNReal.ofReal_mul hz.le, ← hω] at this
    rw [this, mul_one]
  rw [h3, ← heq z hz] at h2
  refine (ENNReal.add_right_inj ?_).1 h2
  have := heq z hz
  exact ((le_self_add.trans this.le).trans_lt ENNReal.one_lt_top).ne

/-- The Laplace transform as a moment-generating function. -/
lemma mgf_eq_lap {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {t : ℝ} (ht : t < 0) :
    mgf id μ t = (lap μ (ENNReal.ofReal (-t))).toReal := by
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (by fun_prop), lap]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hμ] with x hx
  rw [← ENNReal.ofReal_mul (by linarith), en_ofReal (mul_nonneg (by linarith) hx)]
  simp

omit [IsProbabilityMeasure P] in
lemma lap_law (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    (hfin : ∀ᵐ ω ∂P, expFunctional X ζ ω < ⊤) (c : ℝ≥0∞) :
    lap (expFunctionalLaw X ζ P) c = ∫⁻ ω, en (c * expFunctional X ζ ω) ∂P := by
  rw [lap, expFunctionalLaw, lintegral_map' (by fun_prop)
    (aemeasurable_expFunctional hX hζ).ennreal_toReal]
  refine lintegral_congr_ae ?_
  filter_upwards [hfin] with ω hω
  rw [ENNReal.ofReal_toReal hω.ne]

/-- The exponential functional is almost surely positive. -/
lemma ae_expFunctional_pos (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P) :
    ∀ᵐ ω ∂P, 0 < expFunctional X ζ ω := by
  have h1 : P (ζ ⁻¹' Ioi 0) = 1 := by
    have h := lifetimeLaw_Ioi q 0
    rw [← hζ.law, Measure.map_apply hζ.measurable measurableSet_Ioi] at h
    simpa [surv] using h
  have h2 : ∀ᵐ ω ∂P, 0 < ζ ω := (prob_compl_eq_zero_iff
    (hζ.measurable measurableSet_Ioi)).2 h1
  filter_upwards [h2, hX.ae_expPath] with ω h2 h3
  obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
  have hs0' : 0 < s := by exact_mod_cast hs0
  have hsub : Iio s ⊆ alive (ζ ω) := fun u hu ↦
    lt_trans (ENNReal.coe_lt_coe.2 hu) hs
  have hm : Measurable fun s ↦ ENNReal.ofReal (Real.exp (X s ω)) :=
    (congrArg Measurable (funext h3)).mp (measurable_expPath_right _)
  refine lt_of_lt_of_le ?_ (lintegral_mono_set hsub)
  rw [setLIntegral_pos_iff hm]
  have : (Function.support fun s ↦ ENNReal.ofReal (Real.exp (X s ω))) = univ := by
    ext u; simp [Real.exp_pos]
  rw [this, univ_inter, leb_Iio]
  exact_mod_cast hs0'

lemma isPositiveLaw_law (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    (hfin : ∀ᵐ ω ∂P, expFunctional X ζ ω < ⊤) : IsPositiveLaw (expFunctionalLaw X ζ P) := by
  have hm := (aemeasurable_expFunctional hX hζ).ennreal_toReal
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).2 inferInstance, ?_⟩
  rw [expFunctionalLaw, Measure.map_apply_of_aemeasurable hm measurableSet_Iic]
  refine measure_mono_null (fun ω hω ↦ ?_)
    (ae_iff.1 ((ae_expFunctional_pos hX hζ).and hfin))
  intro h
  exact absurd (ENNReal.toReal_pos h.1.ne' h.2.ne) (not_lt.2 hω)

/-- **Uniqueness.** If a probability measure `μ` on `(0, ∞)` satisfies (2) for the test functions
`g(t) = z exp (-z t)`, `z > 0`, then the exponential functional is almost surely finite and `μ` is
its law. -/
theorem law_eq_of_renewalEquation (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {μ : Measure ℝ} (hμ : IsPositiveLaw μ)
    (h : ∀ z : ℝ, 0 < z → RenewalEquation (potential X ζ P) μ (expTest z)) :
    (∀ᵐ ω ∂P, expFunctional X ζ ω < ⊤) ∧ μ = expFunctionalLaw X ζ P := by
  have := hμ.prob
  have key : ∀ z : ℝ, 0 < z →
      ∫⁻ ω, en (ENNReal.ofReal z * expFunctional X ζ ω) ∂P = lap μ (ENNReal.ofReal z) :=
    fun z hz ↦ lintegral_en_expFunctional hX hζ (measurable_lap μ)
      (fun z hz ↦ lap_add_pot hX hζ hμ hz (h z hz)) hz
  have hIm := aemeasurable_expFunctional hX hζ
  have hnull : NullMeasurableSet {ω | expFunctional X ζ ω < ⊤} P :=
    hIm.nullMeasurable measurableSet_Iio
  have hle : ∀ n : ℕ, lap μ (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      ≤ P {ω | expFunctional X ζ ω < ⊤} := fun n ↦ by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [← key _ hn, ← lintegral_indicator_one₀ hnull]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : expFunctional X ζ ω < ⊤
    · rw [indicator_of_mem (show ω ∈ {ω | expFunctional X ζ ω < ⊤} from hω)]
      exact en_le_one _
    · rw [not_lt_top_iff.1 hω, ENNReal.mul_top (by simpa using hn), en_top]
      exact zero_le
  have hlim : Tendsto (fun n : ℕ ↦ lap μ (ENNReal.ofReal (1 / ((n : ℝ) + 1)))) atTop (𝓝 1) := by
    have e : (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂μ := by simp
    rw [e]
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ by fun_prop)
      (fun n ↦ ae_of_all _ fun x ↦ en_le_one _) (by simp) ?_
    filter_upwards [hμ.ae_pos] with x hx
    have h1 : ∀ n : ℕ, en (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ENNReal.ofReal x)
        = ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1) * x))) := fun n ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), en_ofReal (by positivity)]
    simp only [h1]
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(1 / ((n : ℝ) + 1) * x))) atTop (𝓝 1) := by
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const x
      have h4 := (Real.continuous_exp.tendsto _).comp h3.neg
      simpa [Function.comp_def] using h4
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp h2
  have hone : P {ω | expFunctional X ζ ω < ⊤} = 1 :=
    le_antisymm prob_le_one (le_of_tendsto' hlim hle)
  have hfin : ∀ᵐ ω ∂P, expFunctional X ζ ω < ⊤ := (prob_compl_eq_zero_iff₀ hnull).2 hone
  refine ⟨hfin, ?_⟩
  have hν := isPositiveLaw_law hX hζ hfin
  have := hν.prob
  have hμ0 := hμ.ae_pos.mono fun x hx ↦ hx.le
  have hν0 := hν.ae_pos.mono fun x hx ↦ hx.le
  refine ext_of_laplace hμ0 hν0 fun t ht ↦ ?_
  rw [mgf_eq_lap hμ0 ht, mgf_eq_lap hν0 ht, lap_law hX hζ hfin, key (-t) (by linarith)]

/-! ### Existence -/

/-- The integral of the exponential of the path between `s` and `z`. -/
def remain (x : ℝ≥0 → ℝ) (s : ℝ≥0) (z : ℝ≥0∞) : ℝ≥0∞ := ∫⁻ u in Ici s ∩ alive z, expPath x u ∂leb

lemma measurable_remain :
    Measurable fun p : ((ℝ≥0 → ℝ) × ℝ≥0) × ℝ≥0∞ ↦ remain p.1.1 p.1.2 p.2 := by
  have h : Measurable fun p : (((ℝ≥0 → ℝ) × ℝ≥0) × ℝ≥0∞) × ℝ≥0 ↦
      {p : (((ℝ≥0 → ℝ) × ℝ≥0) × ℝ≥0∞) × ℝ≥0 | p.1.1.2 ≤ p.2 ∧ (p.2 : ℝ≥0∞) < p.1.2}.indicator
        (fun p ↦ expPath p.1.1.1 p.2) p := by
    have h1 : Measurable fun p : (((ℝ≥0 → ℝ) × ℝ≥0) × ℝ≥0∞) × ℝ≥0 ↦ expPath p.1.1.1 p.2 :=
      measurable_expPath_comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
        measurable_snd
    exact h1.indicator ((measurableSet_le (measurable_snd.comp (measurable_fst.comp measurable_fst))
      measurable_snd).inter (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd)
        (measurable_snd.comp measurable_fst)))
  refine (congrArg Measurable (funext fun p ↦ ?_)).mp (h.lintegral_prod_right' (ν := leb))
  rw [remain, ← lintegral_indicator (measurableSet_Ici.inter (measurableSet_alive _))]
  rfl

/-- **Existence.** If the exponential functional is almost surely finite, its law satisfies (2)
for every nonnegative Borel function. -/
theorem renewalEquation_law (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    (hfin : ∀ᵐ ω ∂P, expFunctional X ζ ω < ⊤) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    RenewalEquation (potential X ζ P) (expFunctionalLaw X ζ P) g := by
  have hY := hX.measurable_path
  have hζm := hζ.measurable
  have hν := isPositiveLaw_law hX hζ hfin
  have := hν.prob
  have hIm := (aemeasurable_expFunctional hX hζ).ennreal_toReal
  -- the integrand for a path `x`, the exponential of the current position and a residual lifetime
  let Ψ : ℝ≥0 → (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ → ℝ≥0∞ := fun s p z ↦
    expPath p.1 s * g (expPath p.1 s * total p.2 z).toReal
  have hΨ : Measurable fun p : (ℝ≥0 × ℝ≥0∞) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) ↦ Ψ p.1.1 p.2 p.1.2 := by
    have h1 : Measurable fun p : (ℝ≥0 × ℝ≥0∞) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) ↦ expPath p.2.1 p.1.1 :=
      measurable_expPath_comp (measurable_fst.comp measurable_snd)
        (measurable_fst.comp measurable_fst)
    have h2 : Measurable fun p : (ℝ≥0 × ℝ≥0∞) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) ↦ total p.2.2 p.1.2 :=
      measurable_total_comp (measurable_snd.comp measurable_snd)
        (measurable_snd.comp measurable_fst)
    exact h1.mul (hg.comp (h1.mul h2).ennreal_toReal)
  have hinner : Measurable fun y : ℝ ↦ ∫⁻ x in Ioi (0 : ℝ), g (Real.exp y * x)
      ∂expFunctionalLaw X ζ P := by
    have : Measurable fun p : ℝ × ℝ ↦ g (Real.exp p.1 * p.2) := by fun_prop
    exact this.lintegral_prod_right'
  rw [RenewalEquation, lintegral_tail hg, lintegral_potential_surv hX hζ (by fun_prop)]
  -- the left side, along the path
  have hmL : Measurable fun x : ℝ ↦ ∫⁻ t in Ioo 0 x, g t := by
    have hm : Measurable fun p : ℝ × ℝ ↦
        {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator (fun p ↦ g p.2) p :=
      (hg.comp measurable_snd).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
    refine (congrArg Measurable (funext fun x ↦ ?_)).mp (hm.lintegral_prod_right' (ν := volume))
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  have hS := measurableSet_before hζ
  let F : Ω × ℝ≥0 → ℝ≥0∞ := {p : Ω × ℝ≥0 | (p.2 : ℝ≥0∞) < ζ p.1}.indicator fun p ↦
    expPath (fun t ↦ X t p.1) p.2 * g (remain (fun t ↦ X t p.1) p.2 (ζ p.1)).toReal
  have hF : Measurable F := by
    have h1 : Measurable fun p : Ω × ℝ≥0 ↦ expPath (fun t ↦ X t p.1) p.2 :=
      measurable_expPath_comp (hY.comp measurable_fst) measurable_snd
    have h2 : Measurable fun p : Ω × ℝ≥0 ↦ remain (fun t ↦ X t p.1) p.2 (ζ p.1) :=
      measurable_remain.comp (((hY.comp measurable_fst).prodMk measurable_snd).prodMk
        (hζm.comp measurable_fst))
    exact (h1.mul (hg.comp h2.ennreal_toReal)).indicator hS
  calc _ = ∫⁻ ω, (∫⁻ t in Ioo 0 (expFunctional X ζ ω).toReal, g t) ∂P := by
        rw [expFunctionalLaw, lintegral_map' hmL.aemeasurable hIm]
    _ = ∫⁻ ω, ∫⁻ s, F (ω, s) ∂leb ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hX.ae_total ζ, hfin] with ω h1 h2
        rw [← h1] at h2 ⊢
        have h3 := lintegral_remaining (measurable_expPath_right fun t ↦ X t ω)
          (measurableSet_alive (ζ ω)) h2.ne hg
        refine h3.symm.trans ?_
        rw [← lintegral_indicator (measurableSet_alive _)]
        rfl
    _ = ∫⁻ s, ∫⁻ ω, F (ω, s) ∂P ∂leb :=
        lintegral_lintegral_swap (f := fun ω s ↦ F (ω, s)) hF.aemeasurable
    _ = _ := by
        refine lintegral_congr fun s ↦ ?_
        have hΨs : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0∞ ↦ Ψ s (p.1, shift s p.1) p.2 :=
          hΨ.comp (f := fun p : (ℝ≥0 → ℝ) × ℝ≥0∞ ↦ ((s, p.2), (p.1, shift s p.1)))
            ((measurable_const.prodMk measurable_snd).prodMk
              (measurable_fst.prodMk ((measurable_shift s).comp measurable_fst)))
        have e1 : ∫⁻ ω, F (ω, s) ∂P = ∫⁻ ω, (Ioi (s : ℝ≥0∞)).indicator
            (fun z ↦ Ψ s (fun t ↦ X t ω, shift s fun t ↦ X t ω) (z - s)) (ζ ω) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hX.cadlag] with ω hω
          by_cases h : (s : ℝ≥0∞) < ζ ω
          · rw [indicator_of_mem (show ζ ω ∈ Ioi (s : ℝ≥0∞) from h)]
            refine (indicator_of_mem (show (ω, s) ∈ {p : Ω × ℝ≥0 | (p.2 : ℝ≥0∞) < ζ p.1}
              from h) _).trans ?_
            simp only [Ψ, remain, lintegral_remaining_eq hω.isRightContinuous]
          · rw [indicator_of_notMem (show ζ ω ∉ Ioi (s : ℝ≥0∞) from h)]
            exact indicator_of_notMem (show (ω, s) ∉ {p : Ω × ℝ≥0 | (p.2 : ℝ≥0∞) < ζ p.1}
              from h) _
        have hind : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0∞ ↦ (Ioi (s : ℝ≥0∞)).indicator
            (fun z ↦ Ψ s (p.1, shift s p.1) (z - s)) p.2 := by
          have : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0∞ ↦ Ψ s (p.1, shift s p.1) (p.2 - s) :=
            hΨs.comp (f := fun p : (ℝ≥0 → ℝ) × ℝ≥0∞ ↦ (p.1, p.2 - s)) (by fun_prop)
          exact this.indicator (measurable_snd measurableSet_Ioi)
        let φ : ℝ≥0∞ → ℝ≥0∞ := fun z ↦ ∫⁻ ω, Ψ s (fun t ↦ X t ω, shift s fun t ↦ X t ω) z ∂P
        have hφ : Measurable φ := by
          have : Measurable fun p : ℝ≥0∞ × Ω ↦
              Ψ s (fun t ↦ X t p.2, shift s fun t ↦ X t p.2) p.1 :=
            hΨs.comp (f := fun p : ℝ≥0∞ × Ω ↦ ((fun t ↦ X t p.2), p.1))
              ((hY.comp measurable_snd).prodMk measurable_fst)
          exact this.lintegral_prod_right' (ν := P)
        have e2 : ∀ z, ∫⁻ ω, (Ioi (s : ℝ≥0∞)).indicator
            (fun z ↦ Ψ s (fun t ↦ X t ω, shift s fun t ↦ X t ω) (z - s)) z ∂P
            = (Ioi (s : ℝ≥0∞)).indicator (fun z ↦ φ (z - s)) z := fun z ↦ by
          by_cases hz : z ∈ Ioi (s : ℝ≥0∞) <;> simp [hz, φ]
        have hΨz : ∀ z, Measurable fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ Ψ s p z := fun z ↦
          hΨ.comp (measurable_prodMk_left (x := (s, z)))
        have e3 : ∀ z, φ z = ∫⁻ ω, ∫⁻ ω', Ψ s (fun t ↦ X t ω, fun t ↦ X t ω') z ∂P ∂P := fun z ↦ by
          have h1 := hX.lintegral_markov s (hΨz z)
          have hst : ∀ᵐ ω ∂P, expPath (stop s fun t ↦ X t ω) s = expPath (fun t ↦ X t ω) s := by
            filter_upwards [hX.cadlag] with ω hω
            exact expPath_stop_self hω.isRightContinuous s
          refine Eq.trans (lintegral_congr_ae ?_) (h1.trans (lintegral_congr_ae ?_))
          · filter_upwards [hst] with ω hω
            simp only [Ψ, hω]
          · filter_upwards [hst] with ω hω
            simp only [Ψ, hω]
        have hΨ3 : Measurable fun p : (ℝ≥0∞ × Ω) × Ω ↦
            Ψ s (fun t ↦ X t p.1.2, fun t ↦ X t p.2) p.1.1 :=
          hΨ.comp (f := fun p : (ℝ≥0∞ × Ω) × Ω ↦
              ((s, p.1.1), ((fun t ↦ X t p.1.2), (fun t ↦ X t p.2))))
            ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
              ((hY.comp (measurable_snd.comp measurable_fst)).prodMk (hY.comp measurable_snd)))
        rw [e1, hζ.lintegral_pair hX hind]
        simp only [e2]
        rw [lintegral_memoryless q s hφ]
        simp only [e3]
        rw [lintegral_lintegral_swap (f := fun z ω ↦
          ∫⁻ ω', Ψ s (fun t ↦ X t ω, fun t ↦ X t ω') z ∂P)
          (hΨ3.lintegral_prod_right' (ν := P)).aemeasurable]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hX.ae_expPath] with ω hω
        have hpair := hζ.lintegral_pair hX
          (Φ := fun p ↦ Ψ s (fun t ↦ X t ω, p.1) p.2)
          (hΨ.comp (f := fun p : (ℝ≥0 → ℝ) × ℝ≥0∞ ↦ ((s, p.2), ((fun t ↦ X t ω), p.1)))
            ((measurable_const.prodMk measurable_snd).prodMk
              (measurable_const.prodMk measurable_fst)))
        refine hpair.symm.trans ?_
        have hgm : Measurable fun x ↦ g (Real.exp (X s ω) * x) := by fun_prop
        rw [hν.restrict, expFunctionalLaw, lintegral_map' hgm.aemeasurable hIm]
        have hgm2 : AEMeasurable (fun ω' ↦ g (Real.exp (X s ω) * (expFunctional X ζ ω').toReal)) P :=
          hgm.comp_aemeasurable hIm
        rw [← lintegral_const_mul'' _ hgm2]
        refine lintegral_congr_ae ?_
        filter_upwards [hX.ae_total ζ] with ω' hω'
        simp only [Ψ, hω s, hω', ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- A probability measure on `(0, ∞)` solves (2) for every nonnegative Borel function exactly when
the exponential functional is almost surely finite with this law. By `law_eq_of_renewalEquation`,
the exponential test functions already suffice for the forward direction. -/
theorem renewalEquation_iff (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {μ : Measure ℝ} (hμ : IsPositiveLaw μ) :
    (∀ g, Measurable g → RenewalEquation (potential X ζ P) μ g) ↔
      (∀ᵐ ω ∂P, expFunctional X ζ ω < ⊤) ∧ μ = expFunctionalLaw X ζ P := by
  constructor
  · exact fun h ↦ law_eq_of_renewalEquation hX hζ hμ fun z _ ↦ h _ (measurable_expTest z)
  · rintro ⟨hfin, rfl⟩ g hg
    exact renewalEquation_law hX hζ hfin hg

/-- A probability solution of (2) exists exactly when the exponential functional is almost surely
finite. -/
theorem exists_solution_iff (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P) :
    (∃ μ, IsPositiveLaw μ ∧ ∀ g, Measurable g → RenewalEquation (potential X ζ P) μ g) ↔
      ∀ᵐ ω ∂P, expFunctional X ζ ω < ⊤ := by
  constructor
  · rintro ⟨μ, hμ, h⟩
    exact ((renewalEquation_iff hX hζ hμ).1 h).1
  · exact fun hfin ↦ ⟨_, isPositiveLaw_law hX hζ hfin, fun g hg ↦ renewalEquation_law hX hζ hfin hg⟩

/-- The solution is unique when it exists. -/
theorem existsUnique_solution (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    (hfin : ∀ᵐ ω ∂P, expFunctional X ζ ω < ⊤) :
    ∃! μ, IsPositiveLaw μ ∧ ∀ g, Measurable g → RenewalEquation (potential X ζ P) μ g :=
  ⟨expFunctionalLaw X ζ P, ⟨isPositiveLaw_law hX hζ hfin, fun _ hg ↦
    renewalEquation_law hX hζ hfin hg⟩, fun _ hμ ↦ ((renewalEquation_iff hX hζ hμ.1).1 hμ.2).2⟩

end Process

/-! ### Densities and equation (1) -/

/-- `k` is a probability density on `(0, ∞)`. Its values outside `(0, ∞)` are ignored. -/
structure IsPositiveDensity (k : ℝ → ℝ) : Prop where
  measurable : Measurable k
  nonneg : ∀ t, 0 < t → 0 ≤ k t
  mass : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (k t) = 1

/-- Equation (1): `∫_t^∞ k(x) dx = ∫ k(t e^{-y}) U(dy)` for almost every `t > 0`. -/
def DensityEquation (U : Measure ℝ) (k : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    ∫⁻ x in Ioi t, ENNReal.ofReal (k x) = ∫⁻ y, ENNReal.ofReal (k (t * Real.exp (-y))) ∂U

/-- The probability measure on `(0, ∞)` with density `k`. -/
def densityLaw (k : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (k t)

lemma isPositiveLaw_densityLaw {k : ℝ → ℝ} (hk : IsPositiveDensity k) :
    IsPositiveLaw (densityLaw k) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hk.mass]
  · rw [densityLaw, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi, Ioc_self,
      Measure.restrict_empty, lintegral_zero_measure]

lemma densityLaw_Ioi (k : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    densityLaw k (Ioi t) = ∫⁻ x in Ioi t, ENNReal.ofReal (k x) := by
  rw [densityLaw, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left ht.le]

lemma lintegral_Ioi_scale {c : ℝ} (hc : 0 < c) (G : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), G t = ENNReal.ofReal c * ∫⁻ x in Ioi (0 : ℝ), G (c * x) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) (f := fun x ↦ c * x)
    (f' := fun _ ↦ c) measurableSet_Ioi
    (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt)
    (fun x _ y _ hxy ↦ mul_left_cancel₀ hc.ne' hxy) G
  rw [image_mul_left_Ioi hc, mul_zero, abs_of_pos hc] at h
  rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- For a law with density `k`, the right side of (2) is the integral of `g` against the right side
of (1). -/
lemma renewal_rhs_density {U : Measure ℝ} [SFinite U] {k : ℝ → ℝ} (hk : Measurable k)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, ENNReal.ofReal (Real.exp y) * ∫⁻ x in Ioi (0 : ℝ), g (Real.exp y * x) ∂densityLaw k ∂U
      = ∫⁻ t in Ioi (0 : ℝ), g t * ∫⁻ y, ENNReal.ofReal (k (t * Real.exp (-y))) ∂U := by
  have h1 : ∀ y, ENNReal.ofReal (Real.exp y)
      * ∫⁻ x in Ioi (0 : ℝ), g (Real.exp y * x) ∂densityLaw k
      = ∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (k (t * Real.exp (-y))) := fun y ↦ by
    have hgy : Measurable fun x ↦ g (Real.exp y * x) := by fun_prop
    rw [lintegral_Ioi_scale (Real.exp_pos y), densityLaw, restrict_withDensity measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_self,
      lintegral_withDensity_eq_lintegral_mul _ hk.ennreal_ofReal hgy]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    have : Real.exp y * x * Real.exp (-y) = x := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [this, Pi.mul_apply, mul_comm]
  have hm : Measurable fun p : ℝ × ℝ ↦ g p.2 * ENNReal.ofReal (k (p.2 * Real.exp (-p.1))) := by
    fun_prop
  simp only [h1]
  rw [lintegral_lintegral_swap (f := fun y t ↦ g t * ENNReal.ofReal (k (t * Real.exp (-y))))
    hm.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  have : Measurable fun y ↦ ENNReal.ofReal (k (t * Real.exp (-y))) := by fun_prop
  rw [lintegral_const_mul _ this]

/-- For densities, equation (1) is equivalent to equation (2) for all nonnegative Borel
functions. -/
theorem densityEquation_iff_renewalEquation {U : Measure ℝ} [SFinite U] {k : ℝ → ℝ}
    (hk : IsPositiveDensity k) :
    DensityEquation U k ↔ ∀ g, Measurable g → RenewalEquation U (densityLaw k) g := by
  have hkm := hk.measurable
  have hL : ∀ g : ℝ → ℝ≥0∞, ∫⁻ t in Ioi (0 : ℝ), g t * densityLaw k (Ioi t)
      = ∫⁻ t in Ioi (0 : ℝ), g t * ∫⁻ x in Ioi t, ENNReal.ofReal (k x) := fun g ↦
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp only [densityLaw_Ioi k (show 0 < t from ht)]
  constructor
  · intro h g hg
    rw [RenewalEquation, renewal_rhs_density hkm hg, hL]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with t ht
    rw [ht]
  · intro h
    have hm1 : Measurable fun t ↦ ∫⁻ x in Ioi t, ENNReal.ofReal (k x) :=
      Antitone.measurable fun a b hab ↦ lintegral_mono_set (Ioi_subset_Ioi hab)
    have hm2 : Measurable fun t ↦ ∫⁻ y, ENNReal.ofReal (k (t * Real.exp (-y))) ∂U := by
      have : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (k (p.1 * Real.exp (-p.2))) := by fun_prop
      exact this.lintegral_prod_right'
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm1 hm2 fun A hA _ ↦ ?_
    have h1 := h (A.indicator 1) (measurable_one.indicator hA)
    rw [RenewalEquation, renewal_rhs_density hkm (measurable_one.indicator hA), hL] at h1
    have e : ∀ (G : ℝ → ℝ≥0∞) t, A.indicator 1 t * G t = A.indicator G t := fun G t ↦ by
      by_cases ht : t ∈ A <;> simp [ht]
    have e1 := e fun t ↦ ∫⁻ x in Ioi t, ENNReal.ofReal (k x)
    have e2 := e fun t ↦ ∫⁻ y, ENNReal.ofReal (k (t * Real.exp (-y))) ∂U
    simp only [e1, e2] at h1
    rwa [lintegral_indicator hA, lintegral_indicator hA] at h1

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {q : ℝ≥0}

instance : SFinite (potential X ζ P) := by unfold potential; infer_instance

/-- A probability density solves (1) exactly when the exponential functional is almost surely
finite and has this density. -/
theorem densityEquation_iff_law (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P) {k : ℝ → ℝ}
    (hk : IsPositiveDensity k) :
    DensityEquation (potential X ζ P) k ↔
      (∀ᵐ ω ∂P, expFunctional X ζ ω < ⊤) ∧ expFunctionalLaw X ζ P = densityLaw k := by
  rw [densityEquation_iff_renewalEquation hk,
    renewalEquation_iff hX hζ (isPositiveLaw_densityLaw hk), eq_comm (a := densityLaw k)]

/-- **The Arista–Rivero uniqueness conjecture**, with or without killing: two probability densities
on `(0, ∞)` that solve (1) agree almost everywhere. -/
theorem densityEquation_unique (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {k₁ k₂ : ℝ → ℝ} (hk₁ : IsPositiveDensity k₁) (hk₂ : IsPositiveDensity k₂)
    (h₁ : DensityEquation (potential X ζ P) k₁) (h₂ : DensityEquation (potential X ζ P) k₂) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), k₁ t = k₂ t := by
  have e : densityLaw k₁ = densityLaw k₂ :=
    ((densityEquation_iff_law hX hζ hk₁).1 h₁).2.symm.trans
      ((densityEquation_iff_law hX hζ hk₂).1 h₂).2
  have h := (withDensity_eq_iff_of_sigmaFinite hk₁.measurable.ennreal_ofReal.aemeasurable
    hk₂.measurable.ennreal_ofReal.aemeasurable).1 e
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with t ht ht0
  exact (ENNReal.ofReal_eq_ofReal_iff (hk₁.nonneg t ht0) (hk₂.nonneg t ht0)).1 ht

/-- The infinite lifetime is a lifetime of rate `0`. -/
lemma isLifetime_top : IsLifetime (fun _ ↦ ⊤) X 0 P where
  measurable := measurable_const
  law := by simp [lifetimeLaw]
  indep := indepFun_const_right _ _

/-- The unkilled case, as in the original question. The process is not assumed to drift to minus
infinity: by `densityEquation_iff_law` the hypotheses already force `∫₀^∞ exp (X_s) ds` to be almost
surely finite. -/
theorem densityEquation_unique_unkilled (hX : IsLevyProcess X P)
    {k₁ k₂ : ℝ → ℝ} (hk₁ : IsPositiveDensity k₁) (hk₂ : IsPositiveDensity k₂)
    (h₁ : DensityEquation (potential X (fun _ ↦ ⊤) P) k₁)
    (h₂ : DensityEquation (potential X (fun _ ↦ ⊤) P) k₂) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), k₁ t = k₂ t :=
  densityEquation_unique hX isLifetime_top hk₁ hk₂ h₁ h₂

end Process

/-! ### Stability -/

/-- The Laplace transform `f(z) = ∫ exp (-z x) μ(dx)`. -/
def laplace (μ : Measure ℝ) (z : ℝ) : ℝ := ∫ x, Real.exp (-(z * x)) ∂μ

/-- `E exp (-z I)`, with `exp (-z ∞) = 0`. -/
def laplaceFunctional {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (P : Measure Ω) (z : ℝ) : ℝ :=
  ∫ ω, if expFunctional X ζ ω = ⊤ then 0 else Real.exp (-(z * (expFunctional X ζ ω).toReal)) ∂P

/-- The expected integral `E ∫₀^ζ r_s f(r_s) ds` with `r_s = z exp (X_s)`. -/
def laplacePotential {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (P : Measure Ω) (μ : Measure ℝ) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ s in alive (ζ ω),
    ENNReal.ofReal (z * Real.exp (X s ω) * laplace μ (z * Real.exp (X s ω))) ∂leb ∂P

/-- The residual `D(z) = f(z) + E ∫₀^ζ r_s f(r_s) ds - 1`. -/
def residual {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (P : Measure Ω) (μ : Measure ℝ) (z : ℝ) : ℝ :=
  laplace μ z + (laplacePotential X ζ P μ z).toReal - 1

lemma ofReal_laplace {μ : Measure ℝ} (hμ : IsPositiveLaw μ) {z : ℝ} (hz : 0 < z) :
    ENNReal.ofReal (laplace μ z) = lap μ (ENNReal.ofReal z) := by
  have := hμ.prob
  have h1 : Integrable (fun x ↦ Real.exp (-(z * x))) μ := by
    refine Integrable.of_bound (C := 1) (by fun_prop) ?_
    filter_upwards [hμ.ae_pos] with x hx
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
    positivity
  rw [laplace, ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    lap]
  refine lintegral_congr_ae ?_
  filter_upwards [hμ.ae_pos] with x hx
  rw [← ENNReal.ofReal_mul hz.le, en_ofReal (by positivity)]

lemma laplace_nonneg (μ : Measure ℝ) (z : ℝ) : 0 ≤ laplace μ z :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

lemma laplace_eq {μ : Measure ℝ} (hμ : IsPositiveLaw μ) {z : ℝ} (hz : 0 < z) :
    laplace μ z = (lap μ (ENNReal.ofReal z)).toReal := by
  rw [← ofReal_laplace hμ hz, ENNReal.toReal_ofReal (laplace_nonneg μ z)]

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {q : ℝ≥0}

omit [IsProbabilityMeasure P] in
lemma laplaceFunctional_eq (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P) {z : ℝ}
    (hz : 0 < z) :
    laplaceFunctional X ζ P z = (∫⁻ ω, en (ENNReal.ofReal z * expFunctional X ζ ω) ∂P).toReal := by
  have hm : AEMeasurable (fun ω ↦ en (ENNReal.ofReal z * expFunctional X ζ ω)) P :=
    measurable_en.comp_aemeasurable ((aemeasurable_expFunctional hX hζ).const_mul _)
  rw [← integral_toReal hm (ae_of_all _ fun ω ↦ (en_ne_top _).lt_top), laplaceFunctional]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases h : expFunctional X ζ ω = ⊤
  · have : ENNReal.ofReal z * ⊤ = ⊤ := ENNReal.mul_top (by simpa using hz)
    simp [h, this, en_top]
  · have h2 : ENNReal.ofReal z * expFunctional X ζ ω ≠ ⊤ := ENNReal.mul_ne_top (by simp) h
    simp only [h, ite_false, en, h2]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hz.le]

lemma laplacePotential_eq (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {μ : Measure ℝ} (hμ : IsPositiveLaw μ) {z : ℝ} (hz : 0 < z) :
    laplacePotential X ζ P μ z = pot X P q (lap μ) (ENNReal.ofReal z) := by
  have := hμ.prob
  have hm : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0 ↦ ENNReal.ofReal z * expPath p.1 p.2
      * lap μ (ENNReal.ofReal z * expPath p.1 p.2) :=
    (measurable_expPath.const_mul _).mul ((measurable_lap μ).comp (measurable_expPath.const_mul _))
  rw [pot, ← hζ.lintegral_alive hX hm, laplacePotential]
  refine lintegral_congr_ae ?_
  filter_upwards [hX.ae_expPath] with ω hω
  refine lintegral_congr fun s ↦ ?_
  have hpos : 0 < z * Real.exp (X s ω) := by positivity
  simp only [hω]
  rw [ENNReal.ofReal_mul hpos.le, ofReal_laplace hμ hpos, ENNReal.ofReal_mul hz.le]

/-- Integration over the times before the lifetime, as an integral on the product space. -/
lemma lintegral_before (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {h : (ℝ≥0 → ℝ) × ℝ≥0 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p in {p : Ω × ℝ≥0 | (p.2 : ℝ≥0∞) < ζ p.1}, h (fun t ↦ X t p.1, p.2) ∂P.prod leb
      = ∫⁻ s, surv q s * ∫⁻ ω, h (fun t ↦ X t ω, s) ∂P ∂leb := by
  have hS := measurableSet_before hζ
  have hm : Measurable fun p : Ω × ℝ≥0 ↦ h (fun t ↦ X t p.1, p.2) :=
    hh.comp ((hX.measurable_path.comp measurable_fst).prodMk measurable_snd)
  rw [← hζ.lintegral_alive hX hh, ← lintegral_indicator hS,
    lintegral_prod _ (hm.indicator hS).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [← lintegral_indicator (measurableSet_alive _)]
  rfl

/-- The weight `r_s exp (-A_s) D(r_s)` of the stability formula, with `r_s = z exp (X_s)` and
`A_s = ∫₀^s r_u du`. -/
def errorWeight {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (P : Measure Ω) (μ : Measure ℝ) (z : ℝ) (ω : Ω) (s : ℝ≥0) : ℝ :=
  z * Real.exp (X s ω) * Real.exp (-∫ u in Iio s, z * Real.exp (X u ω) ∂leb)
    * residual X ζ P μ (z * Real.exp (X s ω))

/-- The two properties of the weighted error used below: its integral in terms of the
transforms, and its bound. -/
lemma errorWeight_integral (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {μ : Measure ℝ} (hμ : IsPositiveLaw μ)
    (hfin : ∀ z : ℝ, 0 < z → laplacePotential X ζ P μ z ≠ ⊤) {z : ℝ} (hz : 0 < z) :
    ∫ ω, ∫ s in alive (ζ ω), errorWeight X ζ P μ z ω s ∂leb ∂P
        = (laplacePotential X ζ P μ z).toReal - (1 - laplaceFunctional X ζ P z) ∧
      ∀ ε : ℝ, (∀ r : ℝ, 0 < r → |residual X ζ P μ r| ≤ ε) →
        |∫ ω, ∫ s in alive (ζ ω), errorWeight X ζ P μ z ω s ∂leb ∂P| ≤ ε := by
  have := hμ.prob
  have hS := measurableSet_before hζ
  have hY := hX.measurable_path
  set S := {p : Ω × ℝ≥0 | (p.2 : ℝ≥0∞) < ζ p.1} with hSdef
  set c := ENNReal.ofReal z with hc
  have hlap := measurable_lap μ
  have hpot := measurable_pot (q := q) hX hlap
  let w : (ℝ≥0 → ℝ) × ℝ≥0 → ℝ≥0∞ := fun p ↦ c * expPath p.1 p.2 * en (c * total p.1 p.2)
  let v : (ℝ≥0 → ℝ) × ℝ≥0 → ℝ≥0∞ := fun p ↦
    pot X P q (lap μ) (c * expPath p.1 p.2) + lap μ (c * expPath p.1 p.2)
  have hwm : Measurable w := (measurable_expPath.const_mul c).mul (measurable_en.comp
    ((measurable_total_comp measurable_fst
      (measurable_coe_nnreal_ennreal.comp measurable_snd)).const_mul c))
  have hvm : Measurable v := (hpot.comp (measurable_expPath.const_mul c)).add
    (hlap.comp (measurable_expPath.const_mul c))
  let Y : Ω × ℝ≥0 → (ℝ≥0 → ℝ) × ℝ≥0 := fun p ↦ (fun t ↦ X t p.1, p.2)
  have hYm : Measurable Y := (hY.comp measurable_fst).prodMk measurable_snd
  have h1 : ∫⁻ p in S, w (Y p) * v (Y p) ∂P.prod leb = laplacePotential X ζ P μ z := by
    rw [laplacePotential_eq hX hζ hμ hz, ← pot_cancel hX hlap (c := c) ENNReal.ofReal_ne_top]
    exact lintegral_before hX hζ (hwm.mul hvm)
  have h2 : ∫⁻ p in S, w (Y p) ∂P.prod leb
      + ∫⁻ ω, en (c * expFunctional X ζ ω) ∂P = 1 := by
    rw [← mass_add_en hX hζ (c := c) ENNReal.ofReal_ne_top]
    congr 1
    exact lintegral_before hX hζ hwm
  have h1f : ∫⁻ p in S, w (Y p) * v (Y p) ∂P.prod leb ≠ ⊤ := by rw [h1]; exact hfin z hz
  have h2le : ∫⁻ p in S, w (Y p) ∂P.prod leb ≤ 1 := le_self_add.trans h2.le
  have h2f : ∫⁻ p in S, w (Y p) ∂P.prod leb ≠ ⊤ := (h2le.trans_lt ENNReal.one_lt_top).ne
  have hwY : Measurable fun p ↦ w (Y p) := hwm.comp hYm
  have hwvY : Measurable fun p ↦ w (Y p) * v (Y p) := hwY.mul (hvm.comp hYm)
  have hi1 := integrable_toReal_of_lintegral_ne_top hwvY.aemeasurable h1f
  have hi2 := integrable_toReal_of_lintegral_ne_top hwY.aemeasurable h2f
  -- the integrand
  have hae : ∀ᵐ p ∂P.prod leb, errorWeight X ζ P μ z p.1 p.2
        = (w (Y p) * v (Y p)).toReal - (w (Y p)).toReal ∧
      errorWeight X ζ P μ z p.1 p.2
        = (w (Y p)).toReal * residual X ζ P μ (z * Real.exp (X p.2 p.1)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hX.ae_expPath,
      Measure.quasiMeasurePreserving_fst.ae hX.cadlag] with p hp hcad
    have hr : 0 < z * Real.exp (X p.2 p.1) := by positivity
    have hcr : c * expPath (fun t ↦ X t p.1) p.2 = ENNReal.ofReal (z * Real.exp (X p.2 p.1)) := by
      rw [hp, ENNReal.ofReal_mul hz.le]
    have hv : (v (Y p)).toReal = residual X ζ P μ (z * Real.exp (X p.2 p.1)) + 1 := by
      simp only [v, Y]
      rw [hcr, ← laplacePotential_eq hX hζ hμ hr, ENNReal.toReal_add (hfin _ hr)
        ((lap_le_one μ _).trans_lt ENNReal.one_lt_top).ne, ← laplace_eq hμ hr, residual]
      ring
    have hA : Real.exp (-∫ u in Iio p.2, z * Real.exp (X u p.1) ∂leb)
        = (en (c * total (fun t ↦ X t p.1) p.2)).toReal := by
      have ht : total (fun t ↦ X t p.1) p.2 ≠ ⊤ := by
        rw [total, alive_coe]; exact lintegral_expPath_ne_top hcad _
      have hne : c * total (fun t ↦ X t p.1) p.2 ≠ ⊤ := ENNReal.mul_ne_top (by simp [hc]) ht
      have hm : Measurable fun u ↦ Real.exp (X u p.1) := by
        have := (measurable_expPath_right fun t ↦ X t p.1).ennreal_toReal
        refine (congrArg Measurable (funext fun u ↦ ?_)).mp this
        rw [hp, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      have e : ∫ u in Iio p.2, z * Real.exp (X u p.1) ∂leb
          = (c * total (fun t ↦ X t p.1) p.2).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦ by positivity)
          (hm.const_mul z).aestronglyMeasurable, total, alive_coe,
          ← lintegral_const_mul _ (measurable_expPath_right _)]
        congr 1
        refine lintegral_congr fun u ↦ ?_
        rw [hp, ENNReal.ofReal_mul hz.le]
      rw [e, en, ite_eq_right hne, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have hw : (w (Y p)).toReal = z * Real.exp (X p.2 p.1)
        * Real.exp (-∫ u in Iio p.2, z * Real.exp (X u p.1) ∂leb) := by
      simp only [w, Y]
      rw [ENNReal.toReal_mul, hcr, ENNReal.toReal_ofReal hr.le, hA]
    constructor
    · rw [ENNReal.toReal_mul, hv, hw, errorWeight]; ring
    · rw [hw, errorWeight]
  have hae' := ae_restrict_of_ae (s := S) hae
  have hiG : Integrable (fun p : Ω × ℝ≥0 ↦ errorWeight X ζ P μ z p.1 p.2)
      ((P.prod leb).restrict S) :=
    (hi1.sub hi2).congr (hae'.mono fun p hp ↦ hp.1.symm)
  have hiter : ∫ ω, ∫ s in alive (ζ ω), errorWeight X ζ P μ z ω s ∂leb ∂P
      = ∫ p in S, errorWeight X ζ P μ z p.1 p.2 ∂P.prod leb := by
    rw [← integral_indicator hS, integral_prod _ ((integrable_indicator_iff hS).2 hiG)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [← integral_indicator (measurableSet_alive _)]
    rfl
  rw [hiter]
  constructor
  · rw [integral_congr_ae (hae'.mono fun p hp ↦ hp.1), integral_sub hi1 hi2,
      integral_toReal hwvY.aemeasurable (ae_lt_top hwvY h1f),
      integral_toReal hwY.aemeasurable (ae_lt_top hwY h2f), h1, laplaceFunctional_eq hX hζ hz]
    have h3 := congrArg ENNReal.toReal h2
    have h4 : ∫⁻ ω, en (c * expFunctional X ζ ω) ∂P ≠ ⊤ :=
      ((le_add_self.trans h2.le).trans_lt ENNReal.one_lt_top).ne
    rw [ENNReal.toReal_add h2f h4, ENNReal.toReal_one] at h3
    rw [← h3]
    ring
  · intro ε hε
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 1 one_pos)
    calc _ ≤ ∫ p in S, |errorWeight X ζ P μ z p.1 p.2| ∂P.prod leb := abs_integral_le_integral_abs
      _ ≤ ∫ p in S, (w (Y p)).toReal * ε ∂P.prod leb := by
          refine integral_mono_ae hiG.abs (hi2.mul_const ε) (hae'.mono fun p hp ↦ ?_)
          simp only
          rw [hp.2, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hε _ (by positivity)) ENNReal.toReal_nonneg
      _ = (∫⁻ p in S, w (Y p) ∂P.prod leb).toReal * ε := by
          rw [integral_mul_const, integral_toReal hwY.aemeasurable (ae_lt_top hwY h2f)]
      _ ≤ 1 * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε0
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h2le)
      _ = ε := one_mul ε

/-- **The stability formula.** For a candidate law whose residual is finite at every `z > 0`,
`f(z) - E exp (-z I) = D(z) - E ∫₀^ζ r_s exp (-A_s) D(r_s) ds`. -/
theorem stability_formula (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {μ : Measure ℝ} (hμ : IsPositiveLaw μ)
    (hfin : ∀ z : ℝ, 0 < z → laplacePotential X ζ P μ z ≠ ⊤) {z : ℝ} (hz : 0 < z) :
    laplace μ z - laplaceFunctional X ζ P z
      = residual X ζ P μ z
        - ∫ ω, ∫ s in alive (ζ ω),
            z * Real.exp (X s ω) * Real.exp (-∫ u in Iio s, z * Real.exp (X u ω) ∂leb)
              * residual X ζ P μ (z * Real.exp (X s ω)) ∂leb ∂P := by
  have h := (errorWeight_integral hX hζ hμ hfin hz).1
  simp only [errorWeight] at h
  rw [h, residual]
  ring

/-- **Stability.** If the residual is finite and at most `ε` in absolute value for every `z > 0`,
the Laplace transform of the candidate law is within `2 ε` of that of the exponential
functional. -/
theorem stability (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P)
    {μ : Measure ℝ} (hμ : IsPositiveLaw μ)
    (hfin : ∀ z : ℝ, 0 < z → laplacePotential X ζ P μ z ≠ ⊤) {ε : ℝ}
    (hε : ∀ z : ℝ, 0 < z → |residual X ζ P μ z| ≤ ε) {z : ℝ} (hz : 0 < z) :
    |laplace μ z - laplaceFunctional X ζ P z| ≤ 2 * ε := by
  have h1 := stability_formula hX hζ hμ hfin hz
  have h2 := (errorWeight_integral hX hζ hμ hfin hz).2 ε hε
  simp only [errorWeight] at h2
  rw [h1]
  refine (abs_sub _ _).trans ?_
  linarith [hε z hz]

/-- **Stability for densities.** An essential uniform error `ε` in equation (1) gives the bound
`2 ε` for the Laplace transforms. -/
theorem stability_density (hX : IsLevyProcess X P) (hζ : IsLifetime ζ X q P) {k : ℝ → ℝ}
    (hk : IsPositiveDensity k) {ε : ℝ}
    (hε : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∫⁻ y, ENNReal.ofReal (k (t * Real.exp (-y))) ∂potential X ζ P ≠ ⊤ ∧
      |(∫⁻ x in Ioi t, ENNReal.ofReal (k x)).toReal
        - (∫⁻ y, ENNReal.ofReal (k (t * Real.exp (-y))) ∂potential X ζ P).toReal| ≤ ε)
    {z : ℝ} (hz : 0 < z) :
    |laplace (densityLaw k) z - laplaceFunctional X ζ P z| ≤ 2 * ε := by
  have hμ := isPositiveLaw_densityLaw hk
  have := hμ.prob
  have hε0 : 0 ≤ ε := by
    have : (volume.restrict (Ioi (0 : ℝ))) ≠ 0 := by simp
    have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.2 this
    obtain ⟨t, ht⟩ := hε.exists
    exact (abs_nonneg _).trans ht.2
  let R : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ y, ENNReal.ofReal (k (t * Real.exp (-y))) ∂potential X ζ P
  have hE : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      R t ≤ densityLaw k (Ioi t) + ENNReal.ofReal ε ∧
      densityLaw k (Ioi t) ≤ R t + ENNReal.ofReal ε := by
    filter_upwards [hε, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    rw [← densityLaw_Ioi k ht0] at ht
    have hT : densityLaw k (Ioi t) ≠ ⊤ := measure_ne_top _ _
    have hRt : R t ≠ ⊤ := ht.1
    have h : -ε ≤ (densityLaw k (Ioi t)).toReal - (R t).toReal ∧
        (densityLaw k (Ioi t)).toReal - (R t).toReal ≤ ε := abs_le.1 ht.2
    constructor
    · rw [← ENNReal.ofReal_toReal hRt, ← ENNReal.ofReal_toReal hT,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε0]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [← ENNReal.ofReal_toReal hRt, ← ENNReal.ofReal_toReal hT,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε0]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmass : ∀ z : ℝ, 0 < z → ∫⁻ t in Ioi (0 : ℝ), expTest z t ≤ 1 := fun z hz ↦ by
    have h := lintegral_expTest_add hz ⊤
    have e : {t : ℝ | ENNReal.ofReal t < ⊤} = univ := by ext; simp
    rw [e, indicator_univ] at h
    exact le_self_add.trans h.le
  have hbd : ∀ z : ℝ, 0 < z → ∀ F G : ℝ → ℝ≥0∞, Measurable G →
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), F t ≤ G t + ENNReal.ofReal ε) →
      ∫⁻ t in Ioi (0 : ℝ), expTest z t * F t
        ≤ (∫⁻ t in Ioi (0 : ℝ), expTest z t * G t) + ENNReal.ofReal ε := fun z hz F G hG hFG ↦ by
    calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), (expTest z t * G t + expTest z t * ENNReal.ofReal ε) := by
          refine lintegral_mono_ae (hFG.mono fun t ht ↦ ?_)
          rw [← mul_add]; gcongr
      _ = (∫⁻ t in Ioi (0 : ℝ), expTest z t * G t)
          + (∫⁻ t in Ioi (0 : ℝ), expTest z t) * ENNReal.ofReal ε := by
          have hm : Measurable fun t ↦ expTest z t * G t := (measurable_expTest z).mul hG
          rw [lintegral_add_left hm,
            lintegral_mul_const _ (measurable_expTest z)]
      _ ≤ _ := by
          gcongr
          exact (mul_le_mul_left (hmass z hz) _).trans (one_mul _).le
  have hRm : Measurable R := by
    have hkm := hk.measurable
    have : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (k (p.1 * Real.exp (-p.2))) := by fun_prop
    exact this.lintegral_prod_right'
  have hTm : Measurable fun t ↦ densityLaw k (Ioi t) :=
    Antitone.measurable fun a b hab ↦ measure_mono (Ioi_subset_Ioi hab)
  have hV : ∀ z : ℝ, 0 < z →
      laplacePotential X ζ P (densityLaw k) z = ∫⁻ t in Ioi (0 : ℝ), expTest z t * R t :=
    fun z hz ↦ by
      rw [laplacePotential_eq hX hζ hμ hz, ← lintegral_potential_expTest hX hζ hμ hz,
        renewal_rhs_density hk.measurable (measurable_expTest z)]
  have hle : ∀ z : ℝ, 0 < z → laplacePotential X ζ P (densityLaw k) z ≠ ⊤ ∧
      |residual X ζ P (densityLaw k) z| ≤ ε := fun z hz ↦ by
    have h1 := hbd z hz R _ hTm (hE.mono fun _ h ↦ h.1)
    have h2 := hbd z hz _ R hRm (hE.mono fun _ h ↦ h.2)
    rw [← hV z hz] at h1 h2
    have h3 := lintegral_tail_expTest hμ hz
    set T := ∫⁻ t in Ioi (0 : ℝ), expTest z t * densityLaw k (Ioi t) with hT
    have hTf : T ≠ ⊤ := ((le_self_add.trans h3.le).trans_lt ENNReal.one_lt_top).ne
    have hVf : laplacePotential X ζ P (densityLaw k) z ≠ ⊤ :=
      (h1.trans_lt (ENNReal.add_lt_top.2 ⟨hTf.lt_top, ENNReal.ofReal_lt_top⟩)).ne
    refine ⟨hVf, ?_⟩
    have h4 := congrArg ENNReal.toReal h3
    rw [ENNReal.toReal_add hTf ((lap_le_one _ _).trans_lt ENNReal.one_lt_top).ne,
      ← laplace_eq hμ hz, ENNReal.toReal_one] at h4
    have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hTf, ENNReal.ofReal_ne_top⟩) h1
    have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hVf, ENNReal.ofReal_ne_top⟩) h2
    rw [ENNReal.toReal_add hTf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε0] at h5
    rw [ENNReal.toReal_add hVf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε0] at h6
    rw [residual, abs_le]
    constructor <;> linarith
  exact stability hX hζ hμ (fun z hz ↦ (hle z hz).1) (fun z hz ↦ (hle z hz).2) hz

end Process

end

end AristaRiveroUniqueness
