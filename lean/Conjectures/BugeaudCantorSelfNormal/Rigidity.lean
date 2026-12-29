import Conjectures.BugeaudCantorSelfNormal.Avoid
import Conjectures.BugeaudCantorSelfNormal.Cylinders
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Birkhoff
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Invariant probabilities dominated by affine images

An invariant probability of the greedy map that is absolutely continuous with respect to a mixture
of affine images of a homogeneous self-similar law is the Rényi–Parry probability.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

variable {b : ℝ}

/-- The mixture `∫ (y ↦ a y + t)_* μ dΠ(a, t)` of affine images of `μ`. -/
noncomputable def affineMix (Pi : Measure (ℝ × ℝ)) (μ : Measure ℝ) : Measure ℝ :=
  (Pi.prod μ).map fun z => z.1.1 * z.2 + z.1.2

lemma affineMix_apply (Pi : Measure (ℝ × ℝ)) (μ : Measure ℝ) [SFinite μ] {A : Set ℝ}
    (hA : MeasurableSet A) :
    affineMix Pi μ A = ∫⁻ z, μ.map (fun y => z.1 * y + z.2) A ∂Pi := by
  rw [affineMix, Measure.map_apply (by fun_prop) hA,
    Measure.prod_apply (hA.preimage (by fun_prop))]
  refine lintegral_congr fun z => ?_
  rw [Measure.map_apply (by fun_prop) hA]
  rfl

lemma affineMix_null {Pi : Measure (ℝ × ℝ)} (hPi : Pi {z | z.1 = 0} = 0) {μ : Measure ℝ} [SFinite μ]
    {A : Set ℝ} (hA : MeasurableSet A)
    (h : ∀ a t : ℝ, a ≠ 0 → μ.map (fun y => a * y + t) A = 0) : affineMix Pi μ A = 0 := by
  rw [affineMix_apply Pi μ hA, lintegral_eq_zero_of_ae_eq_zero]
  have h1 : ∀ᵐ z ∂Pi, z.1 ≠ 0 := measure_eq_zero_iff_ae_notMem.1 hPi
  filter_upwards [h1] with z hz
  exact h _ _ hz

lemma measurableSet_biasedSet (b : ℝ) (w : List ℕ) (δ : ℝ) (m : ℕ) :
    MeasurableSet (biasedSet b w δ m) :=
  measurableSet_digs b m {l | δ * m ≤ |(occ w l : ℝ) - m * freq b w|}

lemma goodCount_eq (b : ℝ) (w : List ℕ) (δ : ℝ) (m N : ℕ) (x : ℝ) :
    (goodCount b w δ m N x : ℝ)
      = birkhoffSum ((greedy b)^[m]) ((biasedSet b w δ m)ᶜ.indicator (1 : ℝ → ℝ)) N x := by
  classical
  rw [goodCount, birkhoffSum, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Function.iterate_mul]
  by_cases h : (greedy b)^[m * k] x ∈ biasedSet b w δ m <;> simp [h]

lemma measurable_goodCount (b : ℝ) (w : List ℕ) (δ : ℝ) (m N : ℕ) :
    Measurable fun x => (goodCount b w δ m N x : ℝ) := by
  simp only [goodCount_eq, birkhoffSum]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_one.indicator (measurableSet_biasedSet b w δ m).compl).comp
    (((measurable_greedy b).iterate m).iterate k)

/-- Affine images of a homogeneous self-similar law have no atoms. -/
lemma affine_singleton {n : ℕ} {p u : Fin n → ℝ} {r : ℝ} (hp : Weights p) (hn : 2 ≤ n)
    (hu : Function.Injective u) (hr0 : 0 < r) (hr1 : r < 1) {a : ℝ} (t : ℝ) (ha : a ≠ 0) (x : ℝ) :
    (ssLaw p r u).map (fun y => a * y + t) {x} = 0 := by
  obtain ⟨C, α, -, hα0, -, hF⟩ := exists_frostman hp hr0 hr1 hn hu
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have h1 := hF ((x - t) / a) 0 le_rfl
  rw [Real.zero_rpow hα0.ne', mul_zero, ENNReal.ofReal_zero, add_zero, Icc_self] at h1
  refine le_antisymm ((measure_mono fun y hy => ?_).trans h1) zero_le
  simp only [mem_preimage, mem_singleton_iff] at hy ⊢
  rw [← hy]; field_simp; ring

/-- **Identifying an invariant measure from affine copies.** -/
theorem rigidity (hSh : ShmerkinConvolution) {n : ℕ} {p u : Fin n → ℝ} {r : ℝ} (hp : Weights p)
    (hn : 2 ≤ n) (hu : Function.Injective u) (hr0 : 0 < r) (hr1 : r < 1) (hsep : ExpSep r u)
    (hb : 1 < b) (hirr : Irrational (Real.log b / Real.log r)) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) (hinv : ν.map (greedy b) = ν)
    {Pi : Measure (ℝ × ℝ)} (hPi : Pi {z | z.1 = 0} = 0) (hac : ν ≪ affineMix Pi (ssLaw p r u)) :
    ν = parry b := by
  have hP := isProbabilityMeasure_parry hb
  have hμ := isProbabilityMeasure_ssLaw hp r u
  have hT : MeasurePreserving (greedy b) ν ν := ⟨measurable_greedy b, hinv⟩
  have hsub1 : (Ico (0 : ℝ) 1)ᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ {1} := by
    intro x hx
    by_cases h : x ∈ Icc (0 : ℝ) 1
    · exact Or.inr (by
        by_contra h1; exact hx ⟨h.1, lt_of_le_of_ne h.2 h1⟩)
    · exact Or.inl h
  have hνI : ν (Ico (0 : ℝ) 1)ᶜ = 0 := by
    refine measure_mono_null hsub1 (measure_union_null hν (hac ?_))
    exact affineMix_null hPi (measurableSet_singleton _) fun a t ha =>
      affine_singleton hp hn hu hr0 hr1 t ha 1
  have hPI : parry b (Ico (0 : ℝ) 1)ᶜ = 0 := by
    refine measure_mono_null hsub1 (measure_union_null (parry_compl_Icc) ?_)
    exact parry_absolutelyContinuous (by simp)
  refine ext_cyl hb hνI hPI fun w hw => ?_
  by_contra hne
  set f := (cyl b w).indicator (1 : ℝ → ℝ) with hf
  set c := freq b w with hc
  have hfm : Measurable f := measurable_indicator_cyl hb w
  have hfi : Integrable f ν := Integrable.of_bound hfm.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (indicator_cyl_mem b w x).1]; exact (indicator_cyl_mem b w x).2)
  have hBk := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT hfi
  set g := ν[f | MeasurableSpace.invariants (greedy b)] with hg
  have hle := MeasurableSpace.invariants_le (greedy b)
  have hgm : Measurable[MeasurableSpace.invariants (greedy b)] g :=
    stronglyMeasurable_condExp.measurable
  have hgint : ∫ x, g x ∂ν ≠ c := by
    rw [hg, integral_condExp hle, hf, integral_indicator_one (measurableSet_cyl hb w)]
    exact fun h => hne ((measureReal_eq_measureReal_iff).1 h)
  -- a positive bias on an invariant set
  obtain ⟨δ, hδ, hEpos⟩ : ∃ δ : ℝ, 0 < δ ∧ ν {x | 2 * δ < |g x - c|} ≠ 0 := by
    by_contra! h
    refine hgint ?_
    have h1 : ∀ᵐ x ∂ν, ∀ k : ℕ, ¬ 2 * (1 / ((k : ℝ) + 1)) < |g x - c| :=
      ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (h _ (by positivity))
    have h2 : ∀ᵐ x ∂ν, g x = c := by
      filter_upwards [h1] with x hx
      have h3 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      have h4 := ge_of_tendsto' h3 fun k => not_lt.1 (hx k)
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h4 (abs_nonneg _)))
    rw [integral_congr_ae h2]; simp
  set E := {x | 2 * δ < |g x - c|} with hE
  have hEinv : MeasurableSet[MeasurableSpace.invariants (greedy b)] E :=
    hgm (measurableSet_lt measurable_const (by fun_prop : Measurable fun y : ℝ => |y - c|))
  obtain ⟨hEm, hET⟩ := MeasurableSpace.measurableSet_invariants.1 hEinv
  have hTE : MeasurePreserving (greedy b) (ν.restrict E) (ν.restrict E) := by
    have := hT.restrict_preimage hEm
    rwa [hET] at this
  obtain ⟨ε, hε, havoid⟩ := avoid hSh hp hn hu hr0 hr1 hsep hb hirr hw hδ
  -- blocks without a bias become rare on `E`
  have hrare : Tendsto (fun m => ν.restrict E (biasedSet b w δ m)ᶜ) atTop (𝓝 0) := by
    have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := ν.restrict E)
      atTop (A := ∅) (As := fun m => (biasedSet b w δ m)ᶜ) MeasurableSet.empty
      (fun m => (measurableSet_biasedSet b w δ m).compl) ?_
    · simpa using h1
    filter_upwards [ae_restrict_of_ae hBk, ae_restrict_mem hEm,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hνI)] with x hx hxE hxI
    have hxI := not_not.1 hxI
    have h2 : ∀ᶠ m : ℕ in atTop, 2 * δ < |birkhoffAverage ℝ (greedy b) f m x - c| :=
      ((hx.sub_const c).abs).eventually (lt_mem_nhds hxE)
    obtain ⟨m0, hm0⟩ := exists_nat_ge (w.length / δ)
    filter_upwards [h2, eventually_ge_atTop m0, eventually_ge_atTop 1] with m hm1 hm2 hm3
    simp only [mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    have hm4 : (0 : ℝ) < m := by exact_mod_cast hm3
    have hm5 : (w.length : ℝ) ≤ δ * m := by
      have : w.length / δ ≤ m := hm0.trans (by exact_mod_cast hm2)
      rwa [div_le_iff₀ hδ, mul_comm] at this
    have h3 := occ_le_birkhoffSum (b := b) hw m hxI
    have h4 := birkhoffSum_le_occ (b := b) hw m hxI
    rw [← hf] at h3 h4
    have h5 : |birkhoffSum (greedy b) f m x - m * c|
        = m * |birkhoffAverage ℝ (greedy b) f m x - c| := by
      rw [birkhoffAverage, smul_eq_mul, ← abs_of_pos hm4, ← abs_mul, abs_of_pos hm4]
      congr 1; field_simp
    have h6 : m * (2 * δ) < |birkhoffSum (greedy b) f m x - m * c| := by rw [h5]; gcongr
    have h7 : |birkhoffSum (greedy b) f m x - m * c|
        ≤ |(occ w (digs b m x) : ℝ) - m * c| + w.length := by
      have h8 : birkhoffSum (greedy b) f m x - m * c
          = ((occ w (digs b m x) : ℝ) - m * c) + (birkhoffSum (greedy b) f m x
            - occ w (digs b m x)) := by ring
      rw [h8]
      refine (abs_add_le _ _).trans ?_
      gcongr
      rw [abs_of_nonneg (by linarith)]; linarith
    change δ * m ≤ |(occ w (digs b m x) : ℝ) - m * freq b w|
    linarith
  have hE0 : 0 < ν.restrict E univ := by
    rw [Measure.restrict_apply_univ]; exact pos_iff_ne_zero.2 hEpos
  have hsmall : ∀ᶠ m in atTop, ν.restrict E (biasedSet b w δ m)ᶜ
      < ENNReal.ofReal ε * ν.restrict E univ :=
    hrare.eventually (gt_mem_nhds (ENNReal.mul_pos (by simpa using hε) hE0.ne'))
  obtain ⟨m, hm1, hm2⟩ := (hsmall.and havoid).exists
  set F := (biasedSet b w δ m)ᶜ.indicator (1 : ℝ → ℝ) with hF
  have hFm : MeasurableSet (biasedSet b w δ m)ᶜ := (measurableSet_biasedSet b w δ m).compl
  have hFi : Integrable F (ν.restrict E) := (integrable_const (1 : ℝ)).indicator hFm
  have hBk2 := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp (hTE.iterate m) hFi
  set G := (ν.restrict E)[F | MeasurableSpace.invariants ((greedy b)^[m])] with hG
  have hGi : ∫ x, G x ∂(ν.restrict E) = (ν.restrict E).real (biasedSet b w δ m)ᶜ := by
    rw [hG, integral_condExp (MeasurableSpace.invariants_le _), hF, integral_indicator_one hFm]
  have hnot : ¬ ∀ᵐ x ∂(ν.restrict E), ε ≤ G x := by
    intro h
    have h1 := integral_mono_ae (integrable_const ε) integrable_condExp h
    rw [← hG, hGi, integral_const, smul_eq_mul] at h1
    have h2 : (ν.restrict E).real (biasedSet b w δ m)ᶜ < ε * (ν.restrict E).real univ := by
      have h3 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).2 hm1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] at h3
    linarith
  refine hnot ?_
  set X := {x | x ∈ Ico (0 : ℝ) 1 ∧ ∀ᶠ N : ℕ in atTop, (goodCount b w δ m N x : ℝ) ≤ ε * N} with hX
  have hXm : MeasurableSet X := by
    have h1 : X = Ico 0 1 ∩ ⋃ N₀ : ℕ, ⋂ N : ℕ, ⋂ _ : N₀ ≤ N,
        {x | (goodCount b w δ m N x : ℝ) ≤ ε * N} := by
      ext x; simp [hX]
    rw [h1]
    exact measurableSet_Ico.inter (MeasurableSet.iUnion fun N₀ => MeasurableSet.iInter fun N =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_goodCount b w δ m N)
        measurable_const)
  have hX0 : ν X = 0 := hac (affineMix_null hPi hXm hm2)
  filter_upwards [hBk2, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hX0),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hνI)] with x hx hxX hxI
  by_contra hlt
  refine hxX ⟨not_not.1 hxI, ?_⟩
  filter_upwards [hx.eventually (gt_mem_nhds (not_le.1 hlt)), eventually_ge_atTop 1] with N hN hN1
  have hN2 : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [birkhoffAverage, smul_eq_mul, inv_mul_lt_iff₀ hN2] at hN
  rw [goodCount_eq, mul_comm]
  exact hN.le

end BugeaudCantorSelfNormal
