import Conjectures.HausdorffMeasuresPlaneLine.Partition
import Conjectures.HausdorffMeasuresPlaneLine.Isodiametric
import Conjectures.HausdorffMeasuresPlaneLine.Defs
import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Measure

/-!
# The two spaces are isomorphic under the continuum hypothesis

The complement of a σ-finite set contains σ-finite sets of infinite measure. For this we translate
a line in the plane and a Cantor set of dimension one half on the line. This replaces the theorem of
Besicovitch and Davies on subsets of finite measure.
-/

open MeasureTheory Set Filter Topology Cardinal
open scoped ENNReal NNReal MeasureTheory Real

namespace HausdorffMeasuresPlaneLine

/-- Translation argument: if some set `K` is σ-finite of infinite measure, then the complement of
every σ-finite set contains such a set. -/
theorem exists_sf_disjoint {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {H V : Measure E} [SigmaFinite V] [V.IsAddRightInvariant] (hV : V ≠ 0)
    (hinv : ∀ (t : E) (A : Set E), H ((fun x => t + x) ⁻¹' A) = H A)
    (hnull : ∀ B, MeasurableSet B → H B < ∞ → V B = 0) {K : Set E} (hK : SF H K) (hKt : H K = ∞)
    (A : Set E) (hA : SF H A) : ∃ F ⊆ Aᶜ, SF H F ∧ H F = ∞ := by
  have hAm := hA.measurableSet
  have hKm := hK.measurableSet
  have hVA : V A = 0 := by
    obtain ⟨t, ht, rfl⟩ := hA
    exact measure_iUnion_null fun n => hnull _ (ht n).1 (ht n).2
  have hsf : SigmaFinite (H.restrict K) := by
    obtain ⟨t, ht, h⟩ := hK
    refine ⟨⟨⟨fun n => t n ∪ Kᶜ, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
    · rw [Measure.restrict_apply' hKm]
      refine (measure_mono (t := t n) ?_).trans_lt (ht n).2
      rintro x ⟨hx | hx, hxK⟩
      · exact hx
      · exact absurd hxK hx
    · rw [← iUnion_union, ← h, union_compl_self]
  have hm : MeasurableSet {p : E × E | p.1 + p.2 ∈ A} := measurable_add hAm
  have h0 : (V.prod (H.restrict K)) {p : E × E | p.1 + p.2 ∈ A} = 0 := by
    rw [Measure.prod_apply_symm hm, lintegral_eq_zero_of_ae_eq_zero]
    refine Eventually.of_forall fun x => ?_
    show V ((fun t => t + x) ⁻¹' A) = 0
    rw [measure_preimage_add_right, hVA]
  have h1 := Measure.ae_ae_of_ae_prod (show ∀ᵐ p ∂(V.prod (H.restrict K)), p.1 + p.2 ∉ A by
    rw [ae_iff]; simpa using h0)
  have : (ae V).NeBot := ae_neBot.2 hV
  obtain ⟨t, ht⟩ := h1.exists
  rw [ae_iff, Measure.restrict_apply' hKm] at ht
  simp only [not_not] at ht
  have hBm : MeasurableSet {x | t + x ∈ A} := (measurable_const_add t) hAm
  refine ⟨(fun x => -t + x) ⁻¹' (K \ {x | t + x ∈ A}), ?_, ?_, ?_⟩
  · intro x hx h
    exact hx.2 (by simpa using h)
  · obtain ⟨s, hs, h⟩ := hK.diff hBm
    refine ⟨fun n => (fun x => -t + x) ⁻¹' s n, fun n => ⟨(measurable_const_add _) (hs n).1, ?_⟩, ?_⟩
    · rw [hinv]; exact (hs n).2
    · rw [h, preimage_iUnion]
  · rw [hinv]
    have h2 : H K ≤ H ({x | t + x ∈ A} ∩ K) + H (K \ {x | t + x ∈ A}) := by
      refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
      by_cases h : t + x ∈ A
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨hx, h⟩
    rw [ht, zero_add, hKt] at h2
    exact top_unique h2

/-! ### The line -/

section Cantor

/-- The point with base four digits `0` and `2` given by a binary sequence. -/
private noncomputable def four (ε : ℕ → Fin 2) : ℝ :=
  Real.ofDigits (b := 4) fun i => if ε i = 0 then 0 else 2

private theorem four_dist {ε δ : ℕ → Fin 2} (n : ℕ) (h : ∀ i < n, ε i = δ i) (h0 : ε n = 0)
    (h1 : δ n = 1) : (4 ^ (n + 1) : ℝ)⁻¹ ≤ four δ - four ε := by
  set a : ℕ → Fin 4 := fun i => if ε i = 0 then 0 else 2 with ha
  set c : ℕ → Fin 4 := fun i => if δ i = 0 then 0 else 2 with hc
  have e1 := Real.ofDigits_eq_sum_add_ofDigits a (n + 1)
  have e2 := Real.ofDigits_eq_sum_add_ofDigits c (n + 1)
  have hs : ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm c i :=
    Finset.sum_congr rfl fun i hi => by
      simp only [Real.ofDigitsTerm, ha, hc, h i (Finset.mem_range.1 hi)]
  rw [Finset.sum_range_succ] at e1 e2
  have t1 : Real.ofDigitsTerm a n = 0 := by simp [Real.ofDigitsTerm, ha, h0]
  have t2 : Real.ofDigitsTerm c n = 2 * (4 ^ (n + 1) : ℝ)⁻¹ := by
    simp [Real.ofDigitsTerm, hc, h1]
  have b1 := Real.ofDigits_le_one fun i => a (i + (n + 1))
  have b2 := Real.ofDigits_nonneg fun i => c (i + (n + 1))
  have hp : (0 : ℝ) < (4 ^ (n + 1) : ℝ)⁻¹ := by positivity
  show _ ≤ Real.ofDigits c - Real.ofDigits a
  rw [e1, e2, hs, t1, t2]
  push_cast
  nlinarith

private theorem four_holder (ε δ : ℕ → Fin 2) :
    |Real.ofDigits ε - Real.ofDigits δ| ≤ 2 * |four ε - four δ| ^ (1 / 2 : ℝ) := by
  classical
  by_cases h : ε = δ
  · subst h; simp
  have hex : ∃ n, ε n ≠ δ n := Function.ne_iff.1 h
  set n := Nat.find hex with hn
  have hlt : ∀ i < n, ε i = δ i := fun i hi => not_not.1 (Nat.find_min hex hi)
  have hne : ε n ≠ δ n := Nat.find_spec hex
  have h1 : (4 ^ (n + 1) : ℝ)⁻¹ ≤ |four ε - four δ| := by
    by_cases h0 : ε n = 0
    · have h2 : δ n = 1 := by
        have : δ n ≠ 0 := fun h' => hne (h0.trans h'.symm)
        exact Fin.eq_one_of_ne_zero _ this
      exact (four_dist n hlt h0 h2).trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · have h2 : ε n = 1 := Fin.eq_one_of_ne_zero _ h0
      have h3 : δ n = 0 := by
        by_contra h'
        exact hne (h2.trans (Fin.eq_one_of_ne_zero _ h').symm)
      exact (four_dist n (fun i hi => (hlt i hi).symm) h3 h2).trans (le_abs_self _)
  have h2 := Real.abs_ofDigits_sub_ofDigits_le hlt
  have h3 : ((2 : ℕ) ^ n : ℝ)⁻¹ = 2 * ((4 ^ (n + 1) : ℝ)⁻¹) ^ (1 / 2 : ℝ) := by
    have : (4 ^ (n + 1) : ℝ)⁻¹ = ((2 ^ (n + 1) : ℝ)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity), pow_succ]
    push_cast; field_simp
  rw [h3] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h1 (by norm_num)) (by norm_num))

/-- The Cantor set of numbers with base four digits `0` and `2`. -/
private def cantor : Set ℝ := range four

private theorem isCompact_cantor : IsCompact cantor := by
  refine isCompact_range (Real.continuous_ofDigits.comp ?_)
  refine continuous_pi fun i => ?_
  exact (continuous_of_discreteTopology (f := fun j : Fin 2 => if j = 0 then (0 : Fin 4) else 2)).comp
    (continuous_apply i)

private theorem cantor_subset : cantor ⊆ Icc 0 1 := by
  rintro _ ⟨ε, rfl⟩
  exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

private theorem cantor_lt_top : μH[1 / 2] cantor < ∞ := by
  have h : μH[1 / 2] cantor ≤ liminf (fun n : ℕ => ∑ w : Fin n → Fin 2,
      Metric.ediam (four '' {ε | ∀ i : Fin n, ε i = w i}) ^ (1 / 2 : ℝ)) atTop := by
    refine Measure.hausdorffMeasure_le_liminf_sum _ _ (fun n : ℕ => ENNReal.ofReal ((4 ^ n)⁻¹))
      ?_ _ ?_ ?_
    · rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)))
    · exact Eventually.of_forall fun n w => ediam_le n w
    · refine Eventually.of_forall fun n => ?_
      rintro _ ⟨ε, rfl⟩
      exact mem_iUnion.2 ⟨fun i => ε i, ε, fun i => rfl, rfl⟩
  refine h.trans_lt ((liminf_le_of_le (a := 1) ?_ ?_).trans_lt ENNReal.one_lt_top)
  · isBoundedDefault
  · intro b hb
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    calc _ ≤ ∑ _w : Fin n → Fin 2, ENNReal.ofReal ((2 ^ n)⁻¹) := by
          refine Finset.sum_le_sum fun w _ => ?_
          refine (ENNReal.rpow_le_rpow (ediam_le n w) (by norm_num)).trans_eq ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
          congr 1
          have : (4 ^ n : ℝ)⁻¹ = ((2 ^ n : ℝ)⁻¹) ^ 2 := by
            rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
          rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
          simp only [ENNReal.ofReal_ofNat]
          exact ENNReal.mul_inv_cancel (by simp) (by simp)
where
  ediam_le (n : ℕ) (w : Fin n → Fin 2) :
      Metric.ediam (four '' {ε | ∀ i : Fin n, ε i = w i}) ≤ ENNReal.ofReal ((4 ^ n)⁻¹) := by
    refine Metric.ediam_le ?_
    rintro _ ⟨ε, hε, rfl⟩ _ ⟨δ, hδ, rfl⟩
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.abs_ofDigits_sub_ofDigits_le (b := 4)
      (x := fun i => if ε i = 0 then 0 else 2) (y := fun i => if δ i = 0 then 0 else 2) (n := n)
      fun i hi => by rw [hε ⟨i, hi⟩, hδ ⟨i, hi⟩]
    exact_mod_cast this

private theorem cantor_pos : μH[1 / 2] cantor ≠ 0 := by
  intro h
  let f : ℝ → ℝ := fun x => Real.ofDigits (Function.invFun four x)
  have hf : ∀ ε, f (four ε) = Real.ofDigits ε := fun ε => by
    have h1 : four (Function.invFun four (four ε)) = four ε := Function.invFun_eq ⟨ε, rfl⟩
    have := four_holder (Function.invFun four (four ε)) ε
    rw [h1] at this
    simp only [sub_self, abs_zero, one_div] at this
    rw [Real.zero_rpow (by norm_num), mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hh : HolderOnWith 2 (1 / 2) f cantor := by
    rintro _ ⟨ε, rfl⟩ _ ⟨δ, rfl⟩
    rw [hf, hf, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
    have : ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [this, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using four_holder ε δ
  have h1 := hh.hausdorffMeasure_image_le (by norm_num) (zero_le_one (α := ℝ))
  have h2 : ((1 / 2 : ℝ≥0) : ℝ) * 1 = 1 / 2 := by simp
  rw [h2, h, mul_zero, hausdorffMeasure_real] at h1
  have h3 : Icc (0 : ℝ) 1 ⊆ f '' cantor := by
    intro y hy
    obtain ⟨ε, -, rfl⟩ := Real.ofDigits_SurjOn (b := 2) one_lt_two hy
    exact ⟨four ε, ⟨ε, rfl⟩, hf ε⟩
  have h4 := (measure_mono h3).trans h1
  simp at h4

/-- A σ-finite subset of the line of infinite half-dimensional measure. -/
private theorem exists_line_piece : ∃ K : Set ℝ, SF μH[1 / 2] K ∧ μH[1 / 2] K = ∞ := by
  let P : ℕ → Set ℝ := fun n => (fun x => -(2 * n : ℝ) + x) ⁻¹' cantor
  have hm : ∀ n, MeasurableSet (P n) := fun n =>
    (measurable_const_add _) isCompact_cantor.measurableSet
  have hH : ∀ n, μH[1 / 2] (P n) = μH[1 / 2] cantor := fun n =>
    (IsometryEquiv.addLeft (-(2 * n : ℝ))).hausdorffMeasure_preimage _ _
  refine ⟨⋃ n, P n, ⟨P, fun n => ⟨hm n, by rw [hH]; exact cantor_lt_top⟩, rfl⟩, ?_⟩
  rw [measure_iUnion _ hm]
  · simp_rw [hH]; exact ENNReal.tsum_const_eq_top_of_ne_zero cantor_pos
  · intro i j hij
    refine Set.disjoint_left.2 fun x hx hy => hij ?_
    have h1 := cantor_subset hx
    have h2 := cantor_subset hy
    simp only [mem_Icc] at h1 h2
    have a1 : (i : ℝ) < j + 1 := by linarith
    have a2 : (j : ℝ) < i + 1 := by linarith
    have b1 : i < j + 1 := by exact_mod_cast a1
    have b2 : j < i + 1 := by exact_mod_cast a2
    omega

end Cantor

private theorem null_singleton {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℝ} (hd : 0 < d) (x : X) : μH[d] ({x} : Set X) = 0 := by
  have := Measure.nullSingletonClass_hausdorff X hd
  exact measure_singleton x

private theorem line_star (A : Set ℝ) (hA : SF μH[1 / 2] A) :
    ∃ F ⊆ Aᶜ, SF μH[1 / 2] F ∧ μH[1 / 2] F = ∞ := by
  obtain ⟨K, hK, hKt⟩ := exists_line_piece
  refine exists_sf_disjoint (V := volume) (NeZero.ne _) (fun t A => ?_) (fun B hB hf => ?_)
    hK hKt A hA
  · exact (IsometryEquiv.addLeft t).hausdorffMeasure_preimage _ _
  · rcases Measure.hausdorffMeasure_zero_or_top (by norm_num : (1 / 2 : ℝ) < 1) B with h | h
    · rwa [hausdorffMeasure_real] at h
    · exact absurd h hf.ne

/-! ### The plane -/

private theorem volume_le_hausdorff : (volume : Measure ℂ) ≤ μH[2] := by
  refine Measure.le_hausdorffMeasure _ _ 1 one_pos fun s hs => ?_
  have hb : Metric.ediam s ≠ ∞ := (hs.trans_lt ENNReal.one_lt_top).ne
  have := isodiametric s (d := Metric.diam s) fun x hx y hy =>
    Metric.dist_le_diam_of_mem' hb hx hy
  refine this.trans ?_
  have h1 : Metric.ediam s = ENNReal.ofReal (Metric.diam s) := by
    rw [Metric.diam, ENNReal.ofReal_toReal hb]
  rw [h1, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow Metric.diam_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [Real.pi_le_four, sq_nonneg (Metric.diam s)]

private theorem plane_star (A : Set ℂ) (hA : SF μH[1] A) :
    ∃ F ⊆ Aᶜ, SF μH[1] F ∧ μH[1] F = ∞ := by
  have hi : Isometry ((↑) : ℝ → ℂ) := Complex.isometry_ofReal
  have hme : MeasurableEmbedding ((↑) : ℝ → ℂ) := hi.isClosedEmbedding.measurableEmbedding
  have hH : ∀ S : Set ℝ, μH[1] ((↑) '' S : Set ℂ) = volume S := fun S => by
    rw [hi.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]
  have hK : SF μH[1] ((↑) '' (univ : Set ℝ) : Set ℂ) := by
    refine ⟨fun n => (↑) '' spanningSets (volume : Measure ℝ) n, fun n => ⟨?_, ?_⟩, ?_⟩
    · exact hme.measurableSet_image.2 (measurableSet_spanningSets _ n)
    · rw [hH]; exact measure_spanningSets_lt_top _ n
    · rw [← image_iUnion, iUnion_spanningSets]
  refine exists_sf_disjoint (V := volume) (NeZero.ne _) (fun t A => ?_) (fun B hB hf => ?_)
    hK (by rw [hH]; simp) A hA
  · exact (IsometryEquiv.addLeft t).hausdorffMeasure_preimage _ _
  · rcases Measure.hausdorffMeasure_zero_or_top (by norm_num : (1 : ℝ) < 2) B with h | h
    · exact le_antisymm ((volume_le_hausdorff B).trans h.le) bot_le
    · exact absurd h hf.ne

/-- The isometry between the plane and the complex numbers. -/
noncomputable def planeEquiv : Plane ≃ᵢ ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv

theorem isIsomorphism_of_outer {g : Plane ≃ ℝ}
    (h : ∀ A : Set Plane, μH[1 / 2] (g '' A) = μH[1] A) : IsIsomorphism g where
  measure_image A _ := h A
  cara_iff A := by
    rw [cara_iff, cara_iff]
    constructor
    · intro hA T
      have := hA (g '' T)
      rwa [← image_inter g.injective, ← image_sdiff g.injective, h, h, h] at this
    · intro hA T
      have := hA (g ⁻¹' T)
      rw [← h, ← h, ← h, image_inter g.injective, image_sdiff g.injective,
        g.image_preimage] at this
      exact this

/-- **Part 1 of the theorem.** Under the continuum hypothesis the plane with one-dimensional
Hausdorff measure and the line with half-dimensional Hausdorff measure are isomorphic. -/
theorem exists_isomorphism_of_continuum_hypothesis (hCH : continuum.{0} = ℵ₁) :
    ∃ g : Plane ≃ ℝ, IsIsomorphism g := by
  obtain ⟨g, hg⟩ := exists_equiv_of_CH hCH (H := (μH[1] : Measure ℂ))
    (H' := (μH[1 / 2] : Measure ℝ)) (null_singleton one_pos) (null_singleton (by norm_num))
    plane_star line_star
  refine ⟨planeEquiv.toEquiv.trans g, isIsomorphism_of_outer fun A => ?_⟩
  rw [Equiv.coe_trans, image_comp, hg]
  exact planeEquiv.hausdorffMeasure_image _ _

end HausdorffMeasuresPlaneLine
