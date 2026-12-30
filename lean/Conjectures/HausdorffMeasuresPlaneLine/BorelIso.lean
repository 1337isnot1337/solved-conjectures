import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# The isomorphism theorem for infinite measures without atoms

A σ-finite infinite measure without atoms on a standard Borel space is isomorphic to Lebesgue
measure on the positive half-line.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

section Cdf

variable (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν]

/-- The distribution function of a finite measure on the line. -/
noncomputable def distr (x : ℝ) : ℝ := ν.real (Iic x)

variable {ν}

omit [NullSingletonClass ν] in
theorem distr_mono : Monotone (distr ν) := fun _ _ h =>
  measureReal_mono (Iic_subset_Iic.2 h)

omit [NullSingletonClass ν] in
theorem measureReal_Ioc {a b : ℝ} (h : a ≤ b) : ν.real (Ioc a b) = distr ν b - distr ν a := by
  rw [distr, distr, ← Iic_union_Ioc_eq_Iic h, measureReal_union (Iic_disjoint_Ioc le_rfl)
    measurableSet_Ioc]
  ring

theorem continuous_distr : Continuous (distr ν) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [distr_mono.continuousAt_iff_leftLim_eq_rightLim]
  have hr : Tendsto (distr ν) (𝓝[>] x) (𝓝 (distr ν x)) := by
    have := tendsto_measure_biInter_gt (μ := ν) (s := fun r => Iic r) (a := x)
      (fun r _ => measurableSet_Iic.nullMeasurableSet) (fun i j _ h => Iic_subset_Iic.2 h)
      ⟨x + 1, by simp, measure_ne_top _ _⟩
    have h2 : ⋂ r, ⋂ (_ : r > x), Iic r = Iic x := by
      ext y; simp only [mem_iInter, mem_Iic]
      exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense h, fun h r hr => h.trans hr.le⟩
    rw [h2] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have hl : Tendsto (distr ν) (𝓝[<] x) (𝓝 (distr ν x)) := by
    have := tendsto_measure_biInter_gt (μ := ν) (s := fun r : ℝ => Ioc (x - r) x) (a := 0)
      (fun r _ => measurableSet_Ioc.nullMeasurableSet)
      (fun i j _ h => Ioc_subset_Ioc_left (by linarith)) ⟨1, by simp, measure_ne_top _ _⟩
    have h2 : ⋂ r, ⋂ (_ : r > (0 : ℝ)), Ioc (x - r) x = {x} := by
      ext y; simp only [mem_iInter, mem_Ioc, mem_singleton_iff]
      constructor
      · intro h
        refine le_antisymm (h 1 one_pos).2 (le_of_not_gt fun hy => ?_)
        have := (h (x - y) (by linarith)).1
        linarith
      · rintro rfl r hr; exact ⟨by linarith, le_rfl⟩
    rw [h2, measure_singleton] at this
    have h3 : Tendsto (fun y => x - y) (𝓝[<] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun y => x - y) (𝓝 x) (𝓝 (x - x)) :=
          (continuous_const.sub continuous_id).tendsto x
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simpa using hy
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (this.comp h3)
    have h5 : Tendsto (fun y => distr ν x - ν.real (Ioc (x - (x - y)) x)) (𝓝[<] x)
        (𝓝 (distr ν x - 0)) := tendsto_const_nhds.sub h4
    rw [sub_zero] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [measureReal_Ioc (by linarith [show y < x from hy])]
    simp
  rw [leftLim_eq_of_tendsto hl, rightLim_eq_of_tendsto hr]

/-- The level sets of the distribution function are null. -/
theorem measure_fibre (c : ℝ) : ν {x | distr ν x = c} = 0 := by
  by_contra h
  have hm : MeasurableSet {x | distr ν x = c} :=
    continuous_distr.measurable (measurableSet_singleton c)
  obtain ⟨K, hK, hKc, hpos⟩ := hm.exists_lt_isCompact (pos_iff_ne_zero.2 h)
  have hne : K.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hpos
  have ha := hKc.sInf_mem hne
  have hb := hKc.sSup_mem hne
  have hab : sInf K ≤ sSup K := csInf_le hKc.bddBelow hb
  have h1 : K ⊆ {sInf K} ∪ Ioc (sInf K) (sSup K) := fun x hx => by
    have h1 := csInf_le hKc.bddBelow hx
    have h2 := le_csSup hKc.bddAbove hx
    rcases h1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, h2⟩
  have h2 : ν (Ioc (sInf K) (sSup K)) = 0 := by
    have := measureReal_Ioc (ν := ν) hab
    rw [hK ha, hK hb, sub_self] at this
    exact (measureReal_eq_zero_iff).1 this
  have := (measure_mono (μ := ν) h1).trans (measure_union_le _ _)
  rw [h2, measure_singleton, add_zero] at this
  exact absurd hpos (not_lt.2 this)

/-- The distribution function sends the measure to Lebesgue measure on an interval. -/
theorem measure_distr_le (t : ℝ) :
    ν {x | distr ν x ≤ t} = ENNReal.ofReal (min t (ν.real univ)) := by
  rcases le_total (ν.real univ) t with h | h
  · rw [min_eq_right h, ofReal_measureReal]
    congr 1
    exact eq_univ_of_forall fun x => (measureReal_mono (subset_univ _)).trans h
  rw [min_eq_left h]
  by_cases hx : ∃ x, distr ν x = t
  · obtain ⟨x, rfl⟩ := hx
    apply le_antisymm
    · have : {y | distr ν y ≤ distr ν x} ⊆ Iic x ∪ {y | distr ν y = distr ν x} := fun y hy => by
        rcases le_total y x with h | h
        · exact Or.inl h
        · exact Or.inr (le_antisymm hy (distr_mono h))
      refine ((measure_mono this).trans (measure_union_le _ _)).trans ?_
      rw [measure_fibre, add_zero, distr, ofReal_measureReal]
    · rw [distr, ofReal_measureReal]
      exact measure_mono fun y hy => distr_mono hy
  · have hbot : Tendsto (distr ν) atBot (𝓝 0) := by
      have := tendsto_measure_iInter_atBot (μ := ν) (s := fun r : ℝ => Iic r)
        (fun r => measurableSet_Iic.nullMeasurableSet) (fun i j h => Iic_subset_Iic.2 h)
        ⟨0, measure_ne_top _ _⟩
      have h2 : ⋂ r : ℝ, Iic r = ∅ := by
        ext y; simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
        exact exists_lt y
      rw [h2, measure_empty] at this
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    have htop : Tendsto (distr ν) atTop (𝓝 (ν.real univ)) := by
      have := tendsto_measure_iUnion_atTop (μ := ν) (s := fun r : ℝ => Iic r)
        (fun i j h => Iic_subset_Iic.2 h)
      rw [iUnion_Iic] at this
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
    have ht0 : t ≤ 0 ∨ t = ν.real univ := by
      by_contra hc
      push Not at hc
      obtain ⟨a, ha⟩ := (hbot.eventually (gt_mem_nhds hc.1)).exists
      obtain ⟨b, hb⟩ := (htop.eventually (lt_mem_nhds (lt_of_le_of_ne h hc.2))).exists
      exact hx (mem_range_of_exists_le_of_exists_ge continuous_distr ⟨a, ha.le⟩ ⟨b, hb.le⟩)
    rcases ht0 with ht0 | rfl
    · rw [ENNReal.ofReal_of_nonpos ht0]
      convert measure_empty (μ := ν)
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_ne (ht0.trans measureReal_nonneg) fun h => hx ⟨y, h.symm⟩
    · rw [ofReal_measureReal]
      congr 1
      exact eq_univ_of_forall fun x => measureReal_mono (subset_univ _)

theorem map_distr (s : ℝ) :
    ν.map (fun x => s + distr ν x) = volume.restrict (Ioc s (s + ν.real univ)) := by
  refine Measure.ext_of_Iic _ _ fun t => ?_
  have hm : Measurable fun x => s + distr ν x := measurable_const.add continuous_distr.measurable
  rw [Measure.map_apply hm measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic, Real.volume_Ioc]
  have : (fun x => s + distr ν x) ⁻¹' Iic t = {x | distr ν x ≤ t - s} := by
    ext x; simp only [mem_preimage, mem_Iic, mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [this, measure_distr_le]
  congr 1
  rcases le_total (t - s) (ν.real univ) with h | h
  · rw [min_eq_left h, min_eq_right (by linarith)]
  · rw [min_eq_right h, min_eq_left (by linarith)]; ring

end Cdf

section Iso

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [SigmaFinite μ]

/-- An atomless infinite measure can be pushed to Lebesgue measure on the positive half-line by a
Borel function that is injective off the preimage of a countable set. -/
theorem exists_map_eq (h0 : ∀ x, μ {x} = 0) (hinf : μ univ = ∞) :
    ∃ G : X → ℝ, Measurable G ∧ μ.map G = volume.restrict (Ioi 0) ∧
      ∃ Q : Set ℝ, Q.Countable ∧ InjOn G (G ⁻¹' Q)ᶜ := by
  set idx := spanningSetsIndex μ with hidx
  have hidxm : Measurable idx := measurableSet_spanningSetsIndex μ
  set φ := embeddingReal X
  have hφ : MeasurableEmbedding φ := measurableEmbedding_embeddingReal X
  have hAm : ∀ n, MeasurableSet (idx ⁻¹' {n}) := fun n => hidxm (measurableSet_singleton n)
  have hAf : ∀ n, μ (idx ⁻¹' {n}) < ∞ := fun n => by
    rw [hidx, preimage_spanningSetsIndex_singleton]
    exact (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top μ n)
  let ν : ℕ → Measure ℝ := fun n => (μ.restrict (idx ⁻¹' {n})).map φ
  have hνf : ∀ n, IsFiniteMeasure (ν n) := fun n => by
    have : IsFiniteMeasure (μ.restrict (idx ⁻¹' {n})) := ⟨by simpa using hAf n⟩
    infer_instance
  have hν0 : ∀ n, NullSingletonClass (ν n) := fun n => ⟨fun y => by
    rw [hφ.map_apply]
    refine nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans ?_)
    rcases (φ ⁻¹' {y}).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · refine (measure_mono fun z hz => ?_).trans (h0 x).le
      exact hφ.injective ((hz : φ z = y).trans (hx : φ x = y).symm)⟩
  have hνu : ∀ n, (ν n).real univ = μ.real (idx ⁻¹' {n}) := fun n => by
    rw [Measure.real, hφ.map_apply]; simp [Measure.real]
  set s : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, μ.real (idx ⁻¹' {k}) with hs
  have hss : ∀ n, s (n + 1) = s n + (ν n).real univ := fun n => by
    rw [hνu]; exact Finset.sum_range_succ _ _
  have hs0 : s 0 = 0 := by simp [hs]
  have hsm : Monotone s := monotone_nat_of_le_succ fun n => by
    rw [hss]; exact le_add_of_nonneg_right measureReal_nonneg
  have hdisj : Pairwise (Function.onFun Disjoint fun n => idx ⁻¹' {n}) := fun i j hij => by
    refine Set.disjoint_left.2 fun x hx hx' => hij ?_
    exact (hx : idx x = i).symm.trans hx'
  have huniv : ⋃ n, idx ⁻¹' {n} = univ := by ext x; simp
  have hslim : ¬ BddAbove (range s) := by
    rintro ⟨C, hC⟩
    have h1 : ∑' n, μ (idx ⁻¹' {n}) = ∞ := by
      rw [← measure_iUnion hdisj hAm, huniv, hinf]
    have h2 : ∑' n, μ (idx ⁻¹' {n}) ≤ ENNReal.ofReal C := by
      refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
      have : ∑ k ∈ Finset.range n, μ (idx ⁻¹' {k}) = ENNReal.ofReal (s n) := by
        rw [hs, ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
        exact Finset.sum_congr rfl fun k _ => (ofReal_measureReal (hAf k).ne).symm
      rw [this]
      exact ENNReal.ofReal_le_ofReal (hC ⟨n, rfl⟩)
    rw [h1] at h2
    exact absurd h2 (by simp)
  let G : X → ℝ := fun x => s (idx x) + distr (ν (idx x)) (φ x)
  have hG : Measurable G := by
    have : Measurable fun p : ℕ × X => s p.1 + distr (ν p.1) (φ p.2) :=
      measurable_from_prod_countable_right fun n =>
        (measurable_const (a := s n)).add
          ((continuous_distr (ν := ν n)).measurable.comp hφ.measurable)
    exact this.comp (hidxm.prodMk measurable_id)
  refine ⟨G, hG, ?_, (range s) ∪ ⋃ n, range fun q : ℚ => s n + distr (ν n) q,
    (countable_range _).union (countable_iUnion fun n => countable_range _), ?_⟩
  · ext B hB
    have hpiece : ∀ n, μ (G ⁻¹' B ∩ idx ⁻¹' {n}) = volume (B ∩ Ioc (s n) (s (n + 1))) := by
      intro n
      have h1 := congrArg (fun m : Measure ℝ => m B) (map_distr (ν := ν n) (s n))
      have hm : Measurable fun x => s n + distr (ν n) x :=
        measurable_const.add continuous_distr.measurable
      rw [Measure.map_apply hm hB, hφ.map_apply, Measure.restrict_apply hB, ← hss,
        Measure.restrict_apply (hφ.measurable (hm hB))] at h1
      rw [← h1]
      congr 1
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, G]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
      · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
    rw [Measure.map_apply hG hB, Measure.restrict_apply hB]
    have h2 : Ioi (0 : ℝ) = ⋃ n, Ioc (s n) (s (n + 1)) := by
      have := iUnion_Ioc_map_succ_eq_Ioi (f := s) (fun a => hsm bot_le) hslim
      simp only [Nat.succ_eq_succ, Nat.succ_eq_add_one, Nat.bot_eq_zero, hs0] at this
      exact this.symm
    rw [h2, inter_iUnion, measure_iUnion, ← inter_univ (G ⁻¹' B), ← huniv, inter_iUnion,
      measure_iUnion]
    · exact tsum_congr hpiece
    · exact fun i j hij => (hdisj hij).mono inter_subset_right inter_subset_right
    · exact fun n => (hG hB).inter (hAm n)
    · have := hsm.pairwise_disjoint_on_Ioc_succ
      exact fun i j hij => (this hij).mono inter_subset_right inter_subset_right
    · exact fun n => hB.inter measurableSet_Ioc
  · have hrange : ∀ x, G x ∈ Icc (s (idx x)) (s (idx x + 1)) := fun x =>
      ⟨le_add_of_nonneg_right measureReal_nonneg, by
        rw [hss]; exact add_le_add le_rfl (measureReal_mono (subset_univ _))⟩
    have key : ∀ x y, G x = G y → G x ∉ range s → idx x ≤ idx y := by
      intro x y hxy hx
      by_contra h
      push Not at h
      have h1 : s (idx y + 1) ≤ s (idx x) := hsm h
      exact hx ⟨idx x, le_antisymm (hrange x).1 (by rw [hxy]; exact (hrange y).2.trans h1)⟩
    intro x hx y hy hxy
    simp only [mem_compl_iff, mem_preimage, mem_union, not_or] at hx hy
    have hidxy : idx x = idx y :=
      le_antisymm (key x y hxy hx.1) (key y x hxy.symm hy.1)
    have key2 : ∀ x y, idx x = idx y → G x = G y →
        G x ∉ ⋃ n, range (fun q : ℚ => s n + distr (ν n) q) → φ y ≤ φ x := by
      intro x y h1 h2 h3
      by_contra h
      push Not at h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      refine h3 (mem_iUnion.2 ⟨idx x, q, ?_⟩)
      have h4 : distr (ν (idx x)) (φ x) = distr (ν (idx x)) (φ y) := by
        have : s (idx x) + distr (ν (idx x)) (φ x) = s (idx y) + distr (ν (idx y)) (φ y) := h2
        rw [← h1] at this
        exact add_left_cancel this
      have h5 := distr_mono (ν := ν (idx x)) hq1.le
      have h6 := distr_mono (ν := ν (idx x)) hq2.le
      show s (idx x) + distr (ν (idx x)) q = s (idx x) + distr (ν (idx x)) (φ x)
      rw [le_antisymm (h6.trans h4.symm.le) h5]
    exact hφ.injective (le_antisymm (key2 y x hidxy.symm hxy.symm hy.2) (key2 x y hidxy hxy hx.2))

/-- A Borel set of positive Lebesgue measure contains an uncountable Borel null set. -/
theorem exists_uncountable_null {A : Set ℝ} (hA : MeasurableSet A) (h : volume A ≠ 0) :
    ∃ C ⊆ A, MeasurableSet C ∧ volume C = 0 ∧ ¬ C.Countable := by
  have hunc : ¬ Countable A := fun h' => h (Set.Countable.measure_zero (countable_coe_iff.1 h') _)
  have : StandardBorelSpace A := hA.standardBorel
  have hR : ¬ Countable ℝ := not_countable_iff.2 inferInstance
  have hRR : ¬ Countable (ℝ × ℝ) := fun h =>
    hR (Function.Injective.countable (f := fun x : ℝ => (x, (0 : ℝ))) fun a b h => by simpa using h)
  let e : ℝ × ℝ ≃ᵐ A := PolishSpace.measurableEquivOfNotCountable hRR hunc
  let f : ℝ × ℝ → ℝ := fun p => (e p : ℝ)
  have hf : MeasurableEmbedding f := (MeasurableEmbedding.subtype_coe hA).comp e.measurableEmbedding
  let B : ℝ → Set ℝ := fun t => f '' ({t} ×ˢ univ)
  have hB : ∀ t, MeasurableSet (B t) := fun t =>
    hf.measurableSet_image.2 ((measurableSet_singleton t).prod MeasurableSet.univ)
  have hd : Pairwise (Function.onFun Disjoint B) := fun s t hst => by
    refine (disjoint_image_iff hf.injective).2 (Set.disjoint_left.2 ?_)
    rintro ⟨a, b⟩ ⟨h1, -⟩ ⟨h2, -⟩
    exact hst ((h1 : a = s).symm.trans h2)
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume) hB hd
  obtain ⟨t, ht⟩ : ∃ t, ¬ 0 < volume (B t) := by
    by_contra hcon
    push Not at hcon
    exact hR (countable_univ_iff.1 (hc.mono fun t _ => hcon t))
  refine ⟨B t, ?_, hB t, by simpa using ht, fun hcount => hR ?_⟩
  · rintro _ ⟨p, -, rfl⟩; exact (e p).2
  · have := (hcount.preimage hf.injective).mono (subset_preimage_image f _)
    rw [← countable_univ_iff]
    refine (this.image Prod.snd).mono fun y _ => ?_
    exact ⟨(t, y), ⟨rfl, trivial⟩, rfl⟩

/-- **Isomorphism theorem.** An atomless infinite σ-finite measure on a standard Borel space is
isomorphic to Lebesgue measure on the positive half-line. -/
theorem exists_measurableEquiv (h0 : ∀ x, μ {x} = 0) (hinf : μ univ = ∞) :
    ∃ e : X ≃ᵐ ℝ, μ.map e = volume.restrict (Ioi 0) := by
  classical
  obtain ⟨G, hG, hmap, Q, hQ, hinj⟩ := exists_map_eq μ h0 hinf
  set P : Measure ℝ := volume.restrict (Ioi 0) with hP
  have hmapB : ∀ B, MeasurableSet B → μ (G ⁻¹' B) = P B := fun B hB => by
    rw [← hmap, Measure.map_apply hG hB]
  set X₁ := (G ⁻¹' Q)ᶜ
  have hX₁ : MeasurableSet X₁ := (hG hQ.measurableSet).compl
  have hS : MeasurableSet (G '' X₁) := hX₁.image_of_measurable_injOn hG hinj
  have hSc : P (G '' X₁)ᶜ = 0 := by
    rw [← hmapB _ hS.compl]
    refine measure_mono_null (t := G ⁻¹' Q) (fun x hx => ?_) ?_
    · by_contra h; exact hx ⟨x, h, rfl⟩
    · rw [hmapB _ hQ.measurableSet]
      exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans (hQ.measure_zero _).le)
  have hSpos : volume (G '' X₁) ≠ 0 := fun h => by
    have h1 : P univ ≤ P (G '' X₁) + P (G '' X₁)ᶜ := by
      rw [← union_compl_self (G '' X₁)]; exact measure_union_le _ _
    have h2 : P (G '' X₁) = 0 :=
      nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans h.le)
    rw [h2, hSc] at h1
    simp [hP] at h1
  obtain ⟨C, hCS, hC, hC0, hCunc⟩ := exists_uncountable_null hS hSpos
  set S := G '' X₁ \ C
  have hSm : MeasurableSet S := hS.diff hC
  set X₂ := X₁ ∩ G ⁻¹' S
  have hX₂ : MeasurableSet X₂ := hX₁.inter (hG hSm)
  have hScomp : P Sᶜ = 0 := by
    refine measure_mono_null (t := (G '' X₁)ᶜ ∪ C) (fun y hy => ?_) (measure_union_null hSc ?_)
    · by_contra h
      simp only [mem_union, not_or] at h
      exact hy ⟨not_not.1 h.1, h.2⟩
    · exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hC0.le)
  have hXcomp : μ X₂ᶜ = 0 := by
    refine measure_mono_null (t := G ⁻¹' Q ∪ G ⁻¹' Sᶜ) (fun x hx => ?_) (measure_union_null ?_ ?_)
    · by_contra h
      simp only [mem_union, not_or] at h
      exact hx ⟨h.1, not_not.1 h.2⟩
    · rw [hmapB _ hQ.measurableSet]
      exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans (hQ.measure_zero _).le)
    · rw [hmapB _ hSm.compl, hScomp]
  have : StandardBorelSpace X₂ := hX₂.standardBorel
  have : StandardBorelSpace S := hSm.standardBorel
  have : StandardBorelSpace (X₂ᶜ : Set X) := hX₂.compl.standardBorel
  have : StandardBorelSpace (Sᶜ : Set ℝ) := hSm.compl.standardBorel
  let e₁ : X₂ ≃ S := Equiv.ofBijective (fun x => ⟨G x, x.2.2⟩) ⟨fun x y h =>
    Subtype.ext (hinj x.2.1 y.2.1 (congrArg Subtype.val h)), fun ⟨y, hy⟩ => by
      obtain ⟨x, hx, rfl⟩ := hy.1
      exact ⟨⟨x, hx, hy⟩, rfl⟩⟩
  have he₁ : MeasurableEmbedding e₁ :=
    ((hG.comp measurable_subtype_coe).subtype_mk).measurableEmbedding e₁.injective
  let e₁' : X₂ ≃ᵐ S := ⟨e₁, he₁.measurable, fun t ht => by
    have := he₁.measurableSet_image.2 ht
    rwa [e₁.image_eq_preimage_symm] at this⟩
  have hu1 : ¬ Countable (X₂ᶜ : Set X) := fun h => hCunc <| by
    refine ((show (X₂ᶜ).Countable from h).image G).mono fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hCS hy
    exact ⟨x, fun h' => h'.2.2 hy, rfl⟩
  have hu2 : ¬ Countable (Sᶜ : Set ℝ) := fun h => hCunc <| by
    refine (show (Sᶜ).Countable from h).mono fun y hy => ?_
    exact fun h' => h'.2 hy
  let e₂ : (X₂ᶜ : Set X) ≃ᵐ (Sᶜ : Set ℝ) := PolishSpace.measurableEquivOfNotCountable hu1 hu2
  let e : X ≃ᵐ ℝ := (MeasurableEquiv.sumCompl hX₂).symm.trans
    ((e₁'.sumCongr e₂).trans (MeasurableEquiv.sumCompl hSm))
  have heG : ∀ x ∈ X₂, e x = G x := fun x hx => by
    have : (MeasurableEquiv.sumCompl hX₂).symm x = Sum.inl ⟨x, hx⟩ :=
      Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ X₂)) hx
    show (MeasurableEquiv.sumCompl hSm) ((e₁'.sumCongr e₂) ((MeasurableEquiv.sumCompl hX₂).symm x))
      = G x
    rw [this]; rfl
  refine ⟨e, ?_⟩
  ext B hB
  rw [e.map_apply, ← hmapB B hB]
  apply measure_congr
  have : ∀ᵐ x ∂μ, x ∈ X₂ := hXcomp
  filter_upwards [this] with x hx
  exact propext (show e x ∈ B ↔ G x ∈ B by rw [heG x hx])

end Iso

end HausdorffMeasuresPlaneLine
