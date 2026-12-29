import Conjectures.MauldinMatrixSubrings.FrostmanBall
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The mass distribution principle and products with a line

A set charged by a measure with mass `O(r^s)` on balls of radius `r` has dimension at least `s`.
The product of an analytic set with the line has dimension one more than the set.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric Module
open scoped ENNReal NNReal

noncomputable section

/-- **Mass distribution principle.** -/
theorem le_dimH_of_ballBound {V : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} {s : ℝ} (hs : 0 < s) (h : BallBound μ s) {F : Set V} (hF : μ F ≠ 0) :
    ENNReal.ofReal s ≤ dimH F := by
  obtain ⟨C, hC, hb⟩ := h
  have bound : ∀ S : Set V, ediam S ≤ 1 → μ S ≤ (C + 1) * ediam S ^ s := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hball : ∀ r : ℝ, 0 < r → ediam S ≤ ENNReal.ofReal r →
        μ S ≤ C * ENNReal.ofReal (r ^ s) := by
      intro r hr hrS
      refine (measure_mono fun y hy => ?_).trans (hb x r hr)
      have h1 := (edist_le_ediam_of_mem hy hx).trans hrS
      rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at h1
    rcases eq_or_ne (ediam S) 0 with h0 | h0
    · have hlim : Tendsto (fun r : ℝ => C * ENNReal.ofReal (r ^ s)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ => r ^ s) (𝓝[>] 0) (𝓝 0) := by
          have := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
          rw [Real.zero_rpow hs.ne'] at this
          exact this.mono_left nhdsWithin_le_nhds
        have h2 := ENNReal.Tendsto.const_mul (a := C) (ENNReal.tendsto_ofReal h1) (Or.inr hC)
        simpa using h2
      have : μ S ≤ 0 := ge_of_tendsto hlim (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact hball r hr (by rw [h0]; exact zero_le))
      exact this.trans zero_le
    · have hfin : ediam S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hS
      have hD0 := ENNReal.toReal_pos h0 hfin
      refine (hball _ hD0 (by rw [ENNReal.ofReal_toReal hfin])).trans ?_
      rw [← ENNReal.ofReal_rpow_of_pos hD0, ENNReal.ofReal_toReal hfin]
      gcongr; exact le_self_add
  have hC1 : C + 1 ≠ ∞ := by finiteness
  have hC0 : C + 1 ≠ 0 := by simp
  have hle : (C + 1)⁻¹ • μ.toOuterMeasure ≤ OuterMeasure.mkMetric (X := V) fun r => r ^ s := by
    refine OuterMeasure.le_mkMetric _ _ 1 one_pos fun S hS => ?_
    calc (C + 1)⁻¹ * μ S ≤ (C + 1)⁻¹ * ((C + 1) * ediam S ^ s) := by gcongr; exact bound S hS
      _ = ediam S ^ s := ENNReal.inv_mul_cancel_left hC0 hC1
  have hpos : Measure.hausdorffMeasure s F ≠ 0 := by
    have h1 := hle F
    rw [← Measure.mkMetric_toOuterMeasure] at h1
    have h2 : (C + 1)⁻¹ * μ F ≤ Measure.hausdorffMeasure s F := h1
    intro h0
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at h2
    exact h2.elim (ENNReal.inv_ne_zero.2 hC1) hF
  exact le_dimH_of_hausdorffMeasure_ne_zero (d := s.toNNReal) (s := F)
    (by rwa [Real.coe_toNNReal s hs.le])

variable {n : ℕ}

/-- The product of `X` with a line in the first coordinate. -/
def cyl (X : Set (Fin n → ℝ)) : Set (Fin (n + 1) → ℝ) := {x | Fin.tail x ∈ X}

theorem content_slab {X : Set (Fin n → ℝ)} {e : ℝ} (h : content e X = 0) (a : ℤ) :
    content (e + 1) {x : Fin (n + 1) → ℝ | Fin.tail x ∈ X ∧ ⌊x 0⌋ = a} = 0 := by
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  obtain ⟨C, hC, hW⟩ := exists_cover (h.trans_lt (ENNReal.coe_pos.2 hε))
  set f : Cube (Fin n) → ℕ → Cube (Fin (n + 1)) := fun q j =>
    (q.1, Fin.cons (a * 2 ^ q.1 + j) q.2) with hf
  set C' : Set (Cube (Fin (n + 1))) := ⋃ q ∈ C, ⋃ j ∈ Finset.range (2 ^ q.1), {f q j} with hC'
  rw [zero_add]
  refine le_trans (content_le _ (C := C') ?_) (le_trans ?_ hW.le)
  · rintro x ⟨hx, hxa⟩
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hC hx)
    have hp : (0 : ℝ) < 2 ^ q.1 := by positivity
    have h1 : a * 2 ^ q.1 ≤ ⌊x 0 * 2 ^ q.1⌋ := by
      rw [Int.le_floor]; push_cast
      have := (Int.floor_eq_iff.1 hxa).1
      gcongr
    have h2 : ⌊x 0 * 2 ^ q.1⌋ < a * 2 ^ q.1 + 2 ^ q.1 := by
      rw [Int.floor_lt]; push_cast
      have := (Int.floor_eq_iff.1 hxa).2
      nlinarith
    refine mem_iUnion₂.2 ⟨f q (⌊x 0 * 2 ^ q.1⌋ - a * 2 ^ q.1).toNat, ?_, ?_⟩
    · refine mem_iUnion₂.2 ⟨q, hq, mem_iUnion₂.2 ⟨_, ?_, rfl⟩⟩
      rw [Finset.mem_range]
      zify
      rw [Int.toNat_of_nonneg (by linarith)]; linarith
    · change idx q.1 x = Fin.cons (a * 2 ^ q.1 + ((⌊x 0 * 2 ^ q.1⌋ - a * 2 ^ q.1).toNat : ℤ)) q.2
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero, Int.toNat_of_nonneg (by linarith)]; simp [idx]
      · rw [Fin.cons_succ]; exact congrFun hxq i
  · calc W (e + 1) C' ≤ ∑' q : C, W (e + 1) (⋃ j ∈ Finset.range (2 ^ q.1.1), {f q.1 j}) :=
          measure_biUnion_le _ C.to_countable _
      _ ≤ ∑' q : C, wt e q.1.1 := by
          refine ENNReal.tsum_le_tsum fun q => (measure_biUnion_finset_le _ _).trans ?_
          simp only [W_singleton, hf]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, wt, wt,
            show ((2 ^ q.1.1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ q.1.1) by
              rw [ENNReal.ofReal_pow (by norm_num)]; simp,
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast 2 q.1.1,
            ← Real.rpow_add two_pos]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          congr 1; ring
      _ = W e C := (W_eq_tsum e C).symm

theorem dimH_cyl_le (X : Set (Fin n → ℝ)) : dimH (cyl X) ≤ dimH X + 1 := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
  have hX : dimH X ≠ ∞ := Real.dimH_ne_top X
  set e : ℝ := (dimH X).toReal + ε with he
  have hε' : (0 : ℝ) < ε := hε
  have he0 : 0 < e := by positivity
  have h1 : dimH X < ENNReal.ofReal e := by
    rw [he, ENNReal.ofReal_add ENNReal.toReal_nonneg hε'.le, ENNReal.ofReal_toReal hX,
      ENNReal.ofReal_coe_nnreal]
    exact ENNReal.lt_add_right hX (ENNReal.coe_pos.2 hε).ne'
  have h2 := content_eq_zero_of_dimH_lt he0 h1
  have h3 : content (e + 1) (cyl X) = 0 := by
    refine nonpos_iff_eq_zero.1 ?_
    calc content (e + 1) (cyl X) ≤
        content (e + 1) (⋃ a : ℤ, {x : Fin (n + 1) → ℝ | Fin.tail x ∈ X ∧ ⌊x 0⌋ = a}) :=
          content_mono _ fun x hx => mem_iUnion.2 ⟨⌊x 0⌋, hx, rfl⟩
      _ ≤ _ := content_iUnion_le' _ _
      _ = 0 := by simp [content_slab h2]
  refine (dimH_le_of_content_eq_zero (by positivity) h3).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add he0.le zero_le_one, he, ENNReal.ofReal_add ENNReal.toReal_nonneg hε'.le,
    ENNReal.ofReal_toReal hX, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one]
  ring

theorem le_dimH_cyl {X : Set (Fin n → ℝ)} {d : ℝ} (hd : 0 ≤ d) {K : Set (Fin n → ℝ)} (hKX : K ⊆ X)
    (hK : IsCompact K) {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0)
    (h : BallBound μ d) : ENNReal.ofReal (d + 1) ≤ dimH (cyl X) := by
  obtain ⟨C, hC, hb⟩ := h
  let e : ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun p => Fin.cons p.1 p.2
  have he : Continuous e := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  set ν : Measure (Fin (n + 1) → ℝ) := ((volume.restrict (Icc (0 : ℝ) 1)).prod μ).map e with hν
  have hK' : MeasurableSet (e ⁻¹' cyl K) := by
    have : e ⁻¹' cyl K = univ ×ˢ K := by ext p; simp [e, cyl]
    rw [this]; exact MeasurableSet.univ.prod hK.measurableSet
  have hcylK : MeasurableSet (cyl K) := by
    have : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) := by
      unfold Fin.tail; fun_prop
    exact this.measurable hK.measurableSet
  have hpos : ν (cyl X) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (show cyl K ⊆ cyl X from fun x hx => hKX hx)))
    rw [hν, Measure.map_apply he.measurable hcylK]
    have : e ⁻¹' cyl K = univ ×ˢ K := by ext p; simp [e, cyl]
    rw [this, Measure.prod_prod, (prob_compl_eq_zero_iff hK.measurableSet).1 hμ]
    simp
  refine le_dimH_of_ballBound (by positivity) ⟨2 * C, by finiteness, fun x r hr => ?_⟩ hpos
  rw [hν, Measure.map_apply he.measurable measurableSet_closedBall]
  have hsub : e ⁻¹' closedBall x r ⊆ closedBall (x 0) r ×ˢ closedBall (Fin.tail x) r := by
    intro p hp
    have hp' : dist (e p) x ≤ r := hp
    refine ⟨(dist_le_pi_dist (e p) x 0).trans hp', (dist_pi_le_iff hr.le).2 fun i => ?_⟩
    exact (dist_le_pi_dist (e p) x i.succ).trans hp'
  calc _ ≤ _ := measure_mono hsub
    _ = (volume.restrict (Icc (0 : ℝ) 1)) (closedBall (x 0) r) * μ (closedBall (Fin.tail x) r) :=
        Measure.prod_prod _ _
    _ ≤ ENNReal.ofReal (2 * r) * (C * ENNReal.ofReal (r ^ d)) := by
        gcongr
        · exact (Measure.restrict_apply_le _ _).trans (Real.volume_closedBall _ _).le
        · exact hb _ _ hr
    _ = 2 * C * ENNReal.ofReal (r ^ (d + 1)) := by
        rw [Real.rpow_add_one hr.ne', ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by positivity)]
        simp; ring

/-- The product of a nonempty analytic set with a line gains exactly one dimension. -/
theorem dimH_cyl {X : Set (Fin n → ℝ)} (hX : AnalyticSet X) (hne : X.Nonempty) :
    dimH (cyl X) = dimH X + 1 := by
  refine le_antisymm (dimH_cyl_le X) ?_
  rcases eq_or_ne (dimH X) 0 with h0 | h0
  · obtain ⟨x, hx⟩ := hne
    have := le_dimH_cyl (X := X) (μ := Measure.dirac x) le_rfl (singleton_subset_iff.2 hx)
      isCompact_singleton (by simp) ⟨1, by simp, fun y r _ => by
        rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]; exact prob_le_one⟩
    rw [h0]; simpa using this
  · have h1 : ∀ d : ℝ≥0, 0 < d → (d : ℝ≥0∞) < dimH X → (d : ℝ≥0∞) + 1 ≤ dimH (cyl X) := by
      intro d hd hdX
      obtain ⟨K, hKX, hK, μ, hμ, hμK, hb⟩ := exists_frostman_ball hX (d := d) (by exact_mod_cast hd)
        (by rwa [ENNReal.ofReal_coe_nnreal])
      have := le_dimH_cyl d.coe_nonneg hKX hK hμK hb
      rwa [ENNReal.ofReal_add d.coe_nonneg zero_le_one, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_one] at this
    refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
    have hXt := Real.dimH_ne_top X
    obtain ⟨d, hd1, hd2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
      (show max 0 (dimH X - ε) < dimH X by
        rw [max_eq_right zero_le]
        exact ENNReal.sub_lt_self hXt h0 (ENNReal.coe_pos.2 hε).ne')
    have hd0 : 0 < d := by exact_mod_cast (le_max_left _ _).trans_lt hd1
    calc dimH X + 1 ≤ (d + ε) + 1 := by
          gcongr
          exact tsub_le_iff_right.1 ((le_max_right _ _).trans hd1.le)
      _ = (d + 1) + ε := by ring
      _ ≤ _ := by gcongr; exact h1 d hd0 hd2

end

end MauldinMatrixSubrings
