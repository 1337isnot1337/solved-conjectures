import Conjectures.WiredMinimalSpanningForestEnds.Counting
import Conjectures.WiredMinimalSpanningForestEnds.Joining
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Intervals that satisfy condition (1)

Lemma 2 of the written proof. Exponential tails at `r` give an interval around `r` whose endpoints
satisfy condition (1). If the Cheeger constant is positive, then `p_c < 1` and condition (1) also
holds for some `q ∈ (p_c, 1)` and `q' = 1`.
-/

open MeasureTheory Set Filter Topology

namespace WiredMinimalSpanningForestEnds

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}

/-! ## The critical value and the Cheeger constant -/

lemma criticalValue_nonneg : 0 ≤ criticalValue G := Real.sSup_nonneg fun _ h ↦ h.1.1

lemma cheeger_nonneg : 0 ≤ cheeger G := Real.iInf_nonneg fun _ ↦ by positivity

lemma cheeger_mul_card_le (W : Finset V) :
    cheeger G * W.card ≤ (edgeBoundary G W).ncard := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp
  · rw [← le_div_iff₀ (by exact_mod_cast hW.card_pos)]
    exact ciInf_le (f := fun W : {W : Finset V // W.Nonempty} ↦
      ((edgeBoundary G W).ncard : ℝ) / (W : Finset V).card)
      ⟨0, by rintro _ ⟨W, rfl⟩; positivity⟩ ⟨W, hW⟩

/-- If it is not almost sure that `G[q]` has no infinite component, then `p_c ≤ q`. -/
lemma criticalValue_le {q : ℝ} (hq : 0 ≤ q)
    (h : ¬ ∀ᵐ U ∂law G, ∀ x, (cluster U q x).Finite) : criticalValue G ≤ q := by
  refine Real.sSup_le (fun p hp ↦ ?_) hq
  by_contra hlt
  exact h (hp.2.mono fun U hU x ↦ (hU x).subset (cluster_mono U (not_le.1 hlt).le x))

/-! ## An interval around `r` -/

/-- Change of measure from `r` to `q < r` for the size of a finite component. -/
private lemma law_card_le_of_lt [Countable V] (hd : DegreeLE G d) {q r : ℝ} (hq : 0 ≤ q)
    (hqr : q ≤ r) (hr : r < 1) (x : V) (m : ℕ) :
    law G {U | (cluster U q x).Finite ∧ (cluster U q x).ncard = m} ≤
      ENNReal.ofReal (((1 - q) / (1 - r)) ^ (d * m)) *
        law G {U | (cluster U r x).Finite ∧ (cluster U r x).ncard = m} := by
  have hr' : 0 < 1 - r := by linarith
  have h1 : 1 ≤ (1 - q) / (1 - r) := (one_le_div hr').2 (by linarith)
  rw [← tsum_law_cluster_eq hd.locallyFinite, ← tsum_law_cluster_eq hd.locallyFinite,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ⟨W, hxW, hW⟩ ↦ ?_
  refine law_le_mul_law_cluster_eq (hG := hd.locallyFinite) (p := q) (p' := q)
    ⟨hq, by linarith⟩ ⟨hq, by linarith⟩ ⟨by linarith, hr.le⟩ (by positivity) hxW
    (cluster_eq_biUnion hxW).le fun k _ ↦ ?_
  have h2 := card_inside_add_card_touching_le (hG := hd.locallyFinite) (W := W) hd
  rw [hW] at h2
  set t := (touching hd.locallyFinite W).card
  calc q ^ k * (1 - q) ^ (t - k)
      = q ^ k * (((1 - q) / (1 - r)) ^ (t - k) * (1 - r) ^ (t - k)) := by
        rw [← mul_pow, div_mul_cancel₀ _ hr'.ne']
    _ ≤ r ^ k * (((1 - q) / (1 - r)) ^ (d * m) * (1 - r) ^ (t - k)) := by
        have := pow_le_pow_right₀ h1 (by omega : t - k ≤ d * m)
        have hr0 : 0 ≤ r := hq.trans hqr
        gcongr
    _ = _ := by ring

/-- **Lemma 2, first part.** Let `lo < r < hi`, where `0 ≤ lo` and `hi ≤ 1`. If the finite
components of `G[r]` have exponential tails, then there are `q ∈ (lo, r)` and `q' ∈ (r, hi)` that
satisfy condition (1). -/
theorem exists_interval (hc : G.Connected) (hd : DegreeLE G d) {lo r hi : ℝ} (hlo : 0 ≤ lo)
    (h1 : lo < r) (h2 : r < hi) (hhi : hi ≤ 1) {c C : ℝ} (hc0 : 0 < c)
    (hB : ∀ (x : V) (n : ℕ), 1 ≤ n → law G {U | (cluster U r x).Finite ∧
      n ≤ (cluster U r x).ncard} ≤ ENNReal.ofReal (C * Real.exp (-c * n))) :
    ∃ q q', lo < q ∧ q < r ∧ r < q' ∧ q' < hi ∧ ∀ x, SumFinite G d q q' x := by
  have : Countable V := countable_of_connected hc hd.locallyFinite
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < 1 - r := by linarith
  let F : ℝ → ℝ := fun ε ↦ ((r + ε) / (r - ε)) ^ ((d : ℝ) / 2) *
    ((1 - (r - ε)) / (1 - r)) ^ d * Real.exp (-c)
  have hF : Tendsto F (𝓝[>] 0) (𝓝 (Real.exp (-c))) := by
    have : ContinuousAt F 0 := by
      refine ((ContinuousAt.rpow_const ?_ (Or.inr (by positivity))).mul ?_).mul
        continuousAt_const
      · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hr0.ne')
      · exact ContinuousAt.pow (by fun_prop) d
    have h0 : F 0 = Real.exp (-c) := by simp [F, div_self hr0.ne', div_self hr1.ne']
    rw [ContinuousAt, h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε < 1 ∧ ε < r - lo ∧ ε < hi - r ∧ 0 < ε := by
    have hc1 : Real.exp (-c) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    refine (hF.eventually_lt_const hc1).and
      (Eventually.and ?_ (Eventually.and ?_ self_mem_nhdsWithin))
    · exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
    · exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨ε, hF1, hε1, hε2, hε0⟩ := hev.exists
  refine ⟨r - ε, r + ε, by linarith, by linarith, by linarith, by linarith, fun x ↦ ?_⟩
  have hq0 : 0 < r - ε := by linarith
  have hF0 : 0 ≤ F ε := by
    have h1 : 0 ≤ 1 - (r - ε) := by linarith
    positivity
  have hsum : Summable fun m : ℕ ↦ C * F ε ^ m := (summable_geometric_of_lt_one hF0 hF1).mul_left C
  refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun m ↦ ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : {U : Labels G | (cluster U (r - ε) x).Finite ∧ (cluster U (r - ε) x).ncard = 0} = ∅ := by
      refine eq_empty_of_forall_notMem fun U ⟨hf, h0⟩ ↦ ?_
      rw [ncard_eq_zero hf] at h0
      exact h0.subset (mem_cluster_self U _ x)
    rw [this, measure_empty, mul_zero]
    exact zero_le
  have ha : 0 ≤ (1 - (r - ε)) / (1 - r) := div_nonneg (by linarith) hr1.le
  have hb : 0 ≤ (r + ε) / (r - ε) := by positivity
  calc _ ≤ ENNReal.ofReal (((r + ε) / (r - ε)) ^ ((d : ℝ) * m / 2)) *
        (ENNReal.ofReal (((1 - (r - ε)) / (1 - r)) ^ (d * m)) *
          ENNReal.ofReal (C * Real.exp (-c * m))) := by
        refine mul_le_mul_right ((law_card_le_of_lt hd hq0.le (by linarith : r - ε ≤ r)
          (by linarith) x m).trans (mul_le_mul_right ?_ _)) _
        have hsub : {U : Labels G | (cluster U r x).Finite ∧ (cluster U r x).ncard = m} ⊆
            {U | (cluster U r x).Finite ∧ m ≤ (cluster U r x).ncard} := fun U hU ↦ ⟨hU.1, hU.2.ge⟩
        exact (measure_mono hsub).trans (hB x m hm)
    _ = ENNReal.ofReal (C * F ε ^ m) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg ha _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hb _)]
        congr 1
        have e1 : ((r + ε) / (r - ε)) ^ ((d : ℝ) * m / 2) =
            (((r + ε) / (r - ε)) ^ ((d : ℝ) / 2)) ^ m := by
          rw [← Real.rpow_mul_natCast hb]
          congr 1
          ring
        have e2 : Real.exp (-c * m) = Real.exp (-c) ^ m := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rw [e1, e2, pow_mul]
        simp only [F]
        ring

/-! ## The last interval -/

/-- A component of `m` vertices has probability at most `(e d (1 - q) ^ h) ^ m`, where `h` is the
Cheeger constant. -/
private lemma law_card_le [Countable V] (hd : DegreeLE G d) (h2 : 2 ≤ d) {q : ℝ} (hq : 0 ≤ q)
    (hq1 : q < 1) (x : V) (m : ℕ) :
    law G {U | (cluster U q x).Finite ∧ (cluster U q x).ncard = m} ≤
      ENNReal.ofReal ((Real.exp 1 * d * (1 - q) ^ cheeger G) ^ m) := by
  classical
  have hq' : 0 < 1 - q := by linarith
  rw [← tsum_law_cluster_eq hd.locallyFinite, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  let F' : Finset (SetsAt x m) := {W ∈ F | (G.induce ((W : Finset V) : Set V)).Connected}
  have hzero : ∑ W ∈ F, law G {U | cluster U q x = (W : Finset V)} =
      ∑ W ∈ F', law G {U | cluster U q x = (W : Finset V)} := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun W hW hW' ↦ ?_).symm
    have : {U : Labels G | cluster U q x = (W : Finset V)} = ∅ :=
      eq_empty_of_forall_notMem fun U hU ↦
        hW' (Finset.mem_filter.2 ⟨hW, connected_induce_of_cluster_eq hU⟩)
    rw [this, measure_empty]
  have hone : ∀ W ∈ F', law G {U | cluster U q x = (W : Finset V)} ≤
      ENNReal.ofReal (((1 - q) ^ cheeger G) ^ m) := by
    rintro ⟨W, hxW, hW⟩ -
    have hsub : {U : Labels G | cluster U q x = W} ⊆
        box ∅ (touching hd.locallyFinite W \ inside hd.locallyFinite W) q q := by
      intro U hU e he
      refine ⟨fun h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ ?_⟩
      obtain ⟨O, hO, hUO⟩ := (cluster_eq_iff (hG := hd.locallyFinite) hxW).1 hU
      rw [Finset.mem_sdiff] at he
      exact (hUO e he.1).2 fun h ↦ he.2 ((mem_connecting.1 hO).1 h)
    refine (measure_mono hsub).trans ?_
    rw [law_box (Finset.empty_subset _) ⟨hq, hq1.le⟩ ⟨hq, hq1.le⟩,
      Finset.card_sdiff_of_subset inside_subset, card_touching_sub_inside, Finset.card_empty,
      pow_zero, one_mul, Nat.sub_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_mul_natCast hq'.le, ← Real.rpow_natCast, ← hW]
    exact Real.rpow_le_rpow_of_exponent_ge hq' (by linarith) (cheeger_mul_card_le W)
  have hcard : (F'.card : ℝ) ≤ (Real.exp 1 * d) ^ m := by
    rw [← Finset.card_image_of_injective F' Subtype.val_injective]
    refine card_connected_sets_le hd h2 x _ fun W hW ↦ ?_
    obtain ⟨W, hWF, rfl⟩ := Finset.mem_image.1 hW
    exact ⟨W.2.1, W.2.2, (Finset.mem_filter.1 hWF).2⟩
  rw [hzero]
  refine (Finset.sum_le_card_nsmul _ _ _ hone).trans ?_
  rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_pow (Real.exp 1 * d)]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- **Lemma 2, second part.** If the Cheeger constant is positive, then `p_c < 1` and there is a
`q ∈ (p_c, 1)` that satisfies condition (1) with `q' = 1`. -/
theorem exists_last_interval (hc : G.Connected) (hd : DegreeLE G d) (h2 : 2 ≤ d)
    (hh : 0 < cheeger G) :
    criticalValue G < 1 ∧ ∃ q, criticalValue G < q ∧ q < 1 ∧ ∀ x, SumFinite G d q 1 x := by
  have : Countable V := countable_of_connected hc hd.locallyFinite
  let F : ℝ → ℝ := fun q ↦ (1 / q) ^ ((d : ℝ) / 2) * (Real.exp 1 * d * (1 - q) ^ cheeger G)
  have hF : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have : ContinuousAt F 1 := by
      refine (ContinuousAt.rpow_const ?_ (Or.inr (by positivity))).mul
        (continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hh.le)))
      exact ContinuousAt.div (by fun_prop) (by fun_prop) one_ne_zero
    have h0 : F 1 = 0 := by simp [F, Real.zero_rpow hh.ne']
    rw [ContinuousAt, h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hnear : ∀ lo < (1 : ℝ), ∃ q, lo < q ∧ 0 < q ∧ q < 1 ∧ F q < 1 / 3 := by
    intro lo hlo
    have h1 : ∀ᶠ q in 𝓝[<] (1 : ℝ), lo < q := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlo)
    have h2 : ∀ᶠ q in 𝓝[<] (1 : ℝ), 0 < q := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)
    have h3 : ∀ᶠ q in 𝓝[<] (1 : ℝ), q < 1 := self_mem_nhdsWithin
    exact (h1.and (h2.and (h3.and (hF.eventually_lt_const (by norm_num))))).exists
  have hpc : criticalValue G < 1 := by
    obtain ⟨q, -, hq0, hq1, hFq⟩ := hnear 0 one_pos
    refine (criticalValue_le hq0.le fun hfin ↦ ?_).trans_lt hq1
    obtain ⟨x⟩ := hc.nonempty
    set ρ := Real.exp 1 * d * (1 - q) ^ cheeger G with hρ
    have hq1' : 0 < 1 - q := by linarith
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ1 : ρ < 1 / 3 := by
      refine lt_of_le_of_lt ?_ hFq
      exact le_mul_of_one_le_left hρ0
        (Real.one_le_rpow ((one_le_div hq0).2 hq1.le) (by positivity))
    have h1 : (1 : ENNReal) ≤
        ∑' m : ℕ, law G {U | (cluster U q x).Finite ∧ (cluster U q x).ncard = m + 1} := by
      rw [← measure_univ (μ := law G)]
      refine (measure_mono_ae (hfin.mono fun U hU _ ↦ ?_)).trans (measure_iUnion_le _)
      have hU : (cluster U q x).Finite := hU x
      have := (ncard_pos hU).2 ⟨x, mem_cluster_self U q x⟩
      exact mem_iUnion.2 ⟨(cluster U q x).ncard - 1, hU, by omega⟩
    have h3 : HasSum (fun m : ℕ ↦ ρ ^ (m + 1)) (ρ * (1 - ρ)⁻¹) := by
      simpa only [pow_succ'] using (hasSum_geometric_of_lt_one hρ0 (by linarith)).mul_left ρ
    have h4 : (1 : ENNReal) ≤ ENNReal.ofReal (ρ * (1 - ρ)⁻¹) := by
      rw [← h3.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h3.summable]
      exact h1.trans (ENNReal.tsum_le_tsum fun m ↦ law_card_le hd h2 hq0.le hq1 x (m + 1))
    rw [ENNReal.one_le_ofReal, ← div_eq_mul_inv, le_div_iff₀ (by linarith)] at h4
    linarith
  refine ⟨hpc, ?_⟩
  obtain ⟨q, hq, hq0, hq1, hFq⟩ := hnear _ hpc
  refine ⟨q, hq, hq1, fun x ↦ ?_⟩
  have hq1' : 0 < 1 - q := by linarith
  have hF0 : 0 ≤ F q := by positivity
  have hsum : Summable fun m : ℕ ↦ F q ^ m := summable_geometric_of_lt_one hF0 (by linarith)
  refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun m ↦ ?_)
  refine (mul_le_mul_right (law_card_le hd h2 hq0.le hq1 x m) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e1 : (1 / q) ^ ((d : ℝ) * m / 2) = ((1 / q) ^ ((d : ℝ) / 2)) ^ m := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [e1, ← mul_pow]

end WiredMinimalSpanningForestEnds
