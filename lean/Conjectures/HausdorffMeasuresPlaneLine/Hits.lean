import Conjectures.HausdorffMeasuresPlaneLine.Cover

/-!
# Branches that use blocks at infinitely many levels
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

/-- The total area of the blocks of a family. -/
noncomputable def Fam.total (F : Fam) : ℝ := ∑ p ∈ Finset.range F.K, ar (F.set p)

theorem Fam.Valid.sum_piece_block {F : Fam} {n : ℕ} {r : ℝ} (hF : F.Valid n r) :
    ∑ c ∈ cells n, ∑ p ∈ Finset.range F.K, ar (F.piece n c p) = F.total := by
  rw [Finset.sum_comm, Fam.total]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_range.1 hp
  obtain ⟨d, hd, hsub⟩ := hF.sub p hp'
  rw [Finset.sum_congr rfl fun c _ => by rw [Fam.piece_of_lt hp'], sum_ar_cell (hF.meas p hp'),
    inter_eq_right.2 (hsub.trans (cell_subset_unitSq hd))]

theorem Fam.Valid.sum_piece_rest {F : Fam} {n : ℕ} {r : ℝ} (hF : F.Valid n r) :
    ∑ c ∈ cells n, ar (F.piece n c F.K) = 1 - F.total := by
  have h1 : ∑ c ∈ cells n, ∑ p ∈ Finset.range (F.K + 1), ar (F.piece n c p) = 1 := by
    rw [Finset.sum_congr rfl fun c _ => hF.sum_piece' c]
    have := sum_ar_cell MeasurableSet.univ n
    simp only [inter_univ, ar_unitSq] at this
    exact this
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib] at h1
  rw [hF.sum_piece_block] at h1
  linarith

namespace Sys

variable {ι : Type*} {T : ι → Test} (S : Sys T)

theorem prob_sta_mem (z : ℕ → I) (i : ℕ) (Q : Set St) :
    PO {ω | S.sta ω z i ∈ Q} =
      ∑ st ∈ S.sts i, PO {ω | S.sta ω z i = st} * Q.indicator 1 st := by
  have hs : Measurable fun ω => S.sta ω z i := S.measurable_node _
  have hm : MeasurableSet {ω | S.sta ω z i ∈ Q} := hs (Set.to_countable Q).measurableSet
  rw [← S.lintegral_sta i z, ← lintegral_indicator_one hm]
  rfl

theorem le_prob_prod {A : Set ((List ℕ → U) × (ℕ → I))} (hA : MeasurableSet A) {c : ℝ≥0∞}
    (h : ∀ z, c ≤ PO {ω | (ω, z) ∈ A}) : c ≤ PP A := by
  rw [Measure.prod_apply_symm hA]
  calc c = ∫⁻ _, c ∂PZ := by simp
    _ ≤ ∫⁻ z, PO ((fun ω => (ω, z)) ⁻¹' A) ∂PZ := lintegral_mono h

theorem le_prob_blk (i : ℕ) :
    ENNReal.ofReal (1 / 2 * (S.F (i + 1)).total) ≤ PP {p | S.Blk p.1 p.2 (i + 1)} := by
  have key : ∀ z, ENNReal.ofReal (1 / 2 * (S.F (i + 1)).total) ≤
      PO {ω | S.Blk ω z (i + 1)} := by
    intro z
    have h1 := S.prob_sta_mem z (i + 1) {st | st.2 < (S.F (i + 1)).K}
    refine le_of_le_of_eq ?_ h1.symm
    rw [← (S.valid (i + 1)).sum_piece_block, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      fun c _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => ar_nonneg _),
      Core.sts, Finset.sum_product]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun p _ =>
      mul_nonneg (by norm_num) (ar_nonneg _), Finset.sum_range_succ]
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) le_self_add
    have hp' := Finset.mem_range.1 hp
    rw [indicator_of_mem (show ((c, p) : St) ∈ {st : St | st.2 < (S.F (i + 1)).K} from hp'),
      Pi.one_apply, mul_one]
    have h2 := S.le_prob_sta z i (st := (c, p)) (S.mem_sts.2 ⟨hc, hp'.le⟩)
    simp only [Core.P, Fam.pc] at h2
    exact h2
  exact le_prob_prod (S.measurableSet_blk (i + 1)) key

theorem prob_not_blk_le (i : ℕ) :
    PP {p | ¬ S.Blk p.1 p.2 i} ≤ 2 * ENNReal.ofReal (1 - (S.F i).total) := by
  refine prob_prod_le (S.measurableSet_blk i).compl fun z => ?_
  have h1 := S.prob_sta_mem z i {st | ¬ st.2 < (S.F i).K}
  refine le_of_eq_of_le h1 ?_
  rw [← (S.valid i).sum_piece_rest, ENNReal.ofReal_sum_of_nonneg fun _ _ => ar_nonneg _,
    Finset.mul_sum, Core.sts, Finset.sum_product]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · refine (mul_le_mul_right (indicator_le_self _ _ _) _).trans ?_
    rw [Pi.one_apply, mul_one]
    have h2 := S.prob_sta_le z i (st := (c, (S.F i).K)) (S.mem_sts.2 ⟨hc, le_rfl⟩)
    simp only [Core.P, Fam.pc] at h2
    exact h2
  · intro p hp
    rw [indicator_of_notMem, mul_zero]
    exact fun h => h (Finset.mem_range.1 hp)

theorem measurableSet_hit (J : Set ℕ) :
    MeasurableSet {p : (List ℕ → U) × (ℕ → I) | S.Hit J p.1 p.2} := by
  have h : {p : (List ℕ → U) × (ℕ → I) | S.Hit J p.1 p.2} =
      ⋂ k : ℕ, ⋃ i ∈ {i | k ≤ i ∧ i ∈ J}, {p | S.Blk p.1 p.2 i} := by
    ext p
    simp only [Hit, frequently_atTop, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop,
      and_assoc]
  rw [h]
  exact MeasurableSet.iInter fun k => MeasurableSet.biUnion (Set.to_countable _)
    fun i _ => S.measurableSet_blk i

/-- If the blocks of the levels in `J` do not lose area, then infinitely many are used with
positive probability. -/
theorem le_prob_hit {J : Set ℕ} {η : ℝ}
    (hJ : ∃ᶠ i in atTop, i ∈ J ∧ η ≤ (S.F i).total) :
    ENNReal.ofReal (1 / 2 * η) ≤ PP {p | S.Hit J p.1 p.2} := by
  let A : ℕ → Set ((List ℕ → U) × (ℕ → I)) := fun k => {p | ∃ i ≥ k, i ∈ J ∧ S.Blk p.1 p.2 i}
  have hAm : ∀ k, MeasurableSet (A k) := fun k => by
    have : A k = ⋃ i ∈ {i | k ≤ i ∧ i ∈ J}, {p | S.Blk p.1 p.2 i} := by
      ext p; simp only [A, mem_ofPred_eq, mem_iUnion, exists_prop, and_assoc, ge_iff_le]
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun i _ => S.measurableSet_blk i
  have hAi : ⋂ k, A k = {p | S.Hit J p.1 p.2} := by
    ext p
    simp only [mem_iInter, A, mem_ofPred_eq, Hit, frequently_atTop]
  have hlim : Tendsto (fun k => PP (A k)) atTop (𝓝 (PP {p | S.Hit J p.1 p.2})) := by
    rw [← hAi]
    exact tendsto_measure_iInter_atTop (fun k => (hAm k).nullMeasurableSet)
      (fun a b hab p ⟨i, hi, h⟩ => ⟨i, le_trans hab hi, h⟩) ⟨0, measure_ne_top _ _⟩
  refine ge_of_tendsto' hlim fun k => ?_
  obtain ⟨i, hi, hiJ, hiη⟩ := frequently_atTop.1 hJ (k + 1)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  refine le_trans (ENNReal.ofReal_le_ofReal (by linarith)) ((S.le_prob_blk j).trans
    (measure_mono fun p hp => ⟨j + 1, by omega, hiJ, hp⟩))

/-- If the blocks of the levels in `J` fill almost everything, then almost surely infinitely many
are used. -/
theorem ae_hit {J : Set ℕ} (hJ : ∃ᶠ i in atTop, i ∈ J)
    (h : ∀ i ∈ J, 1 ≤ (S.F i).total + 2 * (1 / 2) ^ i) : ∀ᵐ p ∂PP, S.Hit J p.1 p.2 := by
  have h1 : ∀ i, PP {p | i ∈ J ∧ ¬ S.Blk p.1 p.2 i} ≤ 4 * ENNReal.ofReal ((1 / 2) ^ i) := by
    intro i
    by_cases hi : i ∈ J
    · simp only [hi, true_and]
      refine (S.prob_not_blk_le i).trans ?_
      calc _ ≤ 2 * ENNReal.ofReal (2 * (1 / 2) ^ i) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith [h i hi])) _
        _ = _ := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc]; norm_num
    · simp [hi]
  filter_upwards [ae_eventually_of_le 4 (by norm_num) h1] with p hp
  refine (hJ.and_eventually hp).mono fun i hi => ⟨hi.1, ?_⟩
  by_contra hc
  exact hi.2 ⟨hi.1, hc⟩

end Sys

end HausdorffMeasuresPlaneLine
