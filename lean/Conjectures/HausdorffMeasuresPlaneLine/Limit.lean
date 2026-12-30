import Conjectures.HausdorffMeasuresPlaneLine.Core
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The limit point of the random sequence of squares

The closed squares of a random sequence are nested and have exactly one common point. We bound its
distribution.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal unitInterval

namespace HausdorffMeasuresPlaneLine

/-- A measure that is bounded by another one on small neighbourhoods of compact sets is bounded by
it. -/
theorem measure_le_of_cthickening {M : Type*} [MetricSpace M] [ProperSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {ν ρ : Measure M}
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h : ∀ K, IsCompact K → ∀ δ > 0, ν K ≤ ρ (Metric.cthickening δ K)) : ν ≤ ρ := by
  have hK : ∀ K, IsCompact K → ν K ≤ ρ K := by
    intro K hK
    have h1 : Tendsto (fun δ => ρ (Metric.cthickening δ K)) (𝓝[>] 0) (𝓝 (ρ K)) :=
      (tendsto_measure_cthickening_of_isCompact hK).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun δ hδ => h K hK δ hδ)
  refine Measure.le_iff.2 fun A hA => ?_
  rw [hA.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν A)]
  exact iSup₂_le fun K hKA => iSup_le fun hKc => (hK K hKc).trans (measure_mono hKA)

namespace Core

variable (S : Core)

/-- The limit point of the squares of the states, starting from `st` at level `i`. -/
noncomputable def run (i : ℕ) (st : St) (u : ℕ → U) : ℂ :=
  ⟨⨆ j, ((S.traj i st u j).1.1 : ℝ) / 2 ^ S.n (i + j),
    ⨆ j, ((S.traj i st u j).1.2 : ℝ) / 2 ^ S.n (i + j)⟩

theorem measurable_run (i : ℕ) : Measurable fun p : St × (ℕ → U) => S.run i p.1 p.2 := by
  have h : ∀ φ : St → ℕ, Measurable fun p : St × (ℕ → U) =>
      ⨆ j, (φ (S.traj i p.1 p.2 j) : ℝ) / 2 ^ S.n (i + j) := fun φ =>
    Measurable.iSup fun j => (((measurable_of_countable fun k : ℕ => (k : ℝ)).comp
      ((measurable_of_countable φ).comp (S.measurable_traj i j))).div_const _)
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    ((h fun s => s.1.1).prodMk (h fun s => s.1.2))

theorem measurable_run_right (i : ℕ) (st : St) : Measurable fun u => S.run i st u := by
  have h : Measurable fun u : ℕ → U => (st, u) := measurable_prodMk_left
  have h2 := (S.measurable_run i).comp h
  simp only [Function.comp_def] at h2
  exact h2

/-- A sequence of nested dyadic intervals contains the supremum of the left end points. -/
theorem iSup_mem {k N : ℕ → ℕ}
    (h : ∀ j, ∃ d r, r < 2 ^ d ∧ N (j + 1) = N j + d ∧ k (j + 1) = 2 ^ d * k j + r) (j : ℕ) :
    (k j : ℝ) ≤ 2 ^ N j * ⨆ j, (k j : ℝ) / 2 ^ N j ∧
      2 ^ N j * (⨆ j, (k j : ℝ) / 2 ^ N j) ≤ k j + 1 := by
  have h1 : Monotone fun j => (k j : ℝ) / 2 ^ N j := by
    refine monotone_nat_of_le_succ fun j => ?_
    obtain ⟨d, r, hr, hN, hk⟩ := h j
    rw [hN, hk, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ r * 2 ^ N j := by positivity
    nlinarith
  have h2 : Antitone fun j => ((k j : ℝ) + 1) / 2 ^ N j := by
    refine antitone_nat_of_succ_le fun j => ?_
    obtain ⟨d, r, hr, hN, hk⟩ := h j
    have hr' : (r : ℝ) + 1 ≤ 2 ^ d := by exact_mod_cast hr
    rw [hN, hk, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have : (0 : ℝ) < 2 ^ N j := by positivity
    nlinarith
  have h3 : ∀ i j, (k i : ℝ) / 2 ^ N i ≤ (k j + 1) / 2 ^ N j := fun i j =>
    (h1 (le_max_left i j)).trans (((div_le_div_iff_of_pos_right (by positivity)).2
      (by linarith)).trans (h2 (le_max_right i j)))
  have hp : (0 : ℝ) < 2 ^ N j := by positivity
  constructor
  · rw [← div_le_iff₀' hp]
    exact le_ciSup (f := fun j => (k j : ℝ) / 2 ^ N j) ⟨_, by rintro _ ⟨i, rfl⟩; exact h3 i j⟩ j
  · rw [← le_div_iff₀' hp]
    exact ciSup_le fun i => h3 i j

variable {S}

theorem run_mem {i : ℕ} {st : St} (h : S.V i st) (u : ℕ → U) (j : ℕ) :
    S.run i st u ∈ ccell (S.n (i + j)) (S.traj i st u j).1 := by
  have key := fun j => S.stp_child (S.traj_V h u j) (u j)
  refine ⟨iSup_mem (N := fun j => S.n (i + j)) (k := fun j => (S.traj i st u j).1.1)
    (fun j => ?_) j, iSup_mem (N := fun j => S.n (i + j)) (k := fun j => (S.traj i st u j).1.2)
    (fun j => ?_) j⟩
  · obtain ⟨l, hl, h1⟩ := key j
    exact ⟨S.d (i + j), _, Nat.mod_lt _ (Nat.two_pow_pos _), S.n_succ _, by
      simp only [traj]; rw [h1]; rfl⟩
  · obtain ⟨l, hl, h1⟩ := key j
    exact ⟨S.d (i + j), l, hl, S.n_succ _, by simp only [traj]; rw [h1]; rfl⟩

theorem traj_add (i : ℕ) (st : St) (u : ℕ → U) (j k : ℕ) :
    S.traj i st u (j + k) = S.traj (i + j) (S.traj i st u j) (fun m => u (j + m)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, traj, ih, traj, add_assoc]

theorem tendsto_diam : Tendsto (fun j => 2 * (1 / 2 : ℝ) ^ S.n j) atTop (𝓝 0) := by
  have h : Tendsto S.n atTop atTop := tendsto_atTop_mono S.le_n tendsto_id
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp h).const_mul 2

theorem run_add {i : ℕ} {st : St} (h : S.V i st) (u : ℕ → U) (j : ℕ) :
    S.run i st u = S.run (i + j) (S.traj i st u j) (fun m => u (j + m)) := by
  refine dist_le_zero.1 (ge_of_tendsto ((tendsto_diam (S := S)).comp
    (tendsto_atTop_mono (fun k => (by omega : k ≤ i + j + k)) tendsto_id))
    (Eventually.of_forall fun k => ?_))
  refine dist_le_of_mem_ccell (c := (S.traj i st u (j + k)).1) ?_ ?_
  · have := run_mem h u (j + k)
    rwa [← add_assoc] at this
  · rw [traj_add]; exact run_mem (S.traj_V h u j) _ k

variable (S)

/-- The ideal distribution of the limit point. -/
noncomputable def PsiM (i : ℕ) (st : St) : Measure ℂ :=
  ∑ c ∈ cells (S.n (i + 1)), ENNReal.ofReal
    (ar (cell (S.n (i + 1)) c ∩ S.P i st) / ar (S.P i st) / ar (cell (S.n (i + 1)) c)) •
      volume.restrict (cell (S.n (i + 1)) c)

theorem PsiM_apply (i : ℕ) (st : St) {A : Set ℂ} (hA : MeasurableSet A) :
    S.PsiM i st A = ENNReal.ofReal (S.Psi i st A) := by
  rw [PsiM, Measure.finsetSum_apply, Psi, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul, inter_comm A,
      ← ofReal_measureReal (ne_top_of_le_ne_top (volume_cell_ne_top _ _)
        (measure_mono inter_subset_left)), ← ENNReal.ofReal_mul
        (div_nonneg (div_nonneg (ar_nonneg _) (ar_nonneg _)) (ar_nonneg _))]
    congr 1
    simp only [ar]; ring
  · exact fun c _ => mul_nonneg (div_nonneg (ar_nonneg _) (ar_nonneg _))
      (div_nonneg (ar_nonneg _) (ar_nonneg _))

instance (i : ℕ) (st : St) : IsFiniteMeasure (S.PsiM i st) :=
  ⟨by rw [S.PsiM_apply i st MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

theorem sum_share (i : ℕ) (c : ℕ × ℕ) :
    ∑ p ∈ Finset.range ((S.F i).K + 1), S.share i (c, p) = 1 := by
  simp only [share, P, Fam.pc]
  rw [← Finset.sum_div, (S.valid i).sum_piece', div_self (ar_cell_pos _ _).ne']

/-- The distribution of the limit point is at most twice the ideal distribution. -/
theorem law_run_le {i : ℕ} {st : St} (h : S.V i st) {A : Set ℂ} (hA : MeasurableSet A) :
    PU {u | S.run i st u ∈ A} ≤ 2 * ENNReal.ofReal (S.Psi i st A) := by
  classical
  have hm : Measurable (S.run i st) := S.measurable_run_right i st
  have hmap : ∀ {B : Set ℂ}, MeasurableSet B → PU {u | S.run i st u ∈ B} = PU.map (S.run i st) B :=
    fun hB => (Measure.map_apply hm hB).symm
  rw [hmap hA, ← S.PsiM_apply i st hA]
  have hfin : IsFiniteMeasure ((2 : ℝ≥0∞) • S.PsiM i st) :=
    (S.PsiM i st).smul_finite (by norm_num)
  have : PU.map (S.run i st) ≤ (2 : ℝ≥0∞) • S.PsiM i st := by
    refine measure_le_of_cthickening fun K hK δ hδ => ?_
    rw [← hmap hK.measurableSet]
    obtain ⟨j, hj⟩ := ((tendsto_diam (S := S)).comp
      (tendsto_atTop_mono (fun k => (by omega : k ≤ i + k + 1)) tendsto_id)).eventually
        (gt_mem_nhds hδ) |>.exists
    simp only [Function.comp] at hj
    let J := (cells (S.n (i + j + 1))).filter fun c => (ccell (S.n (i + j + 1)) c ∩ K).Nonempty
    calc PU {u | S.run i st u ∈ K}
        ≤ PU (⋃ c ∈ J, ⋃ p ∈ Finset.range ((S.F (i + j + 1)).K + 1),
            {u | S.traj i st u (j + 1) = (c, p)}) := by
          refine measure_mono fun u hu => ?_
          have hV := S.traj_V h u (j + 1)
          refine mem_iUnion₂.2 ⟨(S.traj i st u (j + 1)).1, Finset.mem_filter.2
            ⟨hV.1, _, run_mem h u (j + 1), hu⟩, mem_iUnion₂.2
              ⟨(S.traj i st u (j + 1)).2, Finset.mem_range.2 (Nat.lt_succ_iff.2 hV.2.1), rfl⟩⟩
      _ ≤ ∑ c ∈ J, ∑ p ∈ Finset.range ((S.F (i + j + 1)).K + 1),
            PU {u | S.traj i st u (j + 1) = (c, p)} :=
          (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun c _ => measure_biUnion_finset_le _ _)
      _ ≤ ∑ c ∈ J, 2 * S.PsiM i st (cell (S.n (i + j + 1)) c) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hc' := (Finset.mem_filter.1 hc).1
          have h0 := S.Psi_nonneg i st (cell (S.n (i + j + 1)) c)
          calc _ ≤ ∑ p ∈ Finset.range ((S.F (i + j + 1)).K + 1), ENNReal.ofReal
                (2 * (S.Psi i st (cell (S.n (i + j + 1)) c) * S.share (i + j + 1) (c, p))) := by
                refine Finset.sum_le_sum fun p hp => ?_
                refine (S.traj_bounds j i st h (c, p)
                  (Finset.mem_product.2 ⟨hc', hp⟩)).2.trans (ENNReal.ofReal_le_ofReal ?_)
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg h0 (S.share_nonneg _ _))
                linarith [pow_le_one₀ (n := i) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
            _ = _ := by
                rw [← ENNReal.ofReal_sum_of_nonneg fun p _ =>
                  mul_nonneg zero_le_two (mul_nonneg h0 (S.share_nonneg _ _)), ← Finset.mul_sum,
                  ← Finset.mul_sum, S.sum_share, mul_one, S.PsiM_apply i st (measurableSet_cell _ _),
                  ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      _ = 2 * S.PsiM i st (⋃ c ∈ J, cell (S.n (i + j + 1)) c) := by
          rw [← Finset.mul_sum, measure_biUnion_finset
            (fun c _ d _ hcd => cell_disjoint hcd) fun c _ => measurableSet_cell _ _]
      _ ≤ 2 * S.PsiM i st (Metric.cthickening δ K) := by
          refine mul_le_mul_right (measure_mono (iUnion₂_subset fun c hc x hx => ?_)) _
          obtain ⟨y, hy, hyK⟩ := (Finset.mem_filter.1 hc).2
          exact Metric.mem_cthickening_of_dist_le x y δ K hyK
            ((dist_le_of_mem_ccell (cell_subset_ccell _ _ hx) hy).trans hj.le)
      _ = ((2 : ℝ≥0∞) • S.PsiM i st) (Metric.cthickening δ K) := by
          rw [Measure.smul_apply, smul_eq_mul]
  exact (Measure.le_iff.1 this A hA).trans_eq (by rw [Measure.smul_apply, smul_eq_mul])

theorem Psi_le {i : ℕ} {st : St} {A : Set ℂ} (hA : MeasurableSet A) :
    S.Psi i st A ≤ ar (unitSq ∩ A) / ar (S.P i st) := by
  rw [← sum_ar_cell hA (S.n (i + 1)), Finset.sum_div, Psi]
  refine Finset.sum_le_sum fun c _ => ?_
  have h1 : ar (cell (S.n (i + 1)) c ∩ S.P i st) / ar (cell (S.n (i + 1)) c) ≤ 1 :=
    div_le_one_of_le₀ (ar_mono inter_subset_left (volume_cell_ne_top _ _)) (ar_nonneg _)
  calc _ = ar (cell (S.n (i + 1)) c ∩ S.P i st) / ar (cell (S.n (i + 1)) c) *
        (ar (cell (S.n (i + 1)) c ∩ A) / ar (S.P i st)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (div_nonneg (ar_nonneg _) (ar_nonneg _)) h1

/-- The state at level `0`. -/
def st0 : St := ((0, 0), 0)

theorem P_st0 : S.P 0 st0 = unitSq := by
  have : (0 : ℕ) = (S.F 0).K := S.K_zero.symm
  simp only [P, Fam.pc, st0]
  rw [show (S.F 0).piece (S.n 0) (0, 0) 0 = (S.F 0).piece (S.n 0) (0, 0) (S.F 0).K by rw [← this],
    Fam.piece_rest, S.K_zero, S.n_zero]
  simp [unitSq]

theorem V_st0 : S.V 0 st0 := by
  refine ⟨by simp [st0, mem_cells], Nat.zero_le _, ?_⟩
  change 0 < ar (S.P 0 st0)
  rw [S.P_st0, ar_unitSq]; exact one_pos

theorem Psi_st0 {A : Set ℂ} (hA : MeasurableSet A) : S.Psi 0 st0 A = ar (unitSq ∩ A) := by
  rw [Psi, S.P_st0, ar_unitSq, ← sum_ar_cell hA (S.n (0 + 1))]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [inter_eq_left.2 (cell_subset_unitSq hc), div_one, mul_div_cancel₀ _ (ar_cell_pos _ _).ne']

theorem run_re (i : ℕ) (st : St) (u : ℕ → U) :
    (S.run i st u).re = ⨆ j, ((S.traj i st u j).1.1 : ℝ) / 2 ^ S.n (i + j) := rfl

attribute [irreducible] run

end Core

end HausdorffMeasuresPlaneLine
