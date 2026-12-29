import Conjectures.NormalityBeyondPisot.BranchCount

/-!
# Many cuts cannot persist

The logarithm of the number of branches has a strongly negative conditional drift when it is large
and the conditional law is not concentrated. Since its increments telescope, the number of branches
in the natural interval at time `k` is tight along the time averages.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

lemma sum_range_shift_sub (g : ℕ → ℝ) (L N : ℕ) :
    ∑ k ∈ Finset.range N, (g (k + 1 + L) - g (k + 1))
      = ∑ j ∈ Finset.range L, (g (N + 1 + j) - g (1 + j)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Finset.sum_range_succ' (fun j => g (N + 1 + j)) L
    rw [Finset.sum_range_succ] at h
    have h2 : ∑ j ∈ Finset.range L, g (N + 1 + 1 + j) = ∑ j ∈ Finset.range L, g (N + 1 + (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by congr 1; ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h2]
    simp only [add_zero] at h
    linarith

namespace Sampling

variable {Ω : Type*} {𝓕₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : Kernel ℝ Ω} {a b : ℝ}
  {f : ℝ → ℝ} {α β : ℝ} {x c h : Ω → ℝ} {lam : ℕ → Ω → Law}

open Classical in
/-- The number of left end points in the interval described by the past and by `z`. -/
noncomputable def near (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ) (W : Finset ℝ) (k m r : ℕ) (ω : Ω)
    (z : ℝ) : ℝ :=
  ∑ w ∈ W, if w ∈ labels a b f c h x k m ω ∧
    trunc a m (coord c h x ω) + (a⁻¹) ^ m * z ≤ cut a b f c h x k m w ω ∧
      cut a b f c h x k m w ω ≤ trunc a m (coord c h x ω) + (a⁻¹) ^ m * (z + (a⁻¹) ^ r)
    then (1 : ℝ) else 0

/-- The upper bound for the increment of the logarithm. -/
noncomputable def drift (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ) (W : Finset ℝ) (R : ℝ) (k m r : ℕ)
    (ω : Ω) (z : ℝ) : ℝ :=
  Real.exp (R - 1) * (2 / (labels a b f c h x k m ω).ncard * (1 + near a b f c h x W k m r ω z)) - R

variable (H : Sampling 𝓕₀ P κ a b f α β x c h lam)
include H

lemma measurable_drift (W : Finset ℝ) (R : ℝ) (k m r : ℕ) :
    Measurable fun q : Past (past 𝓕₀ a (coord c h x) m) × ℝ => drift a b f c h x W R k m r q.1 q.2 := by
  classical
  have h1 : Measurable fun q : Past (past 𝓕₀ a (coord c h x) m) × ℝ =>
      ((labels a b f c h x k m q.1).ncard : ℝ) :=
    Measurable.comp (g := fun ω : Past (past 𝓕₀ a (coord c h x) m) =>
      ((labels a b f c h x k m ω).ncard : ℝ)) (H.measurable_ncard k m) measurable_fst
  have h2 : Measurable fun q : Past (past 𝓕₀ a (coord c h x) m) × ℝ => trunc a m (coord c h x q.1) :=
    Measurable.comp (g := fun ω : Past (past 𝓕₀ a (coord c h x) m) => trunc a m (coord c h x ω))
      (measurable_comp_digs m (val a)) measurable_fst
  have h3 : ∀ w, Measurable fun q : Past (past 𝓕₀ a (coord c h x) m) × ℝ => cut a b f c h x k m w q.1 :=
    fun w => Measurable.comp (g := fun ω : Past (past 𝓕₀ a (coord c h x) m) => cut a b f c h x k m w ω)
      (H.measurable_cut k m w) measurable_fst
  have h4 : ∀ w, MeasurableSet {q : Past (past 𝓕₀ a (coord c h x) m) × ℝ |
      w ∈ labels a b f c h x k m q.1} := fun w =>
    measurable_fst (show MeasurableSet {ω : Past (past 𝓕₀ a (coord c h x) m) |
      w ∈ labels a b f c h x k m ω} from H.measurableSet_mem_labels k m w)
  have h5 : Measurable fun q : Past (past 𝓕₀ a (coord c h x) m) × ℝ => near a b f c h x W k m r q.1 q.2 := by
    refine Finset.measurable_sum _ fun w _ => Measurable.ite ?_ measurable_const measurable_const
    exact (h4 w).inter ((measurableSet_le (h2.add (measurable_snd.const_mul _)) (h3 w)).inter
      (measurableSet_le (h3 w) (h2.add ((measurable_snd.add_const _).const_mul _))))
  exact (((h1.const_div 2).mul (h5.const_add 1)).const_mul _).sub_const R

lemma near_mem {k : ℕ} {W : Finset ℝ} (hW : ∀ m ω, labels a b f c h x k m ω ⊆ W) (m r : ℕ) (ω : Ω)
    (z : ℝ) : 0 ≤ near a b f c h x W k m r ω z ∧
      near a b f c h x W k m r ω z ≤ (labels a b f c h x k m ω).ncard := by
  classical
  refine ⟨Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num, ?_⟩
  rw [H.ncard_eq_sum hW]
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 h1.1).elim
  · exact zero_le_one
  · exact le_rfl

lemma abs_drift_le {k : ℕ} {W : Finset ℝ} (hW : ∀ m ω, labels a b f c h x k m ω ⊆ W) {R : ℝ}
    (hR : 0 ≤ R) (m r : ℕ) (ω : Ω) (z : ℝ) :
    |drift a b f c h x W R k m r ω z| ≤ Real.exp (R - 1) * 4 + R := by
  have h1 := H.near_mem hW m r ω z
  have h2 : (1 : ℝ) ≤ (labels a b f c h x k m ω).ncard := by exact_mod_cast H.one_le_ncard k m ω
  have h3 : 2 / ((labels a b f c h x k m ω).ncard : ℝ) * (1 + near a b f c h x W k m r ω z) ≤ 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith [h1.2]
  have h4 : 0 ≤ 2 / ((labels a b f c h x k m ω).ncard : ℝ) * (1 + near a b f c h x W k m r ω z) :=
    mul_nonneg (by positivity) (by linarith [h1.1])
  have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (R - 1)).le
  have h6 := mul_nonneg (Real.exp_pos (R - 1)).le h4
  rw [drift, abs_le]
  constructor <;> linarith

/-- The increment of the logarithm of the number of branches. -/
lemma log_incr_le {k L q : ℕ} {W : Finset ℝ} (hW : ∀ m ω, labels a b f c h x k m ω ⊆ W) (R : ℝ) (ω : Ω)
    (hs : (labels a b f c h x (k + L) (depth a b q (k + L)) ω).ncard
      ≤ (labels a b f c h x k (depth a b q (k + L)) ω).ncard * 2) :
    Real.log (labels a b f c h x (k + L) (depth a b q (k + L)) ω).ncard
        - Real.log (labels a b f c h x k (depth a b q k) ω).ncard
      ≤ min (Real.log 2) (drift a b f c h x W R k (depth a b q k)
          (depth a b q (k + L) - depth a b q k) ω
          (trunc a (depth a b q (k + L) - depth a b q k)
            ((greedy a)^[depth a b q k] (coord c h x ω)))) := by
  classical
  have ha := H.one_lt_a
  have ha0 : 0 < a := by linarith
  have hle := depth_mono ha H.one_lt_b q (Nat.le_add_right k L)
  set m := depth a b q k with hm
  set m' := depth a b q (k + L) with hm'
  set r := m' - m with hr
  have hmr : m + r = m' := Nat.add_sub_cancel' hle
  have h1 : (1 : ℝ) ≤ (labels a b f c h x k m ω).ncard := by exact_mod_cast H.one_le_ncard k m ω
  have h2 : (1 : ℝ) ≤ (labels a b f c h x (k + L) m' ω).ncard := by
    exact_mod_cast H.one_le_ncard (k + L) m' ω
  have h3 : ((labels a b f c h x (k + L) m' ω).ncard : ℝ) ≤ (labels a b f c h x k m' ω).ncard * 2 := by
    exact_mod_cast hs
  have h4 : ((labels a b f c h x k m' ω).ncard : ℝ) ≤ (labels a b f c h x k m ω).ncard := by
    exact_mod_cast Set.ncard_le_ncard (labels_anti k hle ω) (H.labels_finite k m ω)
  have h5 := H.ncard_retained_le hW hle ω
  have hy := H.mem_y ω
  have e1 := trunc_add ha m r ⟨hy.1, hy.2.le⟩
  have e2 : (a⁻¹) ^ m' = (a⁻¹) ^ m * (a⁻¹) ^ r := by rw [← pow_add, hmr]
  rw [hmr] at e1
  rw [← Real.log_div (by linarith) (by linarith)]
  refine le_min (Real.log_le_log (by positivity) ?_) ?_
  · rw [div_le_iff₀ (by linarith)]; linarith
  · set z := trunc a r ((greedy a)^[m] (coord c h x ω))
    have h6 : ((labels a b f c h x k m' ω).ncard : ℝ) ≤ 1 + near a b f c h x W k m r ω z := by
      refine h5.trans_eq ?_
      rw [near, e1, e2]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun w _ => if_congr ?_ rfl rfl)
      rw [mul_add, ← add_assoc]
    set t := ((labels a b f c h x (k + L) m' ω).ncard : ℝ) / (labels a b f c h x k m ω).ncard with ht
    have ht0 : 0 < t := by positivity
    have h7 : t ≤ 2 / (labels a b f c h x k m ω).ncard * (1 + near a b f c h x W k m r ω z) := by
      rw [ht, div_mul_eq_mul_div]
      gcongr; linarith
    have h8 := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (R - 1)) ht0)
    rw [Real.log_mul (Real.exp_pos _).ne' ht0.ne', Real.log_exp] at h8
    have h9 := mul_le_mul_of_nonneg_left h7 (Real.exp_pos (R - 1)).le
    rw [drift]; linarith

/-- **The conditional drift.** -/
lemma mean_drift_le {k : ℕ} {W : Finset ℝ} (hW : ∀ m ω, labels a b f c h x k m ω ⊆ W) (R : ℝ)
    {m r : ℕ} {ρ : ℝ} (hρ : (a⁻¹) ^ r ≤ ρ) (ω : Ω) (Λ : Law) :
    ∫ v, drift a b f c h x W R k m r ω (trunc a r v) ∂(ofLaw Λ)
      ≤ Real.exp (R - 1) * (2 / (labels a b f c h x k m ω).ncard + 2 * (conc ρ Λ).toReal) - R := by
  classical
  have ha := H.one_lt_a
  have ha0 : 0 < a := by linarith
  set K : ℝ := ((labels a b f c h x k m ω).ncard : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast H.one_le_ncard k m ω
  set p := (conc ρ Λ).toReal with hp
  set T := trunc a m (coord c h x ω) with hT
  have hpt : conc ρ Λ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (conc_le_one _ _)
  have ham : (a⁻¹) ^ m * a ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha0.ne', one_pow]
  have hset : ∀ w, MeasurableSet {v : ℝ | w ∈ labels a b f c h x k m ω ∧
      T + (a⁻¹) ^ m * trunc a r v ≤ cut a b f c h x k m w ω ∧
      cut a b f c h x k m w ω ≤ T + (a⁻¹) ^ m * (trunc a r v + (a⁻¹) ^ r)} := fun w =>
    (MeasurableSet.const _).inter ((measurableSet_le (((measurable_trunc r).const_mul _).const_add _)
      measurable_const).inter (measurableSet_le measurable_const
        ((((measurable_trunc r).add_const _).const_mul _).const_add _)))
  have hi : ∀ w, Integrable (fun v : ℝ => if w ∈ labels a b f c h x k m ω ∧
      T + (a⁻¹) ^ m * trunc a r v ≤ cut a b f c h x k m w ω ∧
      cut a b f c h x k m w ω ≤ T + (a⁻¹) ^ m * (trunc a r v + (a⁻¹) ^ r) then (1 : ℝ) else 0)
      (ofLaw Λ) := fun w =>
    Integrable.of_bound (Measurable.ite (hset w) measurable_const measurable_const).aestronglyMeasurable
      1 (Eventually.of_forall fun v => by split_ifs <;> simp)
  have h1 : ∀ w ∈ W, ∫ v, (if w ∈ labels a b f c h x k m ω ∧
      T + (a⁻¹) ^ m * trunc a r v ≤ cut a b f c h x k m w ω ∧
      cut a b f c h x k m w ω ≤ T + (a⁻¹) ^ m * (trunc a r v + (a⁻¹) ^ r) then (1 : ℝ) else 0) ∂(ofLaw Λ)
      ≤ (if w ∈ labels a b f c h x k m ω then 1 else 0) * p := by
    intro w _
    by_cases hw : w ∈ labels a b f c h x k m ω
    · have h2 := H.cut_mem hw
      set ζ := a ^ m * (cut a b f c h x k m w ω - T) with hζ
      have e : cut a b f c h x k m w ω = T + (a⁻¹) ^ m * ζ := by
        rw [hζ]; linear_combination (-(cut a b f c h x k m w ω - T)) * ham
      have hpos : 0 < (a⁻¹) ^ m := by positivity
      rw [e] at h2
      have hζ0 : 0 ≤ ζ := by
        by_contra hneg; nlinarith [h2.1, not_le.1 hneg]
      have hζ1 : ζ ≤ 1 := by
        by_contra hneg; nlinarith [h2.2, not_le.1 hneg]
      have h3 : ∫ v, (if w ∈ labels a b f c h x k m ω ∧
          T + (a⁻¹) ^ m * trunc a r v ≤ cut a b f c h x k m w ω ∧
          cut a b f c h x k m w ω ≤ T + (a⁻¹) ^ m * (trunc a r v + (a⁻¹) ^ r) then (1 : ℝ) else 0) ∂(ofLaw Λ)
          ≤ ∫ v, (Icc (ζ - ρ) (ζ + ρ)).indicator (fun _ => (1 : ℝ)) v ∂(ofLaw Λ) := by
        refine integral_mono_ae (hi w) ((integrable_const _).indicator measurableSet_Icc) ?_
        filter_upwards [ofLaw_ae Λ] with v hv
        split_ifs with h4
        · obtain ⟨-, h5, h6⟩ := h4
          rw [e] at h5 h6
          have h7 := trunc_mem ha r hv
          have h8 : trunc a r v ≤ ζ := le_of_mul_le_mul_left (by linarith) hpos
          have h9 : ζ ≤ trunc a r v + (a⁻¹) ^ r := le_of_mul_le_mul_left (by linarith) hpos
          rw [indicator_of_mem]
          constructor <;> linarith [h7.1, h7.2]
        · exact indicator_nonneg (fun _ _ => zero_le_one) _
      rw [ite_eq_left hw, one_mul]
      refine h3.trans ?_
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_mono hpt (ofLaw_le_conc Λ ⟨hζ0, hζ1⟩)
    · simp [hw]
  have h2 : ∫ v, near a b f c h x W k m r ω (trunc a r v) ∂(ofLaw Λ) ≤ K * p := by
    simp only [near]
    rw [integral_finsetSum _ fun w _ => hi w, hK, H.ncard_eq_sum hW, Finset.sum_mul]
    exact Finset.sum_le_sum h1
  have hni : Integrable (fun v => near a b f c h x W k m r ω (trunc a r v)) (ofLaw Λ) :=
    integrable_finsetSum _ fun w _ => hi w
  simp only [drift]
  have hni2 : Integrable (fun v => 1 + near a b f c h x W k m r ω (trunc a r v)) (ofLaw Λ) :=
    (integrable_const 1).add hni
  rw [integral_sub ((hni2.const_mul _).const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_add (integrable_const _) hni]
  simp only [integral_const, probReal_univ, one_smul]
  have h3 : 2 / K * (1 + ∫ v, near a b f c h x W k m r ω (trunc a r v) ∂(ofLaw Λ)) ≤ 2 / K + 2 * p := by
    have : 2 / K * (1 + K * p) = 2 / K + 2 * p := by field_simp
    rw [← this]; gcongr
  have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (R - 1)).le
  linarith

lemma isMarkov [IsProbabilityMeasure P] [IsMarkovKernel κ] : κ ∘ₘ (P.map x) = P := by
  have h1 : ((P.map x) ⊗ₘ κ).snd = P := by
    rw [H.disint, Measure.snd_map_prodMk₀ H.measurable_x.aemeasurable]
    · exact Measure.map_id
    · exact measurable_id.aemeasurable
  exact (Measure.snd_compProd _ _).symm.trans h1

omit H in
/-- The event that there are many branches and the conditional drift is strongly negative. -/
def good (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ) (Λ : Ω → Law) (W : Finset ℝ) (R : ℝ) (k m r : ℕ) :
    Set Ω :=
  {ω | 16 * Real.exp R ≤ ((labels a b f c h x k m ω).ncard : ℝ) ∧
    ∫ v, drift a b f c h x W R k m r ω (trunc a r v) ∂(ofLaw (Λ ω)) ≤ 1 - R}

omit H in
/-- The drift on the good event. -/
noncomputable def gdrift (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ) (Λ : Ω → Law) (W : Finset ℝ) (R : ℝ)
    (k m r : ℕ) (ω : Ω) (z : ℝ) : ℝ :=
  (good a b f c h x Λ W R k m r).indicator (fun ω => drift a b f c h x W R k m r ω z) ω

lemma measurableSet_good (W : Finset ℝ) (R : ℝ) (k m r : ℕ) :
    MeasurableSet[past 𝓕₀ a (coord c h x) m] (good a b f c h x (lam m) W R k m r) := by
  have h1 : Measurable[past 𝓕₀ a (coord c h x) m] fun ω =>
      ∫ v, drift a b f c h x W R k m r ω (trunc a r v) ∂(ofLaw (lam m ω)) :=
    measurable_mean (Φ := fun ω v => drift a b f c h x W R k m r ω (trunc a r v)) (H.law m).measurable
      ((H.measurable_drift W R k m r).comp
        (measurable_fst.prodMk ((measurable_trunc r).comp measurable_snd)))
  exact MeasurableSet.inter (measurableSet_le measurable_const (H.measurable_ncard k m))
    (measurableSet_le h1 measurable_const)

lemma measurable_gdrift (W : Finset ℝ) (R : ℝ) (k m r : ℕ) :
    Measurable fun q : Past (past 𝓕₀ a (coord c h x) m) × ℝ =>
      gdrift a b f c h x (lam m) W R k m r q.1 q.2 := by
  have h1 : MeasurableSet {ω : Past (past 𝓕₀ a (coord c h x) m) |
      ω ∈ good a b f c h x (lam m) W R k m r} := H.measurableSet_good W R k m r
  have h2 : MeasurableSet {q : Past (past 𝓕₀ a (coord c h x) m) × ℝ |
      q.1 ∈ good a b f c h x (lam m) W R k m r} := measurable_fst h1
  exact (H.measurable_drift W R k m r).indicator h2

lemma abs_gdrift_le {k : ℕ} {W : Finset ℝ} (hW : ∀ m ω, labels a b f c h x k m ω ⊆ W) {R : ℝ}
    (hR : 0 ≤ R) (m r : ℕ) (Λ : Ω → Law) (ω : Ω) (z : ℝ) :
    |gdrift a b f c h x Λ W R k m r ω z| ≤ Real.exp (R - 1) * 4 + R := by
  rw [gdrift]
  by_cases hω : ω ∈ good a b f c h x Λ W R k m r
  · rw [indicator_of_mem hω]; exact H.abs_drift_le hW hR m r ω z
  · rw [indicator_of_notMem hω, abs_zero]; positivity

omit H in
lemma abs_dev_le {y : Ω → ℝ} {m r : ℕ} {Φ : Ω → ℝ → ℝ} {C : ℝ} (hC : ∀ ω v, |Φ ω v| ≤ C) (ω : Ω) :
    |dev a y lam m r Φ ω| ≤ 2 * C := by
  refine (abs_sub _ _).trans ?_
  have h1 := hC ω (trunc a r ((greedy a)^[m] (y ω)))
  have h2 := abs_mean_le (L := lam m ω) fun v => hC ω (trunc a r v)
  linarith

/-- The increment of the logarithm in terms of the deviation. -/
lemma log_incr_le_dev {k L q : ℕ} {W : Finset ℝ} (hW : ∀ m ω, labels a b f c h x k m ω ⊆ W) (R : ℝ)
    (ω : Ω) (hs : (labels a b f c h x (k + L) (depth a b q (k + L)) ω).ncard
      ≤ (labels a b f c h x k (depth a b q (k + L)) ω).ncard * 2) :
    Real.log (labels a b f c h x (k + L) (depth a b q (k + L)) ω).ncard
        - Real.log (labels a b f c h x k (depth a b q k) ω).ncard
      ≤ dev a (coord c h x) lam (depth a b q k) (depth a b q (k + L) - depth a b q k)
          (gdrift a b f c h x (lam (depth a b q k)) W R k (depth a b q k)
            (depth a b q (k + L) - depth a b q k)) ω
        + (1 - R) * (good a b f c h x (lam (depth a b q k)) W R k (depth a b q k)
            (depth a b q (k + L) - depth a b q k)).indicator (fun _ => (1 : ℝ)) ω + Real.log 2 := by
  have h2 := H.log_incr_le hW R ω hs
  have hlog := Real.log_pos one_lt_two
  by_cases hω : ω ∈ good a b f c h x (lam (depth a b q k)) W R k (depth a b q k)
            (depth a b q (k + L) - depth a b q k)
  · have h3 := h2.trans (min_le_right _ _)
    have h4 := hω.2
    simp only [dev, gdrift, indicator_of_mem hω, mul_one]
    linarith
  · have h3 := h2.trans (min_le_left _ _)
    simp only [dev, gdrift, indicator_of_notMem hω, mul_zero, integral_zero, sub_zero, zero_add,
      add_zero]
    exact h3

/-- Many branches force the good event or concentration. -/
lemma many_subset {k L q : ℕ} {W : Finset ℝ} (hW : ∀ m ω, labels a b f c h x k m ω ⊆ W) (R : ℝ) :
    {ω | 16 * Real.exp R ≤ ((labels a b f c h x k (depth a b q k) ω).ncard : ℝ)}
      ⊆ good a b f c h x (lam (depth a b q k)) W R k (depth a b q k)
            (depth a b q (k + L) - depth a b q k)
        ∪ {ω | ENNReal.ofReal (Real.exp (-R) / 16)
            ≤ conc (a * (b⁻¹) ^ L) (lam (depth a b q k) ω)} := by
  intro ω hω
  have hη0 : 0 < Real.exp (-R) / 16 := by positivity
  by_cases hc : ENNReal.ofReal (Real.exp (-R) / 16) ≤ conc (a * (b⁻¹) ^ L) (lam (depth a b q k) ω)
  · exact Or.inr hc
  · refine Or.inl ⟨hω, ?_⟩
    have h2 := H.mean_drift_le hW R (m := depth a b q k) (depth_gain H.one_lt_a H.one_lt_b q k L) ω
      (lam (depth a b q k) ω)
    refine h2.trans ?_
    have h3 : (conc (a * (b⁻¹) ^ L) (lam (depth a b q k) ω)).toReal ≤ Real.exp (-R) / 16 :=
      ENNReal.toReal_le_of_le_ofReal hη0.le (not_le.1 hc).le
    have hω' : 16 * Real.exp R ≤ ((labels a b f c h x k (depth a b q k) ω).ncard : ℝ) := hω
    have h4 : 2 / ((labels a b f c h x k (depth a b q k) ω).ncard : ℝ) ≤ 2 * (Real.exp (-R) / 16) := by
      have e : 2 * (Real.exp (-R) / 16) = 2 / (16 * Real.exp R) := by rw [Real.exp_neg]; field_simp
      rw [e]; gcongr
    have h5 : Real.exp (R - 1) * (4 * (Real.exp (-R) / 16)) ≤ 1 := by
      have : Real.exp (R - 1) * Real.exp (-R) = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
      have h6 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      linarith
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 (mul_le_mul_of_nonneg_left h3 zero_le_two))
      (Real.exp_pos (R - 1)).le
    linarith

/-- The tightness of the number of branches on the depths `m_q(k)`, for some `q`. -/
lemma tight_depth [IsProbabilityMeasure P] [IsMarkovKernel κ] : ∀ᵐ u ∂(P.map x), ∀ ε : ℝ, 0 < ε →
    ∃ q : ℕ, ∃ A : ℝ, ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      (κ u).real {ω | A ≤ (labels a b f c h x (k + 1) (depth a b q (k + 1)) ω).ncard} ≤ ε := by
  have ha := H.one_lt_a
  have hb := H.one_lt_b
  choose W hW using H.exists_labels_subset
  choose q₀ hq₀ using H.exists_split
  -- the good events and the deviations
  set G : ℕ → ℕ → ℕ → Set Ω := fun R L k => good a b f c h x (lam (depth a b (q₀ L) k)) (W k) R k
    (depth a b (q₀ L) k) (depth a b (q₀ L) (k + L) - depth a b (q₀ L) k) with hG
  set D : ℕ → ℕ → ℕ → Ω → ℝ := fun R L k => dev a (coord c h x) lam (depth a b (q₀ L) k)
    (depth a b (q₀ L) (k + L) - depth a b (q₀ L) k) (gdrift a b f c h x (lam (depth a b (q₀ L) k)) (W k)
      R k (depth a b (q₀ L) k) (depth a b (q₀ L) (k + L) - depth a b (q₀ L) k)) with hD
  have hGm' : ∀ R L k, MeasurableSet (G R L k) := fun R L k =>
    past_le H.le H.measurable_y _ _ (H.measurableSet_good (W k) R k _ _)
  have hdev : ∀ᵐ u ∂(P.map x), ∀ R L : ℕ, Tendsto (fun N => avg κ N u (D R L)) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro R
    rw [ae_all_iff]; intro L
    refine ae_tendsto_avg_dev (s := L) (C := Real.exp (R - 1) * 4 + R) H.le H.measurable_y H.law
      H.isMarkov (fun k l hkl => ?_) (fun k => H.measurable_gdrift (W k) R k _ _)
      (fun k ω v => H.abs_gdrift_le (hW k) (Nat.cast_nonneg R) _ _ _ ω v)
    rw [Nat.add_sub_cancel' (depth_mono ha hb _ (Nat.le_add_right k L))]
    exact depth_mono ha hb _ hkl
  have hdevm : ∀ R L k, Measurable (D R L k) := fun R L k =>
    (measurable_dev H.law _ _ (H.measurable_gdrift (W k) R k _ _)).mono
      (past_le H.le H.measurable_y _) le_rfl
  have hdevb : ∀ R L k ω, |D R L k ω| ≤ 2 * (Real.exp (R - 1) * 4 + R) := fun R L k ω =>
    abs_dev_le (fun ω v => H.abs_gdrift_le (hW k) (Nat.cast_nonneg R) _ _ _ ω v) ω
  filter_upwards [hdev, H.diffuse] with u hdev hdiff ε hε
  -- choose the truncation level and the time step
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 2 ≤ R ∧ 4 * (Real.log 2 + 1) / ε < (R : ℝ) - 1 := by
    obtain ⟨R, hR⟩ := exists_nat_gt (4 * (Real.log 2 + 1) / ε + 2)
    have h0 : 0 < 4 * (Real.log 2 + 1) / ε := by have := Real.log_pos one_lt_two; positivity
    refine ⟨R, by have : (2 : ℝ) < R := by linarith
                  exact_mod_cast this.le, by linarith⟩
  obtain ⟨hR2, hRε⟩ := hR
  set η : ℝ := Real.exp (-R) / 16 with hη
  have hη0 : 0 < η := by positivity
  have h1 := (hdiff η hη0).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 4)))
  obtain ⟨L, hL⟩ := h1.exists
  set q := q₀ L with hq
  have hLq : limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range N, κ u {ω | ENNReal.ofReal η ≤
      conc (a * (b⁻¹) ^ L) (lam (depth a b q (k + 1)) ω)}) atTop < ENNReal.ofReal (ε / 4) :=
    (le_iSup (fun q : ℕ => limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range N,
      κ u {ω | ENNReal.ofReal η ≤ conc (a * (b⁻¹) ^ L) (lam (depth a b q (k + 1)) ω)}) atTop) q).trans_lt hL
  have hev := eventually_lt_of_limsup_lt hLq
  refine ⟨q, 16 * Real.exp R, ?_⟩
  have hlog0 := Real.log_pos one_lt_two
  -- the telescoping bound
  set g : Ω → ℕ → ℝ := fun ω k => Real.log (labels a b f c h x k (depth a b q k) ω).ncard with hg
  set C : ℝ := ∑ j ∈ Finset.range L, Real.log (W (1 + j)).card with hC
  have hg0 : ∀ ω k, 0 ≤ g ω k := fun ω k => Real.log_nonneg (by exact_mod_cast H.one_le_ncard _ _ _)
  have hgW : ∀ ω k, g ω k ≤ Real.log (W k).card := fun ω k => by
    have h2 := H.one_le_ncard k (depth a b q k) ω
    refine Real.log_le_log (by exact_mod_cast h2) ?_
    have := Set.ncard_le_ncard (hW k (depth a b q k) ω) (W k).finite_toSet
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  have htel : ∀ N ω, -C ≤ ∑ k ∈ Finset.range N, (g ω (k + 1 + L) - g ω (k + 1)) := fun N ω => by
    rw [sum_range_shift_sub (g ω) L N, hC, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hg0 ω (N + 1 + j); have := hgW ω (1 + j); linarith
  have hstep : ∀ k, 1 ≤ k → ∀ ω, g ω (k + L) - g ω k
      ≤ D R L k ω + (1 - R) * (G R L k).indicator (fun _ => (1 : ℝ)) ω + Real.log 2 :=
    fun k hk ω => H.log_incr_le_dev (hW k) R ω (hq₀ L q le_rfl k hk ω)
  have hDi : ∀ k, Integrable (D R L k) (κ u) := fun k =>
    Integrable.of_bound (hdevm R L k).aestronglyMeasurable _ (Eventually.of_forall (hdevb R L k))
  have hGi : ∀ k, Integrable ((G R L k).indicator fun _ => (1 : ℝ)) (κ u) := fun k =>
    (integrable_const _).indicator (hGm' R L k)
  have hint : ∀ N : ℕ, -C ≤ ∑ k ∈ Finset.range N, ∫ ω, D R L (k + 1) ω ∂(κ u)
      + (1 - R) * ∑ k ∈ Finset.range N, (κ u).real (G R L (k + 1)) + N * Real.log 2 := by
    intro N
    have hi : ∀ k, Integrable (fun ω => D R L k ω + (1 - R) * (G R L k).indicator (fun _ => (1 : ℝ)) ω
        + Real.log 2) (κ u) := fun k => ((hDi k).add ((hGi k).const_mul _)).add (integrable_const _)
    have h2 : ∫ _, -C ∂(κ u) ≤ ∫ ω, ∑ k ∈ Finset.range N, (D R L (k + 1) ω
        + (1 - R) * (G R L (k + 1)).indicator (fun _ => (1 : ℝ)) ω + Real.log 2) ∂(κ u) :=
      integral_mono (integrable_const _) (integrable_finsetSum _ fun k _ => hi (k + 1)) fun ω =>
        (htel N ω).trans (Finset.sum_le_sum fun k _ => hstep (k + 1) (by omega) ω)
    rw [integral_finsetSum _ fun k _ => hi (k + 1)] at h2
    simp only [integral_const, probReal_univ, one_smul] at h2
    refine h2.trans_eq ?_
    have h3 : ∀ k, ∫ ω, (D R L k ω + (1 - R) * (G R L k).indicator (fun _ => (1 : ℝ)) ω + Real.log 2) ∂(κ u)
        = ∫ ω, D R L k ω ∂(κ u) + (1 - R) * (κ u).real (G R L k) + Real.log 2 := fun k => by
      have i1 : Integrable (fun ω => D R L k ω + (1 - R) * (G R L k).indicator (fun _ => (1 : ℝ)) ω) (κ u) :=
        (hDi k).add ((hGi k).const_mul _)
      rw [integral_add i1 (integrable_const _), integral_add (hDi k) ((hGi k).const_mul _),
        integral_const_mul, integral_indicator (hGm' R L k), setIntegral_const]
      simp
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have hclim : Tendsto (fun N : ℕ => C * (N : ℝ)⁻¹) atTop (𝓝 (C * 0)) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul C
  rw [mul_zero] at hclim
  filter_upwards [hev, (hdev R L).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hclim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_gt_atTop 0]
    with N h2 h3 h4 hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h5 := hint N
  set SG := ∑ k ∈ Finset.range N, (κ u).real (G R L (k + 1)) with hSG
  have hSG' : (N : ℝ)⁻¹ * SG ≤ ε / 4 := by
    have h6 := mul_le_mul_of_nonneg_left h5 (inv_pos.2 hN0).le
    have h7 : (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ∫ ω, D R L (k + 1) ω ∂(κ u) + (1 - R) * SG + N * Real.log 2)
        = avg κ N u (D R L) + (1 - R) * ((N : ℝ)⁻¹ * SG) + Real.log 2 := by
      rw [avg]; field_simp
    rw [h7] at h6
    have h8 : avg κ N u (D R L) < 1 / 2 := h3
    have hR0 : 0 < (R : ℝ) - 1 := lt_trans (by positivity) hRε
    have h9 : ((R : ℝ) - 1) * ((N : ℝ)⁻¹ * SG) ≤ Real.log 2 + 1 := by linarith
    rw [div_lt_iff₀ hε] at hRε
    by_contra h10
    have h11 := mul_lt_mul_of_pos_left (not_le.1 h10) hR0
    linarith
  have hcon : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (κ u).real {ω | ENNReal.ofReal η ≤
      conc (a * (b⁻¹) ^ L) (lam (depth a b q (k + 1)) ω)} ≤ ε / 4 := by
    have h6 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2.le
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_sum fun k _ => measure_ne_top _ _] at h6
    exact h6
  have hfinal : ∑ k ∈ Finset.range N, (κ u).real {ω | 16 * Real.exp R
        ≤ ((labels a b f c h x (k + 1) (depth a b q (k + 1)) ω).ncard : ℝ)}
      ≤ SG + ∑ k ∈ Finset.range N, (κ u).real {ω | ENNReal.ofReal η ≤
        conc (a * (b⁻¹) ^ L) (lam (depth a b q (k + 1)) ω)} := by
    rw [hSG, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ =>
      (measureReal_mono (H.many_subset (hW (k + 1)) R)).trans (measureReal_union_le _ _)
  have := mul_le_mul_of_nonneg_left hfinal (inv_pos.2 hN0).le
  rw [mul_add] at this
  linarith

/-- The depth `j(k) = ⌊k / log_b a⌋` of the natural interval. -/
noncomputable def natDepth (a b : ℝ) (k : ℕ) : ℕ := ⌊(k : ℝ) / Real.logb b a⌋₊

/-- **Many cuts cannot persist**: the number of branches in the natural interval is tight. -/
theorem tight_natural [IsProbabilityMeasure P] [IsMarkovKernel κ] : ∀ᵐ u ∂(P.map x), ∀ ε : ℝ, 0 < ε →
    ∃ A : ℕ, ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      (κ u).real {ω | A < (labels a b f c h x (k + 1) (natDepth a b (k + 1)) ω).ncard} ≤ ε := by
  filter_upwards [H.tight_depth] with u hu ε hε
  obtain ⟨q, A, hA⟩ := hu (ε / 2) (by positivity)
  have hl : 0 < Real.logb b a := Real.logb_pos H.one_lt_b H.one_lt_a
  set d := q + ⌈Real.logb b a⌉₊ with hd
  set n := (br b d '' Ico (0 : ℝ) 1).ncard with hn
  obtain ⟨A', hA'⟩ := exists_nat_gt (|A| * n)
  refine ⟨A', ?_⟩
  have hcomp : ∀ k, {ω | A' < (labels a b f c h x (k + 1 + d) (natDepth a b (k + 1 + d)) ω).ncard}
      ⊆ {ω | A ≤ ((labels a b f c h x (k + 1) (depth a b q (k + 1)) ω).ncard : ℝ)} := by
    intro k ω hω
    have h1 : depth a b q (k + 1) ≤ natDepth a b (k + 1 + d) := by
      rw [depth, natDepth]
      refine Nat.le_floor ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
      rw [div_add_one hl.ne']
      have := Nat.le_ceil (Real.logb b a)
      gcongr; push_cast [hd]; linarith
    have h2 := (Set.ncard_le_ncard (labels_anti (b := b) (f := f) (k + 1 + d) h1 ω)
      (H.labels_finite _ _ _)).trans (H.ncard_add_le_const (k := k + 1) (by omega) d _ ω)
    have h3 : (A' : ℝ) < (labels a b f c h x (k + 1) (depth a b q (k + 1)) ω).ncard * n := by
      have h4 : A' < (labels a b f c h x (k + 1) (depth a b q (k + 1)) ω).ncard * n := lt_of_lt_of_le hω h2
      exact_mod_cast h4
    by_contra hlt
    have hlt' : ((labels a b f c h x (k + 1) (depth a b q (k + 1)) ω).ncard : ℝ) < A := not_le.1 hlt
    have h5 : ((labels a b f c h x (k + 1) (depth a b q (k + 1)) ω).ncard : ℝ) * n ≤ |A| * n := by
      gcongr; exact hlt'.le.trans (le_abs_self A)
    linarith
  have hclim : Tendsto (fun N : ℕ => (d : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 (d * 0)) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul _
  rw [mul_zero] at hclim
  filter_upwards [hA, hclim.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)), eventually_gt_atTop 0]
    with N h1 h2 hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set B : ℕ → ℝ := fun k =>
    (κ u).real {ω | A' < (labels a b f c h x (k + 1) (natDepth a b (k + 1)) ω).ncard} with hB
  have h3 : ∑ k ∈ Finset.range N, B k ≤ d + ∑ k ∈ Finset.range N, B (k + d) := by
    have h4 : ∑ k ∈ Finset.range N, B k ≤ ∑ k ∈ Finset.range (d + N), B k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => measureReal_nonneg
    refine h4.trans ?_
    rw [Finset.sum_range_add]
    refine add_le_add ?_ (Finset.sum_congr rfl fun k _ => by rw [add_comm d k]).le
    refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => measureReal_le_one).trans_eq ?_
    simp
  have h4 : ∑ k ∈ Finset.range N, B (k + d) ≤ ∑ k ∈ Finset.range N,
      (κ u).real {ω | A ≤ ((labels a b f c h x (k + 1) (depth a b q (k + 1)) ω).ncard : ℝ)} := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h5 := measureReal_mono (μ := κ u) (hcomp k)
    simp only [hB, show k + d + 1 = k + 1 + d by ring]
    exact h5
  have h5 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl h4)) (inv_pos.2 hN0).le
  rw [mul_add] at h5
  change (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, B k ≤ ε
  linarith

end Sampling

end NormalityBeyondPisot
