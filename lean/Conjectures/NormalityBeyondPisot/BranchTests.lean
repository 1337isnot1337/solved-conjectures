import Conjectures.NormalityBeyondPisot.BranchTight

/-!
# Continuous tests on the intercepts of the branches

Compactness facts for bounded continuous tests of `(t, λ, z, y)`, and the sum of a test over the
intercepts of all branches in the natural interval.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal BoundedContinuousFunction NNReal

namespace NormalityBeyondPisot

/-- A compact box of triples `(t, λ, z)`. -/
def box (T Z : ℝ) : Set (ℝ × Law × ℝ) := Icc (-T) T ×ˢ (univ ×ˢ Icc (-Z) Z)

lemma isCompact_box (T Z : ℝ) : IsCompact (box T Z) :=
  isCompact_Icc.prod (isCompact_univ.prod isCompact_Icc)

/-- Uniform continuity of a test in the last two real variables on a box. -/
lemma exists_uniform (g : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ) (T Z : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t ∈ Icc (-T) T, ∀ L : Law, ∀ z ∈ Icc (-Z) Z, ∀ z' ∈ Icc (-Z) Z,
      ∀ y ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Icc (0 : ℝ) 1, |z - z'| < δ → |y - y'| < δ →
        |g ((t, L, z), y) - g ((t, L, z'), y')| < η := by
  let _ : MetricSpace Law := TopologicalSpace.metrizableSpaceMetric Law
  have h := ((isCompact_box T Z).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
    g.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at h
  obtain ⟨δ, hδ, h⟩ := h η hη
  refine ⟨δ, hδ, fun t ht L z hz z' hz' y hy y' hy' h1 h2 => ?_⟩
  refine h _ ⟨⟨ht, mem_univ _, hz⟩, hy⟩ _ ⟨⟨ht, mem_univ _, hz'⟩, hy'⟩ ?_
  simp only [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq]
  exact ⟨⟨hδ, hδ, h1⟩, h2⟩

/-- Countably many tests suffice on a compact set. -/
lemma exists_countable_tests {E : Type*} [TopologicalSpace E] [SecondCountableTopology E] [T2Space E]
    {K : Set E} (hK : IsCompact K) : ∃ G : ℕ → (E →ᵇ ℝ), ∀ g : E →ᵇ ℝ, ∀ η : ℝ, 0 < η →
      ∃ n, ∀ q ∈ K, |g q - G n q| < η := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set ρ : (E →ᵇ ℝ) → C(K, ℝ) := fun g => ⟨fun q => g q, by fun_prop⟩ with hρ
  have : Nonempty (range ρ) := ⟨⟨_, 0, rfl⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (range ρ)
  choose G hG using fun n => (u n).2
  refine ⟨G, fun g η hη => ?_⟩
  obtain ⟨n, hn⟩ := hu.exists_dist_lt ⟨ρ g, g, rfl⟩ hη
  refine ⟨n, fun q hq => ?_⟩
  have h1 : dist (ρ g) (ρ (G n)) < η := by rw [hG]; exact hn
  have h2 := (ContinuousMap.dist_lt_iff hη).1 h1 ⟨q, hq⟩
  rwa [Real.dist_eq] at h2

namespace Sampling

variable {Ω : Type*} {𝓕₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : Kernel ℝ Ω} {a b : ℝ}
  {f : ℝ → ℝ} {α β : ℝ} {x c h : Ω → ℝ} {lam : ℕ → Ω → Law}

/-- The phase `t_k = k - j(k) log_b a - log_b c`. -/
noncomputable def phase (a b : ℝ) (c : Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  k - natDepth a b k * Real.logb b a - Real.logb b (c ω)

/-- The intercept of the branch with label `w` in the natural interval. -/
noncomputable def intercept (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ) (k : ℕ) (w : ℝ) (ω : Ω) : ℝ :=
  b ^ k * pull f c h ω (trunc a (natDepth a b k) (coord c h x ω)) - w

open Classical in
/-- The sum of a function over the intercepts, when there are at most `M` branches. -/
noncomputable def spread (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ) (W : Finset ℝ) (M k : ℕ)
    (F : Ω → ℝ → ℝ) (ω : Ω) : ℝ :=
  ∑ w ∈ W, if w ∈ labels a b f c h x k (natDepth a b k) ω ∧
    (labels a b f c h x k (natDepth a b k) ω).ncard ≤ M then F ω (intercept a b f c h x k w ω) else 0

variable (H : Sampling 𝓕₀ P κ a b f α β x c h lam)
include H

lemma ell_pos : 0 < Real.logb b a := Real.logb_pos H.one_lt_b H.one_lt_a

lemma phase_mem (k : ℕ) (ω : Ω) : phase a b c k ω ∈ Icc (0 : ℝ) (Real.logb b a + 1) := by
  have hb := H.one_lt_b
  have hb0 : 0 < b := by linarith
  have hl := H.ell_pos
  have h1 : (natDepth a b k : ℝ) ≤ k / Real.logb b a := Nat.floor_le (by positivity)
  have h2 : (k : ℝ) / Real.logb b a < natDepth a b k + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hl] at h1
  rw [div_lt_iff₀ hl] at h2
  have h3 := H.mem_c ω
  have hc := H.c_pos ω
  have h4 : Real.logb b (c ω) ≤ 0 := Real.logb_nonpos hb hc.le h3.2
  have h5 : -1 ≤ Real.logb b (c ω) := by
    rw [Real.le_logb_iff_rpow_le hb hc, Real.rpow_neg_one]; exact h3.1
  rw [phase]
  constructor <;> linarith

/-- `b ^ t_k = b ^ k a ^ (-j) c⁻¹`. -/
lemma rpow_phase (k : ℕ) (ω : Ω) :
    b ^ phase a b c k ω = b ^ k * (a⁻¹) ^ natDepth a b k * (c ω)⁻¹ := by
  have hb := H.one_lt_b
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith [H.one_lt_a]
  rw [phase, Real.rpow_sub hb0, Real.rpow_sub hb0, Real.rpow_logb hb0 hb.ne' (H.c_pos ω),
    Real.rpow_natCast, mul_comm (natDepth a b k : ℝ), Real.rpow_mul hb0.le,
    Real.rpow_logb hb0 hb.ne' ha0, Real.rpow_natCast, inv_pow]
  ring

lemma rpow_phase_le (k : ℕ) (ω : Ω) : b ^ phase a b c k ω ≤ a * b := by
  have hb := H.one_lt_b
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith [H.one_lt_a]
  refine (Real.rpow_le_rpow_of_exponent_le hb.le (H.phase_mem k ω).2).trans_eq ?_
  rw [Real.rpow_add hb0, Real.rpow_logb hb0 hb.ne' ha0, Real.rpow_one]

lemma scale_le (k : ℕ) (ω : Ω) : b ^ k * (a⁻¹) ^ natDepth a b k ≤ a * b := by
  have h1 := H.rpow_phase k ω
  have h2 := H.rpow_phase_le k ω
  have ha0 : 0 < a := by linarith [H.one_lt_a]
  have hb0 : 0 < b := by linarith [H.one_lt_b]
  have h3 : 1 ≤ (c ω)⁻¹ := (one_le_inv₀ (H.c_pos ω)).2 (H.mem_c ω).2
  refine (le_mul_of_one_le_right (by positivity) h3).trans ?_
  rwa [← h1]

lemma measurable_phase (k m : ℕ) : Measurable[past 𝓕₀ a (coord c h x) m] (phase a b c k) :=
  ((measurable_const (a := (k : ℝ) - natDepth a b k * Real.logb b a)).sub
    ((Real.measurable_log.comp H.measurable_c).div_const _)).mono le_sup_left le_rfl

lemma measurable_intercept (k : ℕ) (w : ℝ) :
    Measurable[past 𝓕₀ a (coord c h x) (natDepth a b k)] (intercept a b f c h x k w) := by
  have h1 : Measurable[past 𝓕₀ a (coord c h x) (natDepth a b k)]
      fun ω => trunc a (natDepth a b k) (coord c h x ω) := measurable_comp_digs _ (val a)
  have h2 : Measurable[past 𝓕₀ a (coord c h x) (natDepth a b k)]
      fun ω => (trunc a (natDepth a b k) (coord c h x ω) - h ω) / c ω :=
    (h1.sub (H.measurable_h.mono le_sup_left le_rfl)).div (H.measurable_c.mono le_sup_left le_rfl)
  exact ((H.contDiff.continuous.measurable.comp h2).const_mul _).sub_const _

/-- The intercepts are uniformly bounded. -/
lemma exists_intercept_bound : ∃ Z : ℝ, 0 ≤ Z ∧ ∀ k, 1 ≤ k → ∀ ω,
    ∀ w ∈ labels a b f c h x k (natDepth a b k) ω, |intercept a b f c h x k w ω| ≤ Z := by
  obtain ⟨M, K, -, hK, hMK⟩ := H.exists_bounds
  have ha0 : 0 < a := by linarith [H.one_lt_a]
  have hb0 : 0 < b := by linarith [H.one_lt_b]
  refine ⟨K * (a * b) + 1, by positivity, ?_⟩
  rintro k hk ω _ ⟨v, hv, rfl⟩
  have h1 := H.tcyl_mem hv
  have h2 := (hMK ω).2 _ (mem_tests (H.left_mem (natDepth a b k) ω).1) v (mem_tests hv.1)
  have h3 := iterate_mem_unit (b := b) hk (pull f c h ω v)
  set T := trunc a (natDepth a b k) (coord c h x ω) with hT
  have h4 : |T - v| ≤ (a⁻¹) ^ natDepth a b k := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have e : intercept a b f c h x k (br b k (pull f c h ω v)) ω
      = b ^ k * (pull f c h ω T - pull f c h ω v) + (greedy b)^[k] (pull f c h ω v) := by
    rw [intercept, br]; ring
  have h5 : |b ^ k * (pull f c h ω T - pull f c h ω v)| ≤ K * (a * b) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < b ^ k)]
    calc _ ≤ b ^ k * (K * (a⁻¹) ^ natDepth a b k) := by gcongr; exact h2.trans (by gcongr)
      _ = K * (b ^ k * (a⁻¹) ^ natDepth a b k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (H.scale_le k ω) hK
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add h5 ?_)
  rw [abs_of_nonneg h3.1]; exact h3.2.le

lemma spread_mono {k : ℕ} {W : Finset ℝ} (hW : ∀ m ω, labels a b f c h x k m ω ⊆ W) (M : ℕ)
    {F F' : Ω → ℝ → ℝ} {η : ℝ} (hη : 0 ≤ η) (ω : Ω)
    (h1 : ∀ w ∈ labels a b f c h x k (natDepth a b k) ω,
      F ω (intercept a b f c h x k w ω) ≤ F' ω (intercept a b f c h x k w ω) + η) :
    spread a b f c h x W M k F ω ≤ spread a b f c h x W M k F' ω + M * η := by
  classical
  by_cases hM : (labels a b f c h x k (natDepth a b k) ω).ncard ≤ M
  · have h2 : spread a b f c h x W M k F ω ≤ spread a b f c h x W M k F' ω
        + (∑ w ∈ W, if w ∈ labels a b f c h x k (natDepth a b k) ω then (1 : ℝ) else 0) * η := by
      rw [spread, spread, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hw : w ∈ labels a b f c h x k (natDepth a b k) ω
      · simp only [hw, hM, and_self, ite_true, one_mul]; exact h1 w hw
      · simp [hw]
    rw [← H.ncard_eq_sum hW] at h2
    refine h2.trans ?_
    have : ((labels a b f c h x k (natDepth a b k) ω).ncard : ℝ) ≤ M := by exact_mod_cast hM
    gcongr
  · simp only [spread, hM, and_false, ite_false, Finset.sum_const_zero, zero_add]; positivity

lemma abs_spread_le {k : ℕ} {W : Finset ℝ} (hW : ∀ m ω, labels a b f c h x k m ω ⊆ W) (M : ℕ)
    {F : Ω → ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ω z, |F ω z| ≤ C) (ω : Ω) :
    |spread a b f c h x W M k F ω| ≤ M * C := by
  have h0 : spread a b f c h x W M k (fun _ _ => 0) ω = 0 := by simp [spread]
  have h1 := H.spread_mono hW M (F := F) (F' := fun _ _ => 0) hC0 ω fun w _ => by
    linarith [(abs_le.1 (hC ω (intercept a b f c h x k w ω))).2]
  have h2 := H.spread_mono hW M (F := fun _ _ => 0) (F' := F) hC0 ω fun w _ => by
    linarith [(abs_le.1 (hC ω (intercept a b f c h x k w ω))).1]
  rw [h0] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- Joint measurability of the spread test. -/
lemma measurable_spread {k : ℕ} (W : Finset ℝ) (M : ℕ) (g : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ) :
    Measurable fun q : Past (past 𝓕₀ a (coord c h x) (natDepth a b k)) × ℝ =>
      spread a b f c h x W M k (fun ω z => g ((phase a b c k ω, lam (natDepth a b k) ω, z), q.2)) q.1 := by
  classical
  set j := natDepth a b k with hj
  refine Finset.measurable_sum _ fun w _ => Measurable.ite ?_ ?_ measurable_const
  · have h1 : MeasurableSet {ω : Past (past 𝓕₀ a (coord c h x) j) | w ∈ labels a b f c h x k j ω ∧
        (labels a b f c h x k j ω).ncard ≤ M} := by
      refine MeasurableSet.inter (H.measurableSet_mem_labels k j w) ?_
      have := measurableSet_le (H.measurable_ncard k j) (measurable_const (a := (M : ℝ)))
      simp only [Nat.cast_le] at this
      exact this
    exact measurable_fst h1
  · have h1 : Measurable fun ω : Past (past 𝓕₀ a (coord c h x) j) =>
        (phase a b c k ω, lam j ω, intercept a b f c h x k w ω) :=
      Measurable.prodMk (H.measurable_phase k j) (Measurable.prodMk (H.law j).measurable
        (H.measurable_intercept k w))
    exact g.continuous.measurable.comp ((h1.comp measurable_fst).prodMk measurable_snd)

end Sampling

end NormalityBeyondPisot
