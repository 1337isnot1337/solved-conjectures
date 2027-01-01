import Conjectures.PartialCubeProfiles.Thm

/-! # The covered part of a cube -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The cube `[-a,a]^d`. -/
def Qb (d : ℕ) (a : ℝ) : Set (Eu d) := {x | ∀ i, |x i| ≤ a}

lemma Qb_closed (a : ℝ) : IsClosed (Qb d a) := by
  rw [Qb, ofPred_forall]; exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma Qb_mono {a b : ℝ} (h : a ≤ b) : Qb d a ⊆ Qb d b := fun _ hx i => (hx i).trans h

lemma Qb_norm {a : ℝ} (ha : 0 ≤ a) {x : Eu d} (hx : x ∈ Qb d a) : ‖x‖ ≤ d * a := norm_le_of_coord ha hx

lemma Qb_compact (a : ℝ) : IsCompact (Qb d a) := by
  refine (isCompact_closedBall (0 : Eu d) (d * max a 0)).of_isClosed_subset (Qb_closed a) fun x hx => ?_
  rw [mem_closedBall_zero_iff]; exact Qb_norm (le_max_right _ _) (Qb_mono (le_max_left _ _) hx)

lemma Qb_vol {a : ℝ} (ha : 0 ≤ a) : volume (Qb d a) = ENNReal.ofReal ((2 * a) ^ d) := by
  have e : Qb d a = (WithLp.ofLp : Eu d → (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun _ => Icc (-a) a) := by
    ext x; simp only [Qb, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, mem_Icc, abs_le]
  rw [e, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by linarith)]
  congr 2; ring

lemma Qb_real {a : ℝ} (ha : 0 ≤ a) : volume.real (Qb d a) = (2 * a) ^ d := by
  rw [Measure.real, Qb_vol ha, ENNReal.toReal_ofReal (by positivity)]

lemma Qb_fin (a : ℝ) : volume (Qb d a) < ∞ := (Qb_compact a).measure_lt_top

/-- A continuous test between two cubes. -/
lemma cube_test {a b : ℝ} (h : a < b) : ∃ φ : Tst d, (∀ x, 0 ≤ φ.1 x ∧ φ.1 x ≤ 1) ∧ (∀ x ∈ Qb d a, φ.1 x = 1) ∧ ∀ x ∉ Qb d b, φ.1 x = 0 := by
  have h1 : IsClosed {x : Eu d | ∃ i, b ≤ |x i|} := by
    rw [ofPred_exists]; exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (by fun_prop)
  obtain ⟨f, h2, h3, h4, h5⟩ := exists_continuous_one_zero_of_isCompact (Qb_compact (d := d) a) h1
    (Set.disjoint_left.2 fun x hx ⟨i, hi⟩ => absurd (hi.trans (hx i)) (not_le.2 h))
  refine ⟨⟨f, f.continuous, h4⟩, fun x => h5 x, fun x hx => h2 hx, fun x hx => h3 ?_⟩
  simp only [Qb, mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨i, hi⟩ := hx; exact ⟨i, hi.le⟩

variable [NeZero d]

/-- The pattern of a single visit to the origin. -/
noncomputable def star (d : ℕ) : Pat d := Finsupp.single 0 ⊤

/-- Its constant, the probability of no return. -/
noncomputable def ks (d : ℕ) [NeZero d] : ℝ := cap (star d)

/-- The limiting density of visited sites. -/
noncomputable def dens (h : Eu d → ℝ) (x : Eu d) : ℝ := 1 - Real.exp (-(ks d * h x ^ 2))

/-- The covered volume of the cube `[-a,a]^d`. -/
noncomputable def cov (a : ℝ) (h : Eu d → ℝ) : ℝ := ∫ x in Qb d a, dens h x

lemma ks_nonneg : 0 ≤ ks d := cap_nonneg _

lemma dens_nonneg (h : Eu d → ℝ) (x : Eu d) : 0 ≤ dens h x := by
  have := mul_nonneg (ks_nonneg (d := d)) (sq_nonneg (h x))
  have : Real.exp (-(ks d * h x ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [dens]; linarith

lemma dens_le_one (h : Eu d → ℝ) (x : Eu d) : dens h x ≤ 1 := by rw [dens]; linarith [Real.exp_pos (-(ks d * h x ^ 2))]

lemma dens_meas {h : Eu d → ℝ} (hm : AEStronglyMeasurable h volume) : AEStronglyMeasurable (dens h) volume :=
  aestronglyMeasurable_const.sub (Real.continuous_exp.comp_aestronglyMeasurable ((hm.pow 2).const_mul (ks d)).neg)

lemma dens_int {h : Eu d → ℝ} (hm : AEStronglyMeasurable h volume) (a : ℝ) : IntegrableOn (dens h) (Qb d a) :=
  Measure.integrableOn_of_bounded (M := 1) (Qb_fin a).ne (dens_meas hm) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (dens_nonneg h x)]; exact dens_le_one h x)

lemma cov_diff {h : Eu d → ℝ} (hm : AEStronglyMeasurable h volume) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    cov b h ≤ cov a h + ((2 * b) ^ d - (2 * a) ^ d) := by
  have h1 : cov b h - cov a h = ∫ x in Qb d b \ Qb d a, dens h x :=
    (setIntegral_sdiff (Qb_closed a).measurableSet (dens_int hm b) (Qb_mono hab)).symm
  have h2 : ∫ x in Qb d b \ Qb d a, dens h x ≤ ∫ _x in Qb d b \ Qb d a, (1 : ℝ) :=
    integral_mono ((dens_int hm b).mono_set sdiff_subset) (integrableOn_const ((measure_mono sdiff_subset).trans_lt (Qb_fin b)).ne) fun x => dens_le_one h x
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_sdiff (Qb_mono hab) (Qb_closed a).measurableSet (Qb_fin b).ne, Qb_real ha, Qb_real (ha.trans hab)] at h2
  linarith

lemma dens_mul_int {h : Eu d → ℝ} (hm : AEStronglyMeasurable h volume) (φ : Tst d) : Integrable fun x => φ.1 x * dens h x := by
  have h1 : Integrable φ.1 := φ.2.1.integrable_of_hasCompactSupport φ.2.2
  refine h1.mono (φ.2.1.aestronglyMeasurable.mul (dens_meas hm)) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (dens h x), abs_of_nonneg (dens_nonneg h x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (dens_le_one h x)

/-- The density test of a cutoff lies between the covered volumes. -/
lemma cov_test {h : Eu d → ℝ} (hm : AEStronglyMeasurable h volume) {a b : ℝ} {φ : Tst d}
    (h1 : ∀ x, 0 ≤ φ.1 x ∧ φ.1 x ≤ 1) (h2 : ∀ x ∈ Qb d a, φ.1 x = 1) (h3 : ∀ x ∉ Qb d b, φ.1 x = 0) :
    cov a h ≤ prof h (some (star d), φ) ∧ prof h (some (star d), φ) ≤ cov b h := by
  have e : prof h (some (star d), φ) = ∫ x, φ.1 x * dens h x := rfl
  rw [e, cov, cov, ← integral_indicator (Qb_closed a).measurableSet, ← integral_indicator (Qb_closed b).measurableSet]
  refine ⟨integral_mono ((integrable_indicator_iff (Qb_closed a).measurableSet).2 (dens_int hm a)) (dens_mul_int hm φ) fun x => ?_,
    integral_mono (dens_mul_int hm φ) ((integrable_indicator_iff (Qb_closed b).measurableSet).2 (dens_int hm b)) fun x => ?_⟩
  · beta_reduce
    by_cases hx : x ∈ Qb d a
    · rw [indicator_of_mem hx, h2 x hx, one_mul]
    · rw [indicator_of_notMem hx]; exact mul_nonneg (h1 x).1 (dens_nonneg h x)
  · beta_reduce
    by_cases hx : x ∈ Qb d b
    · rw [indicator_of_mem hx]; exact mul_le_of_le_one_left (dens_nonneg h x) (h1 x).2
    · rw [indicator_of_notMem hx, h3 x hx, zero_mul]

omit [NeZero d] in
/-- Volumes of nearby cubes. -/
lemma vol_near {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ < a ∧ (2 * (a + δ)) ^ d - (2 * a) ^ d < ε ∧ (2 * a) ^ d - (2 * (a - δ)) ^ d < ε := by
  have h1 : Tendsto (fun δ : ℝ => (2 * (a + δ)) ^ d - (2 * a) ^ d) (𝓝 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => (2 * (a + δ)) ^ d - (2 * a) ^ d := by fun_prop
    simpa using this.tendsto 0
  have h2 : Tendsto (fun δ : ℝ => (2 * a) ^ d - (2 * (a - δ)) ^ d) (𝓝 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => (2 * a) ^ d - (2 * (a - δ)) ^ d := by fun_prop
    simpa using this.tendsto 0
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, a1, a2, a3, a4⟩ := (h3.and (((eventually_lt_nhds ha).and ((h1.eventually_lt_const hε).and (h2.eventually_lt_const hε))).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ, a1, a2, a3, a4⟩

/-- **The covered volume is continuous in the statistics.** -/
theorem cov_lim {ι : Type*} {L : Filter ι} {u : ι → Eu d → ℝ} {h : Eu d → ℝ} (hu : ∀ᶠ i in L, AEStronglyMeasurable (u i) volume)
    (hm : AEStronglyMeasurable h volume) (hl : Tendsto (fun i => prof (u i)) L (𝓝 (prof h))) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => cov a (u i)) L (𝓝 (cov a h)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, h1, h2, h3, h4⟩ := vol_near (d := d) ha (half_pos hε)
  obtain ⟨φ, p1, p2, p3⟩ := cube_test (d := d) (show a < a + δ by linarith)
  obtain ⟨ψ, q1, q2, q3⟩ := cube_test (d := d) (show a - δ < a by linarith)
  filter_upwards [hu, (tendsto_pi_nhds.1 hl (some (star d), φ)).eventually_lt_const (show _ < cov a h + ε by
      linarith [(cov_test hm p1 p2 p3).2, cov_diff hm ha.le (show a ≤ a + δ by linarith)]),
    (tendsto_pi_nhds.1 hl (some (star d), ψ)).eventually_const_lt (show cov a h - ε < _ by
      linarith [(cov_test hm q1 q2 q3).1, cov_diff hm (show 0 ≤ a - δ by linarith) (show a - δ ≤ a by linarith)])] with i b1 b2 b3
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(cov_test b1 p1 p2 p3).1, (cov_test b1 q1 q2 q3).2]

end PartialCubeProfiles
