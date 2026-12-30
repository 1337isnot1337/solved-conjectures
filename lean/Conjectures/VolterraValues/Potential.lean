import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.VolterraValues.Psh

/-!
# The set where a subharmonic function is `-∞` has capacity zero

Let `v` be subharmonic on a connected open set `D`, not identically `-∞`, and let `Q ⊆ D` be
compact with `v = -∞` on `Q`. If the capacity of `Q` were positive, there would be a nonzero
finite measure on a small compact part `Q₁` of `Q` whose logarithmic potential `p` is bounded
below. Then `δ v - p` is subharmonic for all `δ > 0`. Comparing its value at a point with `v ≠ -∞`
with its mean value on a circle around `Q₁`, and letting `δ → 0`, gives a contradiction.
-/

open Set Metric Real Filter Topology MeasureTheory

namespace VolterraValues

open DiscriminantsAndCapacity

/-- The logarithmic potential of a measure. -/
noncomputable def pot (μ : Measure ℂ) (z : ℂ) : ℝ := ∫ w, Real.log ‖z - w‖ ∂μ

section Pot

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {Q : Set ℂ}

/-- For a compact set `L` disjoint from `Q` the kernel is bounded on `L × Q`. -/
lemma exists_kernel_bound (hQ : IsCompact Q) {L : Set ℂ} (hL : IsCompact L) (hd : Disjoint L Q) :
    ∃ C, ∀ z ∈ L, ∀ w ∈ Q, |Real.log ‖z - w‖| ≤ C := by
  have hc : ContinuousOn (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (L ×ˢ Q) := by
    refine ContinuousOn.log (by fun_prop) fun p hp h => ?_
    have : p.1 = p.2 := sub_eq_zero.1 (norm_eq_zero.1 h)
    exact Set.disjoint_left.1 hd hp.1 (this ▸ hp.2)
  obtain ⟨C, hC⟩ := (hL.prod hQ).exists_bound_of_continuousOn hc
  exact ⟨C, fun z hz w hw => hC (z, w) ⟨hz, hw⟩⟩

lemma measurable_log_sub (z : ℂ) : Measurable fun w : ℂ => Real.log ‖z - w‖ := by fun_prop

lemma continuousOn_pot (hQ : IsCompact Q) (hμ : μ Qᶜ = 0) : ContinuousOn (pot μ) Qᶜ := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hQ.isClosed.isOpen_compl z hz
  have hsub : closedBall z (r / 2) ⊆ Qᶜ := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨C, hC⟩ := exists_kernel_bound hQ (isCompact_closedBall z (r / 2))
    (Set.disjoint_left.2 fun x hx hxQ => hsub hx hxQ)
  have hae : ∀ᵐ w ∂μ, w ∈ Q := by rw [ae_iff]; exact hμ
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := fun _ => C)
    (Eventually.of_forall fun x => (measurable_log_sub x).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [closedBall_mem_nhds z (by positivity : 0 < r / 2)] with x hx
    filter_upwards [hae] with w hw
    exact hC x hx w hw
  · filter_upwards [hae] with w hw
    refine ContinuousAt.log (by fun_prop) fun h => ?_
    exact hz (sub_eq_zero.1 (norm_eq_zero.1 h) ▸ hw)

lemma circleAverage_pot (hQ : IsCompact Q) (hμ : μ Qᶜ = 0) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : Disjoint (sphere c r) Q) :
    circleAverage (pot μ) c r = ∫ w, circleAverage (fun z => Real.log ‖z - w‖) c r ∂μ := by
  obtain ⟨C, hC⟩ := exists_kernel_bound hQ (isCompact_sphere c r) hd
  have hae : ∀ᵐ w ∂μ, w ∈ Q := by rw [ae_iff]; exact hμ
  simp only [circleAverage_def, pot, smul_eq_mul]
  rw [integral_const_mul]
  congr 1
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc 0 (2 * π))) :=
    ⟨by simp [Set.uIoc]⟩
  refine intervalIntegral_integral_swap ?_
  refine Integrable.of_bound (C := C) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have : Measurable fun q : ℝ × ℂ => Real.log ‖circleMap c r q.1 - q.2‖ := by
      have : Continuous (circleMap c r) := continuous_circleMap c r
      fun_prop
    exact this
  · have : ∀ᵐ q ∂((volume.restrict (Set.uIoc 0 (2 * π))).prod μ), q.2 ∈ Q :=
      Measure.quasiMeasurePreserving_snd.ae hae
    filter_upwards [this] with q hq
    exact hC _ (circleMap_mem_sphere c hr.le _) _ hq

/-- The potential has the mean value property on discs that do not meet `Q`. -/
lemma circleAverage_pot_off (hQ : IsCompact Q) (hμ : μ Qᶜ = 0) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : Disjoint (closedBall c r) Q) : circleAverage (pot μ) c r = pot μ c := by
  have hae : ∀ᵐ w ∂μ, w ∈ Q := by rw [ae_iff]; exact hμ
  rw [circleAverage_pot hQ hμ hr (hd.mono_left sphere_subset_closedBall)]
  refine integral_congr_ae ?_
  filter_upwards [hae] with w hw
  have h1 : r < ‖c - w‖ := by
    by_contra h
    exact Set.disjoint_left.1 hd (by
      rw [mem_closedBall, dist_comm, dist_eq_norm]; exact not_lt.1 h) hw
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
    posLog_eq_log (by
      rw [abs_mul, abs_inv, abs_norm, abs_of_pos hr, inv_mul_eq_div, one_le_div hr]
      exact h1.le),
    Real.log_mul (inv_ne_zero hr.ne') (hr.trans h1).ne', Real.log_inv]
  ring

/-- The mean value of the potential on a circle around `Q`. -/
lemma circleAverage_pot_in (hQ : IsCompact Q) (hμ : μ Qᶜ = 0) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : Q ⊆ ball c r) : circleAverage (pot μ) c r = μ.real univ * Real.log r := by
  have hae : ∀ᵐ w ∂μ, w ∈ Q := by rw [ae_iff]; exact hμ
  rw [circleAverage_pot hQ hμ hr (Set.disjoint_left.2 fun x hx hxQ => by
    have := hd hxQ
    rw [mem_ball, mem_sphere.1 hx] at this
    exact lt_irrefl _ this), ← smul_eq_mul, ← integral_const]
  refine integral_congr_ae ?_
  filter_upwards [hae] with w hw
  exact circleAverage_log_norm_sub_const_of_mem_closedBall (by
    rw [abs_of_pos hr]; exact ball_subset_closedBall (hd hw))

end Pot

/-- A compact set of positive capacity carries measures with a potential that is bounded below,
and they can be found on arbitrarily small parts of the set. -/
lemma exists_bounded_potential {Q : Set ℂ} (hQ : IsCompact Q) (hcap : 0 < capacity Q) :
    ∃ q ∈ Q, ∀ ρ > 0, ∃ Q₁ ⊆ Q ∩ closedBall q ρ, IsCompact Q₁ ∧ ∃ μ : Measure ℂ,
      IsFiniteMeasure μ ∧ μ Q₁ᶜ = 0 ∧ 0 < μ.real univ ∧ ∃ M, ∀ z ∉ Q₁, -M ≤ pot μ z := by
  -- a bound for the diameter
  obtain ⟨D, hD1, hD⟩ : ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ D := by
    obtain ⟨C, hC⟩ := hQ.isBounded.exists_norm_le
    refine ⟨max 1 (C + C), le_max_left _ _, fun x hx y hy => le_max_of_le_right ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (hC x hx) (hC y hy))
  obtain ⟨μ, hprob, hμQ, hen⟩ := exists_limit_measure hQ hcap hD
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  set L := Real.log D with hLdef
  set κ := Real.log (capacity Q) with hκ
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have hepos : ∀ n, 0 < e n := fun n => by positivity
  have he1 : ∀ n, e n ≤ D := fun n => le_trans (by
    simp only [he]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hD1
  set k : ℕ → ℂ × ℂ → ℝ := fun n => kernel D (e n) with hk
  have hkc : ∀ n, Continuous (k n) := fun n => continuous_kernel D (hepos n)
  have hkL : ∀ n p, k n p ≤ L := fun n p => kernel_le (hepos n) (he1 n) p
  have hkb : ∀ n p, ‖k n p‖ ≤ max |Real.log (e n)| |L| := fun n p =>
    abs_le_max_abs_abs (le_kernel D (hepos n) p) (hkL n p)
  have hkint : ∀ n z, Integrable (fun w => k n (z, w)) μ := fun n z =>
    Integrable.of_bound ((hkc n).comp (by fun_prop)).aestronglyMeasurable _
      (Eventually.of_forall fun w => hkb n (z, w))
  have hkanti : ∀ p, Antitone fun n => k n p := by
    intro p m n hmn
    refine Real.log_le_log ((hepos n).trans_le (le_max_right _ _)) (max_le_max_left _ ?_)
    exact one_div_le_one_div_of_le (by positivity) (by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith)
  set g : ℕ → ℂ → ℝ := fun n z => ∫ w, k n (z, w) ∂μ with hg
  have hgc : ∀ n, Continuous (g n) := fun n =>
    continuous_of_dominated (fun z => ((hkc n).comp (by fun_prop)).aestronglyMeasurable)
      (fun z => Eventually.of_forall fun w => hkb n (z, w)) (integrable_const _)
      (Eventually.of_forall fun w => (hkc n).comp (by fun_prop))
  have hgL : ∀ n z, g n z ≤ L := fun n z => by
    have := integral_mono (hkint n z) (integrable_const L) fun w => hkL n (z, w)
    simpa using this
  have hgb : ∀ n z, ‖g n z‖ ≤ max |Real.log (e n)| |L| := fun n z => by
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (Eventually.of_forall fun w => hkb n (z, w))
  have hganti : ∀ z, Antitone fun n => g n z := fun z m n hmn =>
    integral_mono (hkint n z) (hkint m z) fun w => hkanti _ hmn
  have hgint : ∀ n, Integrable (g n) μ := fun n =>
    Integrable.of_bound (hgc n).aestronglyMeasurable _ (Eventually.of_forall (hgb n))
  have hgen : ∀ n, κ ≤ ∫ z, g n z ∂μ := fun n => by
    have h1 := hen (e n) (hepos n) (he1 n)
    rwa [integral_prod _ (Integrable.of_bound (hkc n).aestronglyMeasurable _
      (Eventually.of_forall (hkb n)))] at h1
  have hκL : κ ≤ L := (hgen 0).trans (by
    simpa using integral_mono (hgint 0) (integrable_const L) (hgL 0))
  -- the sets where the truncated potentials are very negative
  set M : ℝ := 2 * (L - κ) + 1 with hM
  set B : ℕ → Set ℂ := fun n => {z | L + M ≤ L - g n z} with hB
  have hBm : ∀ n, μ.real (B n) ≤ 1 / 2 := by
    intro n
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun z => L - g n z)
      (Eventually.of_forall fun z => sub_nonneg.2 (hgL n z)) ((integrable_const L).sub (hgint n))
      (L + M)
    rw [integral_sub (integrable_const L) (hgint n)] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    have h2 : (L + M) * μ.real (B n) ≤ L - κ := h1.trans (by linarith [hgen n])
    have h3 : 0 ≤ μ.real (B n) := measureReal_nonneg
    nlinarith
  have hBmono : Monotone B := fun m n hmn z hz => by
    have := hganti z hmn
    simp only [hB, mem_ofPred_eq] at hz this ⊢
    linarith
  have hBU : μ (⋃ n, B n) ≤ ENNReal.ofReal (1 / 2) := by
    refine le_of_tendsto (tendsto_measure_iUnion_atTop hBmono) (Eventually.of_forall fun n => ?_)
    rw [Function.comp_apply, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hBm n)
  set A : Set ℂ := Q ∩ ⋂ n, {z | -M ≤ g n z} with hA
  have hAc : IsCompact A :=
    hQ.inter_right (isClosed_iInter fun n => isClosed_le continuous_const (hgc n))
  have hAμ : μ A ≠ 0 := by
    intro h0
    have h1 : (univ : Set ℂ) ⊆ A ∪ (Qᶜ ∪ ⋃ n, B n) := by
      intro z _
      by_cases hzQ : z ∈ Q
      · by_cases hz : ∀ n, -M ≤ g n z
        · exact Or.inl ⟨hzQ, mem_iInter.2 hz⟩
        · push Not at hz
          obtain ⟨n, hn⟩ := hz
          refine Or.inr (Or.inr (mem_iUnion.2 ⟨n, ?_⟩))
          simp only [hB, mem_ofPred_eq]; linarith
      · exact Or.inr (Or.inl hzQ)
    have h2 : μ univ ≤ μ A + (μ Qᶜ + μ (⋃ n, B n)) := (measure_mono h1).trans
      ((measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _))
    rw [h0, hμQ, zero_add, zero_add, measure_univ] at h2
    have h3 := h2.trans hBU
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h3
    norm_num at h3
  obtain ⟨q, hqA, hq⟩ : ∃ q ∈ A, ∀ t ∈ 𝓝[A] q, μ t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hAμ (hAc.measure_zero_of_nhdsWithin hcon)
  refine ⟨q, hqA.1, fun ρ hρ => ⟨A ∩ closedBall q ρ, fun z hz => ⟨hz.1.1, hz.2⟩,
    hAc.inter_right isClosed_closedBall, μ.restrict (A ∩ closedBall q ρ), inferInstance, ?_, ?_, ?_⟩⟩
  · rw [Measure.restrict_apply' (hAc.inter_right isClosed_closedBall).measurableSet]
    simp
  · have h1 : μ (A ∩ closedBall q ρ) ≠ 0 :=
      hq _ (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds q hρ)))
    rw [measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos h1 (measure_ne_top _ _)
  set Q₁ := A ∩ closedBall q ρ with hQ₁
  have hQ₁c : IsCompact Q₁ := hAc.inter_right isClosed_closedBall
  have hQ₁ne : Q₁.Nonempty := ⟨q, hqA, mem_closedBall_self hρ.le⟩
  have hQ₁Q : Q₁ ⊆ Q := fun z hz => hz.1.1
  -- a lower bound on `Q₁`, for the truncated kernels
  have hlow : ∀ z ∈ Q₁, ∀ n, -M - L ≤ ∫ w in Q₁, k n (z, w) ∂μ := by
    intro z hz n
    have h1 := integral_add_compl hQ₁c.measurableSet (hkint n z)
    have h2 : -M ≤ g n z := mem_iInter.1 hz.1.2 n
    have h3 : ∫ w in Q₁ᶜ, k n (z, w) ∂μ ≤ L := by
      have h4 := setIntegral_mono (μ := μ) (s := Q₁ᶜ) (hkint n z).integrableOn
        (integrable_const L).integrableOn (fun w => hkL n (z, w))
      refine h4.trans ?_
      rw [setIntegral_const, smul_eq_mul]
      have : μ.real Q₁ᶜ ≤ 1 := measureReal_le_one
      nlinarith
    have h5 : g n z = ∫ w, k n (z, w) ∂μ := rfl
    linarith
  refine ⟨M + L + Real.log 2, fun z hz => ?_⟩
  -- the nearest point of `Q₁`
  obtain ⟨z', hz', hmin⟩ := hQ₁c.exists_infDist_eq_dist hQ₁ne z
  have hnear : ∀ w ∈ Q₁, ‖z - z'‖ ≤ ‖z - w‖ := fun w hw => by
    rw [← dist_eq_norm, ← dist_eq_norm, ← hmin]; exact infDist_le_dist_of_mem hw
  have hdpos : 0 < ‖z - z'‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ hz'))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdpos
  have hpt : ∀ w ∈ Q₁, k n (z', w) - Real.log 2 ≤ Real.log ‖z - w‖ := by
    intro w hw
    have h1 := hnear w hw
    have h2 : ‖z' - w‖ ≤ 2 * ‖z - w‖ := by
      calc ‖z' - w‖ = ‖(z - w) - (z - z')‖ := by congr 1; ring
        _ ≤ ‖z - w‖ + ‖z - z'‖ := norm_sub_le _ _
        _ ≤ 2 * ‖z - w‖ := by linarith
    have h3 : max (min ‖z' - w‖ D) (e n) ≤ 2 * ‖z - w‖ :=
      max_le ((min_le_left _ _).trans h2) (by simp only [he]; linarith)
    have h4 := Real.log_le_log ((hepos n).trans_le (le_max_right _ _)) h3
    rw [Real.log_mul two_ne_zero (hdpos.trans_le h1).ne'] at h4
    have h5 : k n (z', w) = Real.log (max (min ‖z' - w‖ D) (e n)) := rfl
    linarith
  obtain ⟨C, hC⟩ := exists_kernel_bound hQ₁c (isCompact_singleton (x := z))
    (Set.disjoint_singleton_left.2 hz)
  have hint : IntegrableOn (fun w => Real.log ‖z - w‖) Q₁ μ :=
    IntegrableOn.of_bound (measure_lt_top _ _) (measurable_log_sub z).aestronglyMeasurable C
      ((ae_restrict_iff' hQ₁c.measurableSet).2 (Eventually.of_forall fun w hw => hC z rfl w hw))
  have h6 := setIntegral_mono_on ((hkint n z').integrableOn.sub (integrable_const (Real.log 2)))
    hint hQ₁c.measurableSet hpt
  rw [Pi.sub_def] at h6
  rw [integral_sub (hkint n z').integrableOn (integrable_const _), setIntegral_const,
    smul_eq_mul] at h6
  have h7 : μ.real Q₁ ≤ 1 := measureReal_le_one
  have h8 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h9 := hlow z' hz' n
  have h10 : pot (μ.restrict Q₁) z = ∫ w in Q₁, Real.log ‖z - w‖ ∂μ := rfl
  rw [h10]
  nlinarith

/-- **The main result of this file.** A compact set on which a subharmonic function is `-∞` has
capacity zero, if the function is not identically `-∞` on the connected open set where it lives. -/
theorem capacity_eq_zero_of_psh {v : ℂ → EReal} {D Q : Set ℂ} (hv : PSH v D) (hD : IsOpen D)
    (hconn : IsPreconnected D) (hne : ∃ z ∈ D, v z ≠ ⊥) (hQD : Q ⊆ D) (hQ : IsCompact Q)
    (hbot : ∀ z ∈ Q, v z = ⊥) : logCapacity Q = 0 := by
  rw [logCapacity_eq hQ]
  by_contra hcap0
  have hcap : 0 < capacity Q := lt_of_le_of_ne (capacity_nonneg Q) (Ne.symm hcap0)
  obtain ⟨q, hqQ, hq⟩ := exists_bounded_potential hQ hcap
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD q (hQD hqQ)
  set ρ := r / 4 with hρ
  have hρpos : 0 < ρ := by positivity
  obtain ⟨Q₁, hQ₁, hQ₁c, μ, hfin, hμ, hmass, M, hM⟩ := hq ρ hρpos
  -- a point near `q` where `v` is finite
  obtain ⟨c, hcq, hvc⟩ : ∃ c ∈ ball q ρ, v c ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hvz⟩ := hne
    exact hvz (eq_bot_of_open hv hD hconn isOpen_ball
      ((ball_subset_ball (by linarith)).trans hball) ⟨q, mem_ball_self hρpos⟩ hcon z hz)
  have hbig : closedBall c (2 * ρ) ⊆ D := fun x hx => hball (by
    have := dist_triangle x c q
    rw [mem_ball] at hcq ⊢
    rw [mem_closedBall] at hx
    linarith)
  have hcD : c ∈ D := hbig (mem_closedBall_self (by positivity))
  have hQ₁bot : ∀ z ∈ Q₁, v z = ⊥ := fun z hz => hbot z (hQ₁ hz).1
  have hcQ : c ∉ Q₁ := fun h => hvc (hQ₁bot c h)
  have hpc := continuousOn_pot hQ₁c hμ
  -- `δ v - p` is subharmonic
  have hs : ∀ δ : ℝ, 0 < δ → PSH (fun z => (δ : EReal) * v z + ((-pot μ z : ℝ) : EReal)) D := by
    intro δ hδ
    have hw := hv.const_mul hδ
    have hwbot : ∀ z ∈ Q₁, (δ : EReal) * v z = ⊥ := fun z hz => by
      rw [hQ₁bot z hz, EReal.coe_mul_bot_of_pos hδ]
    refine psh_of_local ?_ ?_ ?_
    · intro z hz
      by_cases hzQ : z ∈ Q₁
      · intro y hy
        have hy' : ⊥ < y := bot_le.trans_lt hy
        obtain ⟨y', -, hyy⟩ := EReal.lt_iff_exists_real_btwn.1 hy'
        have h1 := hw.1 z hz ((y' - M : ℝ) : EReal) (by
          beta_reduce; rw [hwbot z hzQ]; exact EReal.bot_lt_coe _)
        filter_upwards [h1] with x hx
        refine lt_of_le_of_lt ?_ hyy
        by_cases hxQ : x ∈ Q₁
        · rw [hwbot x hxQ, EReal.bot_add]; exact bot_le
        · have h2 : ((-pot μ x : ℝ) : EReal) ≤ ((M : ℝ) : EReal) :=
            EReal.coe_le_coe_iff.2 (by linarith [hM x hxQ])
          refine (add_le_add hx.le h2).trans ?_
          rw [← EReal.coe_add]; simp
      · have h1 : ContinuousAt (fun x => ((-pot μ x : ℝ) : EReal)) z :=
          (continuous_coe_real_ereal.continuousAt).comp
            ((hpc.continuousAt (hQ₁c.isClosed.isOpen_compl.mem_nhds hzQ)).neg)
        exact UpperSemicontinuousWithinAt.add' (hw.1 z hz) h1.continuousWithinAt.upperSemicontinuousWithinAt
          (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))
    · exact fun z hz => EReal.add_lt_top (hw.2.1 z hz).ne (EReal.coe_ne_top _)
    · intro a ha
      by_cases haQ : a ∈ Q₁
      · refine ⟨1, one_pos, fun _ _ _ _ _ _ => ?_⟩
        rw [hwbot a haQ, EReal.bot_add]; exact bot_le
      obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.1 (hD.inter hQ₁c.isClosed.isOpen_compl) a ⟨ha, haQ⟩
      refine ⟨r₀, hr₀, fun t ht htr f hf hle => ?_⟩
      have hsub' : closedBall a t ⊆ D ∩ Q₁ᶜ := (closedBall_subset_ball htr).trans hsub
      have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, a + ζ • (t : ℂ) ∈ closedBall a t := by
        intro ζ hζ
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg ht.le]
        exact mul_le_of_le_one_left ht.le (mem_closedBall_zero_iff.1 hζ)
      have hmemS : ∀ ζ ∈ sphere (0 : ℂ) 1, a + ζ • (t : ℂ) ∈ sphere a t := by
        intro ζ hζ
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.1 hζ, one_mul]
      have hpS : ContinuousOn (fun ζ : ℂ => pot μ (a + ζ • (t : ℂ))) (sphere 0 1) :=
        hpc.comp (by fun_prop) fun ζ hζ => (hsub' (hmem ζ (sphere_subset_closedBall hζ))).2
      have hfS : ContinuousOn (fun ζ : ℂ => f (a + ζ • (t : ℂ))) (sphere 0 1) := by fun_prop
      have h1 := hw.2.2 a (t : ℂ) (fun ζ hζ => (hsub' (hmem ζ hζ)).1)
        (fun ζ => f (a + ζ • (t : ℂ)) + pot μ (a + ζ • (t : ℂ))) (hfS.add hpS) fun ζ hζ => by
          have h2 := hle _ (hmemS ζ hζ)
          rw [EReal.coe_neg, ← sub_eq_add_neg] at h2
          have h3 := (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
            (Or.inl (EReal.coe_ne_top _))).1 h2
          rwa [← EReal.coe_add] at h3
      rw [circleAverage_fun_add (hfS.circleIntegrable zero_le_one)
        (hpS.circleIntegrable zero_le_one)] at h1
      have h4 : ∀ h : ℂ → ℝ, circleAverage (fun ζ : ℂ => h (a + ζ • (t : ℂ))) 0 1 =
          circleAverage h a t := fun h => by
        rw [circleAverage_eq_circleAverage_zero_one (f := h) (c := a) (R := t)]
        congr 1; ext ζ; congr 1; rw [smul_eq_mul]; ring
      rw [h4 f, h4 (pot μ), circleAverage_pot_off hQ₁c hμ ht (Set.disjoint_left.2 fun x hx hxQ =>
        (hsub' hx).2 hxQ), EReal.coe_add] at h1
      rw [EReal.coe_neg, ← sub_eq_add_neg]
      exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
            (Or.inl (EReal.coe_ne_top _))).2 h1
  -- the comparison on the circle around `Q₁`
  obtain ⟨y, hy⟩ : ∃ y : ℝ, v c = y :=
    ⟨(v c).toReal, (EReal.coe_toReal (hv.2.1 c hcD).ne hvc).symm⟩
  have hρ2 : 0 < 2 * ρ := by positivity
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, c + ζ • ((2 * ρ : ℝ) : ℂ) ∈ closedBall c (2 * ρ) := by
    intro ζ hζ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hρ2.le]
    exact mul_le_of_le_one_left hρ2.le (mem_closedBall_zero_iff.1 hζ)
  have hQ₁b : Q₁ ⊆ ball c (2 * ρ) := fun w hw => by
    have h1 : dist w q ≤ ρ := (hQ₁ hw).2
    have h2 : dist c q < ρ := hcq
    rw [mem_ball]
    have := dist_triangle_right w c q
    linarith
  have hmemS : ∀ ζ ∈ sphere (0 : ℂ) 1, c + ζ • ((2 * ρ : ℝ) : ℂ) ∉ Q₁ := by
    intro ζ hζ h
    have := hQ₁b h
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hρ2.le, mem_sphere_zero_iff_norm.1 hζ, one_mul] at this
    exact lt_irrefl _ this
  obtain ⟨Mv, hMv⟩ : ∃ Mv : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, v (c + ζ • ((2 * ρ : ℝ) : ℂ)) ≤ Mv := by
    have husc : UpperSemicontinuousOn (fun ζ : ℂ => v (c + ζ • ((2 * ρ : ℝ) : ℂ))) (sphere 0 1) :=
      hv.1.comp (by fun_prop) fun ζ hζ => hbig (hmem ζ (sphere_subset_closedBall hζ))
    obtain ⟨ζm, hζm, hmax⟩ := husc.exists_isMaxOn ⟨1, by simp⟩ (isCompact_sphere _ _)
    exact ⟨_, fun ζ hζ => (hmax hζ).trans (EReal.le_coe_toReal
      (hv.2.1 _ (hbig (hmem _ (sphere_subset_closedBall hζm)))).ne)⟩
  have hpS : ContinuousOn (fun ζ : ℂ => pot μ (c + ζ • ((2 * ρ : ℝ) : ℂ))) (sphere 0 1) :=
    hpc.comp (by fun_prop) hmemS
  have hkey : ∀ δ : ℝ, 0 < δ →
      μ.real univ * Real.log (2 * ρ) - pot μ c ≤ δ * (Mv - y) := by
    intro δ hδ
    have h1 := (hs δ hδ).2.2 c ((2 * ρ : ℝ) : ℂ) (fun ζ hζ => hbig (hmem ζ hζ))
      (fun ζ => -pot μ (c + ζ • ((2 * ρ : ℝ) : ℂ)) + δ * Mv) (hpS.neg.add continuousOn_const)
      fun ζ hζ => by
        have h2 : (δ : EReal) * v (c + ζ • ((2 * ρ : ℝ) : ℂ)) ≤ ((δ * Mv : ℝ) : EReal) := by
          rw [EReal.coe_mul]
          exact mul_le_mul_of_nonneg_left (hMv ζ hζ) (by exact_mod_cast hδ.le)
        refine (add_le_add_left h2 _).trans ?_
        rw [← EReal.coe_add, add_comm]
    beta_reduce at h1
    rw [hy, circleAverage_add_const
      (φ := fun ζ : ℂ => -pot μ (c + ζ • ((2 * ρ : ℝ) : ℂ))) hpS.neg, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    have h3 : circleAverage (fun ζ : ℂ => -pot μ (c + ζ • ((2 * ρ : ℝ) : ℂ))) 0 1 =
        -circleAverage (pot μ) c (2 * ρ) := by
      rw [circleAverage_eq_circleAverage_zero_one (f := pot μ) (c := c) (R := 2 * ρ)]
      have h4 := circleAverage_fun_smul (a := (-1 : ℝ)) (c := (0 : ℂ)) (R := 1)
        (f := fun ζ : ℂ => pot μ (c + ζ • ((2 * ρ : ℝ) : ℂ)))
      simp only [smul_eq_mul, neg_mul, one_mul] at h4
      simp only [smul_eq_mul]
      rw [h4]
      congr 2; ext ζ; congr 1; ring
    rw [h3, circleAverage_pot_in hQ₁c hμ hρ2 hQ₁b] at h1
    linarith
  have hle0 : μ.real univ * Real.log (2 * ρ) - pot μ c ≤ 0 := by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := μ.real univ * Real.log (2 * ρ) - pot μ c)
      (f := 𝓝[>] (0 : ℝ))) (g := fun δ => δ * (Mv - y)) ?_
      (eventually_nhdsWithin_of_forall fun δ hδ => hkey δ hδ)
    have : Tendsto (fun δ : ℝ => δ * (Mv - y)) (𝓝 0) (𝓝 (0 * (Mv - y))) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- the value at `c` is smaller
  have hr' : dist c q + ρ < 2 * ρ := by have : dist c q < ρ := hcq; linarith
  have hae : ∀ᵐ w ∂μ, w ∈ Q₁ := by rw [ae_iff]; exact hμ
  obtain ⟨C, hC⟩ := exists_kernel_bound hQ₁c (isCompact_singleton (x := c))
    (Set.disjoint_singleton_left.2 hcQ)
  have hint : Integrable (fun w => Real.log ‖c - w‖) μ :=
    Integrable.of_bound (measurable_log_sub c).aestronglyMeasurable C
      (by filter_upwards [hae] with w hw; exact hC c rfl w hw)
  have h1 : pot μ c ≤ μ.real univ * Real.log (dist c q + ρ) := by
    rw [← smul_eq_mul, ← integral_const]
    refine integral_mono_ae hint (integrable_const _) ?_
    filter_upwards [hae] with w hw
    refine Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 fun h => hcQ (h ▸ hw))) ?_
    have h2 : dist w q ≤ ρ := (hQ₁ hw).2
    rw [← dist_eq_norm]
    linarith [dist_triangle_right c w q]
  have h2 : Real.log (dist c q + ρ) < Real.log (2 * ρ) :=
    Real.log_lt_log (by positivity) hr'
  nlinarith

end VolterraValues
