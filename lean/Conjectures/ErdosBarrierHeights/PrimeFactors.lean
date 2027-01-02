module

public import Conjectures.ErdosBarrierHeights.DensityTransfer
public import Conjectures.ErdosBarrierHeights.EulerMean
public import Conjectures.ErdosBarrierHeights.PoissonTail

/-!
# Erdős's barrier heights for `ω` and `Ω`

Erdős's height is `H_f(n) = max_{1 ≤ h < n} (f (n - h) - h)` and `J_f(n)` is the smallest `h` at
which it is attained. For `n` uniform on the integers in `[2, X]` and `L = log log X`, this module
proves the joint limit law of the scaled heights and locations for `f = ω` and `f = Ω` together
with the crossing count `g(n) = #{m ≤ n : m + ω(m) > n}`. The limit is `(G, E, G, E, Z)` with
`G` standard Gumbel, `E` exponential of mean one and `Z` centered Gaussian of variance
`π ^ (-1/2)`, all independent (`barrier_joint_limit`). With probability tending to one a single
index is the unique maximizer for both functions (`common_unique_maximizer`).

It follows that `(H_f(n) - log log n) / √(log log n · log log log n)` tends to one in natural
density (`barrier_normalization`), and that neither grouping of Erdős's printed normalization has
a positive finite limit (`printed_product_tendsto_zero`, `printed_quotient_tendsto_atTop`).

The proof compares the prime-divisor counts of `n - 1, n - 2, …` with independent Poisson variables
and bounds the limiting law of the winner from below on open sets by a local limit theorem. The
numbered displays (5), (6), (7) and (8) of the written proof are `mean_le_euler_product`,
`distant_event_tendsto`, `poisson_threshold_uniform` and `poisson_far_tail`.

The divisor results are in `Conjectures.ErdosBarrierHeights`.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set MeasureTheory ProbabilityTheory PomeranceSarkozy
open scoped Topology NNReal ENNReal

/-- **Theorem, equation (1).** For `n` uniform on the integers in `[2, X]`, the two scaled heights,
the two scaled locations and the scaled crossing count converge jointly to `(G, E, G, E, Z)`. -/
theorem barrier_joint_limit :
    Tendsto (fun X : ℕ => (uniformFromTwo X).map (barrierVector X)) atTop (𝓝 barrierLimitLaw) := by
  refine weak_of_event_error window_joint_tendsto fun A hA => ?_
  refine (uniform_sub_window_tendsto fun X => barrierVector X ⁻¹' A).congr fun X => ?_
  rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def]
  congr 2
  · exact (Measure.map_apply Measurable.of_discrete hA).symm
  · exact (Measure.map_apply Measurable.of_discrete hA).symm

/-- The three laws behind `barrierLimitLaw`, and its product form. -/
theorem barrierLimitLaw_spec :
    (barrierLimitLaw : Measure (ℝ × ℝ × ℝ × ℝ × ℝ)) =
        ((gumbelLaw.prod expLaw).prod (gaussianReal 0 (Real.toNNReal (1 / √Real.pi)))).map
          (fun p => (p.1.1, p.1.2, p.1.1, p.1.2, p.2)) ∧
      (∀ x : ℝ, gumbelLaw (Iic x) = ENNReal.ofReal (Real.exp (-Real.exp (-x)))) ∧
      (∀ s : ℝ, 0 ≤ s → expLaw (Ioi s) = ENNReal.ofReal (Real.exp (-s))) ∧
      variance id (gaussianReal 0 (Real.toNNReal (1 / √Real.pi))) = Real.pi ^ (-(1 / 2) : ℝ) := by
  refine ⟨rfl, gumbelLaw_Iic, fun s hs => expLaw_Ioi hs, ?_⟩
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity), Real.sqrt_eq_rpow,
    Real.rpow_neg Real.pi_pos.le, one_div]

/-- With probability tending to one, one index is the unique maximizer for both `ω` and `Ω`. -/
theorem common_unique_maximizer :
    Tendsto (fun X : ℕ => (uniformFromTwo X : Measure ℕ).real
      {n | ∃ h : ℕ, IsUniqueMaximizer omegaReal n h ∧ IsUniqueMaximizer bigOmegaReal n h})
      atTop (𝓝 1) := by
  refine uniform_event_tendsto (A := fun _ => {n | ∃ h : ℕ, IsUniqueMaximizer omegaReal n h ∧
    IsUniqueMaximizer bigOmegaReal n h}) ?_
  have h1 := badSet_tendsto.const_sub 1
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (.of_forall fun _ => measureReal_le_one)
  filter_upwards [psWindowStart_gt] with X hX
  rw [← probReal_compl_eq_one_sub (MeasurableSet.of_discrete)]
  refine measureReal_mono fun n hn => ?_
  have h2 := unique_max_of_notMem_badSet hX.2 hn
  exact ⟨_, (h2 omegaReal (by simp)).1, (h2 bigOmegaReal (by simp)).1⟩

theorem ratio_shift_tendsto : Tendsto (fun X => psL X * Real.log (psL X) /
    ((psL X - 1) * Real.log (psL X - 1))) atTop (𝓝 1) := by
  have hK : Tendsto (fun X => psL X - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) psL_tendsto
  have h1 : Tendsto (fun X => 1 + (psL X - 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp hK).const_add 1
  have h2 : Tendsto (fun X => 1 + Real.log (1 + (psL X - 1)⁻¹) / Real.log (psL X - 1)) atTop
      (𝓝 1) := by
    have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h3
    simpa using (h3.div_atTop (Real.tendsto_log_atTop.comp hK)).const_add 1
  have h4 := h1.mul h2
  rw [one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [hK.eventually_gt_atTop 1] with X h
  have hl : 0 < Real.log (psL X - 1) := Real.log_pos h
  have h5 : 1 + (psL X - 1)⁻¹ = psL X / (psL X - 1) := by
    have : psL X - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [h5, Real.log_div (by linarith) (by linarith)]
  have : psL X - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem normalization_of_scaled (M : ℝ) (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, psStart X ≤ n → n ≤ X → ∀ H : ℝ,
      |(H - barrierCenter (psL X)) / barrierScale (psL X)| ≤ M →
      |(H - Real.log (Real.log n)) / √(Real.log (Real.log n) * Real.log (Real.log (Real.log n)))
        - 1| ≤ ε := by
  have hlog := Real.tendsto_log_atTop.comp psL_tendsto
  have hinv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlog)
  have h1 := (((barrierRoot_div_sqrt_log_tendsto psL_tendsto).sub_const 1).abs).add
    (hinv.const_mul (M + 1))
  rw [sub_self, abs_zero, mul_zero, add_zero] at h1
  have h2 := (ratio_shift_tendsto.mul h1).add (ratio_shift_tendsto.sub_const 1)
  rw [mul_zero, sub_self, add_zero] at h2
  filter_upwards [h2.eventually_le_const hε, loglog_window, psL_tendsto.eventually_ge_atTop 4,
    barrierScale_le_sqrt psL_tendsto] with X hX hwin hL4 hale n hn1 hn2 H hH
  obtain ⟨l1, l2⟩ := hwin n hn1 hn2
  set ℓ := Real.log (Real.log n)
  set L := psL X
  have hL0 : 0 < L := by linarith
  have ha := barrierScale_pos hL0
  have hlL : 0 < Real.log L := Real.log_pos (by linarith)
  have hlL1 : 0 < Real.log (L - 1) := Real.log_pos (by linarith)
  have hlℓ : 0 < Real.log ℓ := Real.log_pos (by linarith)
  have hsq : 0 < √L := Real.sqrt_pos.2 hL0
  have hsl : 0 < √(Real.log L) := Real.sqrt_pos.2 hlL
  have hsq1 : 1 ≤ √L := Real.one_le_sqrt.2 (by linarith)
  set s := √L * √(Real.log L) with hs
  have hs0 : 0 < s := by positivity
  set r := √(ℓ * Real.log ℓ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (mul_pos (by linarith) hlℓ)
  have hrs : r ≤ s := by
    rw [hs, ← Real.sqrt_mul hL0.le]
    apply Real.sqrt_le_sqrt
    have := Real.log_le_log (by linarith) l2
    gcongr
  have ht1 : 1 ≤ s / r := (one_le_div hr0).2 hrs
  have ht2 : s / r ≤ L * Real.log L / ((L - 1) * Real.log (L - 1)) := by
    have h3 : (s / r) ^ 2 = L * Real.log L / (ℓ * Real.log ℓ) := by
      rw [div_pow, hs, mul_pow, Real.sq_sqrt hL0.le, Real.sq_sqrt hlL.le, hr,
        Real.sq_sqrt (mul_pos (by linarith) hlℓ).le]
    have h4 : s / r ≤ (s / r) ^ 2 := by nlinarith
    rw [h3] at h4
    refine h4.trans ?_
    have := Real.log_le_log (by linarith) l1
    have h5 : 0 < L - 1 := by linarith
    have h6 : 0 ≤ ℓ := by linarith
    gcongr
  have hx : |(H - ℓ) / s - 1| ≤
      |barrierRoot L / √(Real.log L) - 1| + (M + 1) * (√(Real.log L))⁻¹ := by
    have e : (H - ℓ) / s - 1 = (barrierRoot L / √(Real.log L) - 1) +
        ((H - barrierCenter L) + (L - ℓ)) / s := by
      have : barrierRoot L / √(Real.log L) = √L * barrierRoot L / s := by
        rw [hs]; field_simp
      rw [this]
      unfold barrierCenter
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    have h3 : |H - barrierCenter L| ≤ M * √L := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha] at hH
      exact hH.trans (by gcongr)
    have h4 : (M + 1) * (√(Real.log L))⁻¹ * s = (M + 1) * √L := by rw [hs]; field_simp
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ L - ℓ by linarith)]
    linarith
  have hY : (H - ℓ) / r - 1 = s / r * ((H - ℓ) / s - 1) + (s / r - 1) := by
    field_simp
    ring
  rw [hY]
  refine (abs_add_le _ _).trans (le_trans ?_ hX)
  rw [abs_mul, abs_of_pos (by positivity : 0 < s / r), abs_of_nonneg (by linarith : 0 ≤ s / r - 1)]
  refine add_le_add ?_ (by linarith)
  exact mul_le_mul ht2 hx (abs_nonneg _) ((by positivity : 0 ≤ s / r).trans ht2)

/-- **Equation (2).** For `f = ω` and `f = Ω`,
`(H_f(n) - log log n) / √(log log n · log log log n) → 1` in natural density. -/
theorem barrier_normalization :
    ∀ f ∈ ({omegaReal, bigOmegaReal} : Set (ℕ → ℝ)), TendstoInDensity (fun n =>
      (barrierHeight f n - Real.log (Real.log n)) /
        √(Real.log (Real.log n) * Real.log (Real.log (Real.log n)))) 1 := by
  intro f hf ε hε
  apply densityOne_of_window
  have h : Tendsto (fun X => (sourceWindowSample X : Measure ℕ) ({n | ¬ |(barrierHeight f n -
      Real.log (Real.log n)) / √(Real.log (Real.log n) * Real.log (Real.log (Real.log n))) - 1| ≤ ε}
      ∩ Finset.Icc (psStart X) X)) atTop (𝓝 0) := by
    refine escape_tendsto sourceWindowSample (fun _ => .of_discrete) window_joint_tendsto
      (F := fun M : ℕ => {p : ℝ × ℝ × ℝ × ℝ × ℝ | (M : ℝ) ≤ max |p.1| |p.2.2.1|})
      (fun M => isClosed_le continuous_const (by fun_prop)) ?_ ?_ fun M => ?_
    · intro a b hab p hp
      have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
      exact h1.trans hp
    · ext p
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨M, hM⟩ := exists_nat_gt (max |p.1| |p.2.2.1|)
      exact ⟨M, not_le.2 hM⟩
    · filter_upwards [normalization_of_scaled M (Nat.cast_nonneg M) hε] with X hX n hn
      obtain ⟨hn1, hn2⟩ := hn
      rw [Finset.coe_Icc, mem_Icc] at hn2
      by_contra hnot
      have hlt := not_le.1 hnot
      refine hn1 (hX n hn2.1 hn2.2 _ ?_)
      rcases hf with rfl | rfl
      · exact (le_max_left _ _).trans hlt.le
      · exact (le_max_right _ _).trans hlt.le
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h2
  exact h2.congr fun X => window_real_inter X _

theorem loglog_tendsto : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop := psL_tendsto

/-- Erdős's printed normalization, read as one product in the denominator, has limit zero:
`H_f(n) / (log log n · √(log log log n)) → 0` in natural density. -/
theorem printed_product_tendsto_zero :
    ∀ f ∈ ({omegaReal, bigOmegaReal} : Set (ℕ → ℝ)), TendstoInDensity (fun n =>
      barrierHeight f n / (Real.log (Real.log n) * √(Real.log (Real.log (Real.log n))))) 0 := by
  intro f hf ε hε
  refine (barrier_normalization f hf 1 one_pos).mono ?_
  have hl := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp loglog_tendsto)
  have h1 := ((tendsto_inv_atTop_zero.comp hl).add ((tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp loglog_tendsto)).const_mul 2))
  rw [mul_zero, add_zero] at h1
  filter_upwards [h1.eventually_le_const hε, loglog_tendsto.eventually_gt_atTop 1] with n hn h2 h3
  simp only [Function.comp] at hn
  set ℓ := Real.log (Real.log n)
  have h0 : 0 < ℓ := by linarith
  have hlℓ : 0 < Real.log ℓ := Real.log_pos h2
  have hs : 0 < √ℓ := Real.sqrt_pos.2 h0
  have hsl : 0 < √(Real.log ℓ) := Real.sqrt_pos.2 hlℓ
  have hss : √ℓ * √ℓ = ℓ := Real.mul_self_sqrt h0.le
  rw [Real.sqrt_mul h0.le] at h3
  set Y := (barrierHeight f n - ℓ) / (√ℓ * √(Real.log ℓ)) with hY
  have hH : barrierHeight f n = ℓ + Y * (√ℓ * √(Real.log ℓ)) := by rw [hY]; field_simp; ring
  have e : barrierHeight f n / (ℓ * √(Real.log ℓ)) = (√(Real.log ℓ))⁻¹ + Y * (√ℓ)⁻¹ := by
    have h4 : (√ℓ)⁻¹ = √ℓ / ℓ := Real.sqrt_div_self.symm
    rw [hH, h4]
    clear_value Y
    field_simp
  rw [sub_zero, e]
  refine (abs_add_le _ _).trans (le_trans ?_ hn)
  rw [abs_of_pos (inv_pos.2 hsl), abs_mul, abs_of_pos (inv_pos.2 hs)]
  have hY2 : |Y| ≤ 2 := by
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h3.1, h3.2]
  gcongr

/-- Erdős's printed normalization, read as a quotient followed by a factor, diverges:
`(H_f(n) / log log n) · √(log log log n) → ∞` in natural density. -/
theorem printed_quotient_tendsto_atTop :
    ∀ f ∈ ({omegaReal, bigOmegaReal} : Set (ℕ → ℝ)), TendstoAtTopInDensity (fun n =>
      barrierHeight f n / Real.log (Real.log n) * √(Real.log (Real.log (Real.log n)))) := by
  intro f hf K
  refine (barrier_normalization f hf 1 one_pos).mono ?_
  have hl := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp loglog_tendsto)
  filter_upwards [hl.eventually_ge_atTop K, loglog_tendsto.eventually_gt_atTop 1] with n hn h2 h3
  simp only [Function.comp] at hn
  set ℓ := Real.log (Real.log n)
  have h0 : 0 < ℓ := by linarith
  have hr : 0 < √(ℓ * Real.log ℓ) := Real.sqrt_pos.2 (mul_pos h0 (Real.log_pos h2))
  have h4 : 0 ≤ (barrierHeight f n - ℓ) / √(ℓ * Real.log ℓ) := by linarith [(abs_le.1 h3).1]
  have h5 : ℓ ≤ barrierHeight f n := by
    have := nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at h4) (inv_pos.2 hr)
    linarith
  calc K ≤ 1 * √(Real.log ℓ) := by rw [one_mul]; exact hn
    _ ≤ _ := by
        gcongr
        exact (one_le_div h0).2 h5

/-- **The limit law in elementary terms.** For `f = ω` and `f = Ω`, every real `x` and every
`s ≥ 0`, the proportion of `n ∈ [2, X]` with `(H_f(n) - b) / a ≤ x` and `J_f(n) / a > s` tends to
`exp (-exp (-x)) * exp (-s)`. -/
theorem barrier_joint_tail :
    ∀ f ∈ ({omegaReal, bigOmegaReal} : Set (ℕ → ℝ)), ∀ x s : ℝ, 0 ≤ s →
      Tendsto (fun X : ℕ => (uniformFromTwo X : Measure ℕ).real
        {n | (barrierHeight f n - barrierCenter (Real.log (Real.log X))) /
            barrierScale (Real.log (Real.log X)) ≤ x ∧
          s < (barrierLoc f n : ℝ) / barrierScale (Real.log (Real.log X))})
        atTop (𝓝 (Real.exp (-Real.exp (-x)) * Real.exp (-s))) := by
  intro f hf x s hs
  have key : ∀ π : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ × ℝ, Continuous π →
      (∀ p : (ℝ × ℝ) × ℝ, π (spread p) = p.1) →
      Tendsto (fun X : ℕ => (uniformFromTwo X : Measure ℕ).real
        {n | (π (barrierVector X n)).1 ≤ x ∧ s < (π (barrierVector X n)).2})
        atTop (𝓝 (Real.exp (-Real.exp (-x)) * Real.exp (-s))) := by
    intro π hπ hπs
    have hlaw : (barrierLimitLaw.map π : Measure (ℝ × ℝ)) = gumbelLaw.prod expLaw := by
      have hsp : Measurable spread := by unfold spread; fun_prop
      change ((((gumbelLaw.prod expLaw).prod (crossingLaw : Measure ℝ)).map spread).map π) = _
      rw [Measure.map_map hπ.measurable hsp, show π ∘ spread = Prod.fst from funext hπs,
        Measure.map_fst_prod, measure_univ, one_smul]
    have h1 := (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ barrier_joint_limit hπ)
    have hg : gumbelLaw {x} = 0 := withDensity_absolutelyContinuous _ _ Real.volume_singleton
    have he : expLaw {s} = 0 := withDensity_absolutelyContinuous _ _ Real.volume_singleton
    have hfr : (barrierLimitLaw.map π : Measure (ℝ × ℝ)) (frontier (Iic x ×ˢ Ioi s)) = 0 := by
      rw [hlaw, frontier_prod_eq, closure_Iic, frontier_Ioi, frontier_Iic, closure_Ioi]
      refine measure_union_null ?_ ?_ <;> rw [Measure.prod_prod]
      · rw [he, mul_zero]
      · rw [hg, zero_mul]
    have h2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h1 hfr
    rw [hlaw, Measure.prod_prod, gumbelLaw_Iic, expLaw_Ioi hs,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h2
    have h3 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h2
    rw [ENNReal.toReal_ofReal (by positivity)] at h3
    refine h3.congr fun X => ?_
    simp only [Function.comp, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hπ.measurable Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_Iic.prod measurableSet_Ioi)]
    rfl
  rcases hf with rfl | rfl
  · exact key (fun p => (p.1, p.2.1)) (by fun_prop) fun p => rfl
  · exact key (fun p => (p.2.2.1, p.2.2.2.1)) (by fun_prop) fun p => rfl

end ErdosBarrierHeights
