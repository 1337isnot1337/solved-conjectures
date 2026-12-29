import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Polynomials that approximate a logarithmic potential

A potential with a continuous density on a curve and one point mass is a limit of normalized
logarithms of products of linear factors. The zeros are the points of the measure and the
multiplicities are integer parts.
-/

open MeasureTheory Set Metric Filter Topology

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- Convergence of Riemann sums with left end points. -/
lemma tendsto_riemann {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (k / N)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, g t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hNR : (N₀ : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by have : (0 : ℝ) ≤ N₀ := N₀.cast_nonneg
                               linarith
  have hNδ : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hδ] at hN₀; nlinarith
  have hstep : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / N - k / N = 1 / N := fun k => by push_cast; ring
  have hsum : ∑ k ∈ Finset.range N, ∫ t in ((k : ℕ) : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, g t =
      ∫ t in (0 : ℝ)..1, g t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => hg.intervalIntegrable _ _]
    simp [hN0.ne']
  have hterm : ∀ k ∈ Finset.range N, |(N : ℝ)⁻¹ * g (k / N) -
      ∫ t in ((k : ℕ) : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, g t| ≤ ε / 2 * (1 / N) := by
    intro k hk
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by gcongr; simp
    have h1 : (N : ℝ)⁻¹ * g (k / N) =
        ∫ _ in ((k : ℕ) : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, g (k / N) := by
      rw [intervalIntegral.integral_const, hstep, smul_eq_mul, one_div]
    rw [h1, ← intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _)]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k : ℝ) / N)
      (b := ((k + 1 : ℕ) : ℝ) / N) (f := fun t => g (k / N) - g t) (C := ε / 2) fun t ht => by
        rw [uIoc_of_le hle] at ht
        have h0 : 0 ≤ (k : ℝ) / N := by positivity
        have h3 : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; push_cast; exact hkN
        have h4 := hδ' (k / N) ⟨h0, hle.trans h3⟩ t ⟨h0.trans ht.1.le, ht.2.trans h3⟩ (by
          rw [dist_comm, Real.dist_eq, abs_of_pos (by linarith [ht.1])]
          linarith [ht.2, hstep k])
        rw [← dist_eq_norm]; exact h4.le
    rwa [hstep, abs_of_pos (by positivity), Real.norm_eq_abs] at h2
  rw [Real.dist_eq, ← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hterm).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (N : ℝ) * (ε / 2 * (1 / N)) = ε / 2 := by field_simp
  linarith

/-- The product with zeros at the points `X (2 π k / N)` and at `a`. -/
def approxProd (h : ℝ → ℝ) (X : ℝ → ℂ) (m : ℝ) (a : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  (∏ k ∈ Finset.range N, (z - X (2 * Real.pi * (k / N))) ^ ⌊N * h (2 * Real.pi * (k / N))⌋₊) *
    (z - a) ^ ⌊(N : ℝ) ^ 2 * m⌋₊

variable {h : ℝ → ℝ} {X : ℝ → ℂ} {m : ℝ} {a : ℂ}

/-- Where the potential is positive, the products are eventually larger than `1`. -/
theorem eventually_one_lt (hh : Continuous h) (hh0 : ∀ t, 0 ≤ h t) (hX : Continuous X)
    (hm : 0 ≤ m) {z : ℂ} (hz : ∀ t, z ≠ X t) (hza : z ≠ a)
    (hU : 0 < (2 * Real.pi)⁻¹ * (∫ θ in 0..2 * Real.pi, h θ * Real.log ‖z - X θ‖) +
      m * Real.log ‖z - a‖) :
    ∀ᶠ N : ℕ in atTop, 1 < ‖approxProd h X m a N z‖ := by
  set U := (2 * Real.pi)⁻¹ * (∫ θ in 0..2 * Real.pi, h θ * Real.log ‖z - X θ‖) +
    m * Real.log ‖z - a‖ with hUd
  set l : ℝ → ℝ := fun t => Real.log ‖z - X (2 * Real.pi * t)‖ with hl
  set q : ℝ → ℝ := fun t => h (2 * Real.pi * t) with hq
  have hlin : Continuous fun t : ℝ => 2 * Real.pi * t := continuous_const.mul continuous_id
  have hlc : Continuous l := (continuous_const.sub (hX.comp hlin)).norm.log fun t =>
    norm_ne_zero_iff.2 (sub_ne_zero.2 (hz _))
  have hqc : Continuous q := hh.comp hlin
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hlc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  set A := |Real.log ‖z - a‖| with hA
  have hint : ∫ t in (0 : ℝ)..1, q t * l t =
      (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, h θ * Real.log ‖z - X θ‖ := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun θ => h θ * Real.log ‖z - X θ‖) (c := 2 * Real.pi) (by positivity)
    rw [mul_zero, mul_one, smul_eq_mul] at this
    exact this
  have hlim := tendsto_riemann (hqc.mul hlc)
  rw [show (∫ t in (0 : ℝ)..1, (q * l) t) = ∫ t in (0 : ℝ)..1, q t * l t from rfl, hint] at hlim
  have hev := hlim.eventually (lt_mem_nhds (show U - m * Real.log ‖z - a‖ - U / 2 <
    (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, h θ * Real.log ‖z - X θ‖ by linarith))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((C + A) / (U / 2))
  filter_upwards [hev, eventually_ge_atTop (N₁ + 1)] with N hN hNN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNR : (N₁ : ℝ) ≤ N := by exact_mod_cast (show N₁ ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hne : ∀ t, z - X t ≠ 0 := fun t => sub_ne_zero.2 (hz t)
  have hnea : z - a ≠ 0 := sub_ne_zero.2 hza
  have hlog : Real.log ‖approxProd h X m a N z‖ =
      (∑ k ∈ Finset.range N, (⌊N * q (k / N)⌋₊ : ℝ) * l (k / N)) +
        (⌊(N : ℝ) ^ 2 * m⌋₊ : ℝ) * Real.log ‖z - a‖ := by
    rw [approxProd, norm_mul, norm_prod, norm_pow, Real.log_mul
      (Finset.prod_ne_zero_iff.2 fun k _ => norm_ne_zero_iff.2 (pow_ne_zero _ (hne _)))
      (pow_ne_zero _ (norm_ne_zero_iff.2 hnea)), Real.log_pow,
      Real.log_prod fun k _ => norm_ne_zero_iff.2 (pow_ne_zero _ (hne _))]
    simp only [norm_pow, Real.log_pow, hq, hl]
  have hfl : ∀ {s v : ℝ}, 0 ≤ s → s * v - |v| ≤ (⌊s⌋₊ : ℝ) * v := fun {s v} hs => by
    have h1 := Nat.floor_le hs
    have h2 := Nat.lt_floor_add_one s
    have h3 : (s - ⌊s⌋₊) * v ≤ |v| := by
      calc _ ≤ |(s - ⌊s⌋₊) * v| := le_abs_self _
        _ = (s - ⌊s⌋₊) * |v| := by rw [abs_mul, abs_of_nonneg (by linarith)]
        _ ≤ 1 * |v| := by gcongr; linarith
        _ = |v| := one_mul _
    linarith
  have hs1 : ∑ k ∈ Finset.range N, ((N : ℝ) * (q (k / N) * l (k / N)) - C) ≤
      ∑ k ∈ Finset.range N, (⌊N * q (k / N)⌋₊ : ℝ) * l (k / N) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have h1 := hfl (s := N * q (k / N)) (v := l (k / N)) (mul_nonneg hN0.le (hh0 _))
    have h2 : |l (k / N)| ≤ C := hC _ ⟨by positivity, by
      rw [div_le_one hN0]; exact_mod_cast (Finset.mem_range.1 hk).le⟩
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hs1
  have hs2 := hfl (s := (N : ℝ) ^ 2 * m) (v := Real.log ‖z - a‖) (by positivity)
  change _ < (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, q (k / N) * l (k / N) at hN
  set S := ∑ k ∈ Finset.range N, q (k / N) * l (k / N)
  have hS : (N : ℝ) * (N : ℝ) * (U - m * Real.log ‖z - a‖ - U / 2) < N * S := by
    have h1 := mul_lt_mul_of_pos_left hN (mul_pos hN0 hN0)
    rwa [show (N : ℝ) * N * ((N : ℝ)⁻¹ * S) = N * S by field_simp] at h1
  have hpos : 0 < Real.log ‖approxProd h X m a N z‖ := by
    rw [hlog]
    rw [div_lt_iff₀ (by positivity)] at hN₁
    have h1 : C + A < N * (U / 2) := hN₁.trans_le (by gcongr)
    have h2 : N * (C + A) < N * (N * (U / 2)) := by gcongr
    have h3 : A ≤ N * A := le_mul_of_one_le_left (abs_nonneg _) hN1
    nlinarith
  by_contra hcon
  exact absurd (Real.log_nonpos (norm_nonneg _) (not_lt.1 hcon)) (not_le.2 hpos)

/-- A product over a finite range with multiplicities is a product over `Fin n`. -/
lemma approxProd_eq (h : ℝ → ℝ) (X : ℝ → ℂ) (m : ℝ) (a : ℂ) (N : ℕ) {S : Set ℂ}
    (hX : ∀ t, X t ∈ S) (ha : a ∈ S) : ∃ n : ℕ, ∃ x : Fin n → ℂ, (∀ i, x i ∈ S) ∧
      ∀ z, approxProd h X m a N z = ∏ i, (z - x i) := by
  let μ : Option (Fin N) → ℕ := fun o => o.elim ⌊(N : ℝ) ^ 2 * m⌋₊
    fun k => ⌊N * h (2 * Real.pi * (k / N))⌋₊
  let v : Option (Fin N) → ℂ := fun o => o.elim a fun k => X (2 * Real.pi * (k / N))
  let e := Fintype.equivFin (Σ o, Fin (μ o))
  refine ⟨_, fun i => v (e.symm i).1, fun i => ?_, fun z => ?_⟩
  · have hv : ∀ o, v o ∈ S := fun o => by
      rcases o with _ | k
      · exact ha
      · exact hX _
    exact hv _
  · rw [Equiv.prod_comp e.symm fun s : (Σ o, Fin (μ o)) => z - v s.1, Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_option]
    rw [approxProd, mul_comm, Finset.prod_range]
    rfl

lemma volume_real_line : volume {z : ℂ | z.im = 0} = 0 := by
  have h1 : (LinearMap.ker Complex.imLm : Submodule ℝ ℂ) ≠ ⊤ := fun h => by
    have : Complex.I ∈ (LinearMap.ker Complex.imLm : Submodule ℝ ℂ) := by rw [h]; trivial
    simp at this
  exact Measure.addHaar_submodule volume _ h1

/-- **Approximation of the sublevel set.** If the potential is positive off the real line and
outside a closed disc, there is a product of linear factors whose sublevel set has area less than any
number above the area of that disc. -/
theorem exists_prod_small_area (hh : Continuous h) (hh0 : ∀ t, 0 ≤ h t) (hX : Continuous X)
    (hm : 0 ≤ m) {S : Set ℂ} (hXS : ∀ t, X t ∈ S) (haS : a ∈ S) (hS : ∀ z ∈ S, z.im = 0)
    {R : ℝ} (hSR : ∀ z ∈ S, ‖z‖ ≤ R) {ρ : ℝ}
    (hU : ∀ z : ℂ, z.im ≠ 0 → ρ < ‖z - a‖ →
      0 < (2 * Real.pi)⁻¹ * (∫ θ in 0..2 * Real.pi, h θ * Real.log ‖z - X θ‖) +
        m * Real.log ‖z - a‖) {B : ENNReal} (hB : volume (closedBall a ρ) < B) :
    ∃ n : ℕ, 0 < n ∧ ∃ x : Fin n → ℂ, (∀ i, x i ∈ S) ∧
      volume {z | ‖∏ i, (z - x i)‖ ≤ 1} < B := by
  choose n x hx hprod using fun N => approxProd_eq h X m a N hXS haS
  set L : ℕ → Set ℂ := fun N => {z | ‖approxProd h X m a N z‖ ≤ 1} ∩ closedBall 0 (R + 1) with hL
  have hc : ∀ N, Continuous (approxProd h X m a N) := fun N => by
    rw [funext (hprod N)]; fun_prop
  have hLm : ∀ N, MeasurableSet (L N) := fun N =>
    ((isClosed_le (hc N).norm continuous_const).inter isClosed_closedBall).measurableSet
  set T : ℕ → Set ℂ := fun M => ⋃ N ≥ M, L N with hT
  have hTm : ∀ M, MeasurableSet (T M) := fun M =>
    MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun _ => hLm N
  have hanti : Antitone T := fun M M' hM => iUnion₂_subset fun N hN =>
    subset_iUnion₂_of_subset N (hM.trans hN) Subset.rfl
  have hfin : volume (T 0) ≠ ⊤ := ((measure_mono (iUnion₂_subset fun N _ =>
    inter_subset_right)).trans_lt (isCompact_closedBall (0 : ℂ) (R + 1)).measure_lt_top).ne
  have hlim := tendsto_measure_iInter_atTop (μ := volume)
    (fun M => (hTm M).nullMeasurableSet) hanti ⟨0, hfin⟩
  have hev : ∀ z : ℂ, z.im ≠ 0 → ρ < ‖z - a‖ → ∀ᶠ N : ℕ in atTop, 1 < ‖approxProd h X m a N z‖ :=
    fun z him hρ =>
      have hne : ∀ u ∈ S, z ≠ u := fun u hu h => him (h ▸ hS u hu)
      eventually_one_lt hh hh0 hX hm (fun t => hne _ (hXS t)) (hne _ haS) (hU z him hρ)
  have hsub : ⋂ M, T M ⊆ closedBall a ρ ∪ {z : ℂ | z.im = 0} := by
    intro z hz
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have him : z.im ≠ 0 := hcon.2
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (hev z him (by rw [← dist_eq_norm]; simpa using hcon.1))
    obtain ⟨N, hN, hzN⟩ := mem_iUnion₂.1 (mem_iInter.1 hz M)
    exact absurd (hM N hN) (not_lt.2 hzN.1)
  have hvol : volume (⋂ M, T M) < B := by
    refine ((measure_mono hsub).trans (measure_union_le _ _)).trans_lt ?_
    rwa [volume_real_line, add_zero]
  -- the degree is eventually positive
  have hz₀ : ((|ρ| + 1 : ℝ) : ℂ) * Complex.I + a - a = ((|ρ| + 1 : ℝ) : ℂ) * Complex.I := by ring
  have hdeg := hev (((|ρ| + 1 : ℝ) : ℂ) * Complex.I + a) (by
    rw [Complex.add_im, hS a haS, Complex.mul_I_im, Complex.ofReal_re, add_zero]
    positivity) (by
    rw [hz₀, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self ρ])
  obtain ⟨M, hM, hM1⟩ := ((hlim.eventually (gt_mem_nhds hvol)).and hdeg).exists
  have hn : 0 < n M := by
    by_contra h0
    rw [hprod, norm_prod, Finset.prod_eq_one fun i _ => (h0 (i.pos)).elim] at hM1
    exact lt_irrefl _ hM1
  have hLB : volume (L M) < B :=
    (measure_mono (subset_iUnion₂_of_subset M le_rfl Subset.rfl)).trans_lt hM
  refine ⟨n M, hn, x M, hx M, (measure_mono fun z hz => ?_).trans_lt hLB⟩
  have hz1 : ‖approxProd h X m a M z‖ ≤ 1 := by rw [hprod]; exact hz
  refine ⟨hz1, ?_⟩
  by_contra hcon
  have hz2 : R + 1 < ‖z‖ := by simpa using hcon
  refine absurd hz1 (not_le.2 ?_)
  rw [hprod, norm_prod]
  have h1 : ∀ i, 1 < ‖z - x M i‖ := fun i => by
    have := norm_sub_norm_le z (x M i)
    linarith [hSR _ (hx M i)]
  calc (1 : ℝ) < ‖z - x M ⟨0, hn⟩‖ := h1 _
    _ ≤ ∏ i, ‖z - x M i‖ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin (n M)))]
        exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ fun i _ => (h1 i).le)

end

end ErdosContinuumLemniscateArea
