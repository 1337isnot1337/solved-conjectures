import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Sqrt

/-!
# Chow–Yu in independent bases: passage from moments to almost sure counts (`TARGETS.md` §4)

Let `f_k ≥ 0` be uniformly bounded random variables and `0 ≤ m_k ≤ B` numbers, and put
`S_N = ∑_{k<N} f_k`, `M_N = ∑_{k<N} m_k`.  Section 4 of `TARGETS.md` derives from

* `E S_N = M_N + O(1)` and `Var S_N ≪ 1 + M_N`

that `S_N ∼ M_N` almost surely when `M_N → ∞` (Chebyshev's inequality and the first
Borel–Cantelli lemma along the first indices with `M_N ≥ j^2`, then monotonicity of both sums),
and that `S_N` stays bounded almost surely when `M_N` is bounded.

* `ae_tendsto_ratio_of_variance`: the divergent case;
* `ae_bounded_of_mean`: the bounded case (only the first moment is used);
* `tendsto_ratio_of_subsequence`: the deterministic interpolation step.
-/

namespace ChowYuIndependentBases

open MeasureTheory ProbabilityTheory Filter Topology

/-- The deterministic interpolation step of `TARGETS.md` §4.  `S` and `M` are nondecreasing,
`M → ∞`, `Nj j` is the first index with `M ≥ j^2`, the overshoot is at most `B`, and along
`Nj` the error is `o(j^2)`.  Then `S_N / M_N → 1`. -/
theorem tendsto_ratio_of_subsequence {S M : ℕ → ℝ} (hS : Monotone S) (hMt : Tendsto M atTop atTop)
    (B : ℝ) (Nj : ℕ → ℕ) (hNj : ∀ j N, Nj j ≤ N ↔ ((j : ℝ)) ^ 2 ≤ M N)
    (hover : ∀ j, M (Nj j) ≤ (j : ℝ) ^ 2 + B)
    (herr : ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop, |S (Nj j) - M (Nj j)| ≤ η * (j : ℝ) ^ 2) :
    Tendsto (fun N => S N / M N) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J1, hJ1⟩ := eventually_atTop.mp (herr (ε / 16) (by positivity))
  have hB0 : 0 ≤ B := by
    have := hover 0
    have h0 := (hNj 0 (Nj 0)).mp le_rfl
    simp at this h0
    linarith
  set J2 : ℕ := ⌈4 * (3 + B) / ε⌉₊ + 1 with hJ2
  set J : ℕ := max (max J1 J2) 1 with hJ
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hMt.eventually_ge_atTop (((J : ℝ) + 1) ^ 2))
  refine ⟨N0, fun N hN => ?_⟩
  have hMN : ((J : ℝ) + 1) ^ 2 ≤ M N := hN0 N hN
  have hMpos : 0 < M N := lt_of_lt_of_le (by positivity) hMN
  set j : ℕ := Nat.sqrt ⌊M N⌋₊ with hj
  have hj2 : ((j : ℝ)) ^ 2 ≤ M N := by
    have h1 : j ^ 2 ≤ ⌊M N⌋₊ := Nat.sqrt_le' _
    have h2 : ((⌊M N⌋₊ : ℕ) : ℝ) ≤ M N := Nat.floor_le hMpos.le
    have : ((j ^ 2 : ℕ) : ℝ) ≤ ((⌊M N⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  have hj3 : M N < ((j : ℝ) + 1) ^ 2 := by
    have h1 : ⌊M N⌋₊ < (j + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have h2 : M N < ((⌊M N⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have : ((⌊M N⌋₊ : ℕ) : ℝ) + 1 ≤ ((((j + 1) ^ 2 : ℕ)) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  have hjJ : J ≤ j := by
    have : (J + 1) ^ 2 ≤ ⌊M N⌋₊ := by
      apply Nat.le_floor
      push_cast
      exact hMN
    have := Nat.le_sqrt'.mpr this
    omega
  have hj1 : (1 : ℝ) ≤ j := by
    have : 1 ≤ j := le_trans (le_max_right _ _) hjJ
    exact_mod_cast this
  have hjJ1 : J1 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hjJ
  have hjJ2 : J2 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hjJ
  -- the lower comparison index
  have hlow1 : Nj j ≤ N := (hNj j N).mpr hj2
  have hlow2 := hJ1 j hjJ1
  have hlow3 : (j : ℝ) ^ 2 ≤ M (Nj j) := (hNj j (Nj j)).mp le_rfl
  have hlow : (j : ℝ) ^ 2 - ε / 16 * (j : ℝ) ^ 2 ≤ S N := by
    have := hS hlow1
    have := (abs_le.mp hlow2).1
    linarith
  -- the upper comparison index
  have hup1 : N ≤ Nj (j + 1) := by
    by_contra hc
    push Not at hc
    have := (hNj (j + 1) N).mp hc.le
    push_cast at this
    linarith
  have hup2 := hJ1 (j + 1) (by omega)
  have hup3 := hover (j + 1)
  have hup : S N ≤ ((j : ℝ) + 1) ^ 2 + B + ε / 16 * ((j : ℝ) + 1) ^ 2 := by
    have := hS hup1
    have := (abs_le.mp hup2).2
    push_cast at hup3 this ⊢
    linarith
  -- the size condition on `j`
  have hJ2' : 4 * (3 + B) / ε ≤ j := by
    have : (⌈4 * (3 + B) / ε⌉₊ : ℝ) + 1 ≤ j := by exact_mod_cast hjJ2
    linarith [Nat.le_ceil (4 * (3 + B) / ε)]
  have hsize : 2 * (j : ℝ) + 1 + B ≤ ε / 4 * (j : ℝ) ^ 2 := by
    have h1 : 4 * (3 + B) ≤ ε * j := by
      rw [div_le_iff₀ hε] at hJ2'; linarith
    nlinarith
  have hsq : ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by nlinarith
  have hbound : |S N - M N| ≤ ε / 2 * (j : ℝ) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [Real.dist_eq, div_sub_one hMpos.ne', abs_div, abs_of_pos hMpos, div_lt_iff₀ hMpos]
  calc |S N - M N| ≤ ε / 2 * (j : ℝ) ^ 2 := hbound
    _ ≤ ε / 2 * M N := by gcongr
    _ < ε * M N := by linarith [mul_pos hε hMpos]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `TARGETS.md` §4, divergent case.  Let `0 ≤ f_k ≤ B` be measurable and `0 ≤ m_k ≤ B`, put
`S_N = ∑_{k<N} f_k` and `M_N = ∑_{k<N} m_k`, and assume `|E S_N - M_N| ≤ C` and
`Var S_N ≤ C (1 + M_N)` for all `N`.  If `M_N → ∞` then `S_N / M_N → 1` almost surely. -/
theorem ae_tendsto_ratio_of_variance (f : ℕ → Ω → ℝ) (m : ℕ → ℝ) (B C : ℝ)
    (hf_meas : ∀ k, Measurable (f k)) (hf0 : ∀ k ω, 0 ≤ f k ω) (hfB : ∀ k ω, f k ω ≤ B)
    (hm0 : ∀ k, 0 ≤ m k) (hmB : ∀ k, m k ≤ B)
    (hmean : ∀ N, |∫ ω, (∑ k ∈ Finset.range N, f k ω) ∂P - ∑ k ∈ Finset.range N, m k| ≤ C)
    (hvar : ∀ N, variance (fun ω => ∑ k ∈ Finset.range N, f k ω) P ≤
      C * (1 + ∑ k ∈ Finset.range N, m k))
    (hdiv : Tendsto (fun N => ∑ k ∈ Finset.range N, m k) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun N => (∑ k ∈ Finset.range N, f k ω) / ∑ k ∈ Finset.range N, m k)
      atTop (𝓝 1) := by
  set M : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, m k with hM
  set S : ℕ → Ω → ℝ := fun N ω => ∑ k ∈ Finset.range N, f k ω with hSdef
  have hMmono : Monotone M := monotone_nat_of_le_succ fun n => by
    simp only [hM, Finset.sum_range_succ]; linarith [hm0 n]
  have hSmono : ∀ ω, Monotone (fun N => S N ω) := fun ω => monotone_nat_of_le_succ fun n => by
    simp only [hSdef, Finset.sum_range_succ]; linarith [hf0 n ω]
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hmean 0)
  have hB0 : 0 ≤ B := le_trans (hm0 0) (hmB 0)
  -- the first index with `M ≥ j^2`
  have hex : ∀ j : ℕ, ∃ N, ((j : ℝ)) ^ 2 ≤ M N := fun j =>
    (hdiv.eventually_ge_atTop _).exists
  classical
  set Nj : ℕ → ℕ := fun j => Nat.find (hex j) with hNjdef
  have hNj : ∀ j N, Nj j ≤ N ↔ ((j : ℝ)) ^ 2 ≤ M N := by
    intro j N
    constructor
    · intro h; exact le_trans (Nat.find_spec (hex j)) (hMmono h)
    · intro h; exact Nat.find_min' (hex j) h
  have hover : ∀ j, M (Nj j) ≤ (j : ℝ) ^ 2 + B := by
    intro j
    rcases Nat.eq_zero_or_eq_succ_pred (Nj j) with h0 | h1
    · rw [h0]; simp only [hM, Finset.range_zero, Finset.sum_empty]; positivity
    · have hlt : ¬ ((j : ℝ)) ^ 2 ≤ M (Nj j).pred :=
        Nat.find_min (hex j) (Nat.pred_lt (by omega))
      push Not at hlt
      rw [h1]
      simp only [hM, Finset.sum_range_succ] at hlt ⊢
      linarith [hmB (Nj j).pred]
  -- second moments
  have hmeas : ∀ N, Measurable (S N) := fun N =>
    Finset.measurable_sum _ fun k _ => hf_meas k
  have hmemLp : ∀ N, MemLp (S N) 2 P := by
    intro N
    refine memLp_of_bounded (a := 0) (b := N * B) (Filter.Eventually.of_forall fun ω => ?_)
      (hmeas N).aestronglyMeasurable 2
    constructor
    · exact Finset.sum_nonneg fun k _ => hf0 k ω
    · calc S N ω ≤ ∑ _k ∈ Finset.range N, B := Finset.sum_le_sum fun k _ => hfB k ω
        _ = N * B := by simp
  -- Chebyshev and Borel–Cantelli along `Nj (j+1)`
  have hsumm : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  have hBC : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, ω ∉ {ω | ((j : ℝ) + 1) ^ 2 / (n + 1) ≤
      |S (Nj (j + 1)) ω - ∫ ω', S (Nj (j + 1)) ω' ∂P|} := by
    intro n
    apply ae_eventually_notMem
    set K : ℝ := C * (2 + B) * ((n : ℝ) + 1) ^ 2
    have hle : ∀ j : ℕ, P {ω | ((j : ℝ) + 1) ^ 2 / (n + 1) ≤
        |S (Nj (j + 1)) ω - ∫ ω', S (Nj (j + 1)) ω' ∂P|} ≤
        ENNReal.ofReal (K * (1 / ((j : ℝ) + 1) ^ 2)) := by
      intro j
      have hc : 0 < ((j : ℝ) + 1) ^ 2 / (n + 1) := by positivity
      refine le_trans (meas_ge_le_variance_div_sq (hmemLp _) hc) (ENNReal.ofReal_le_ofReal ?_)
      have hv := hvar (Nj (j + 1))
      have ho := hover (j + 1)
      push_cast at ho
      have hj1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ j := j.cast_nonneg
        nlinarith
      have hvb : variance (S (Nj (j + 1))) P ≤ C * (2 + B) * ((j : ℝ) + 1) ^ 2 := by
        calc variance (S (Nj (j + 1))) P ≤ C * (1 + M (Nj (j + 1))) := hv
          _ ≤ C * (1 + (((j : ℝ) + 1) ^ 2 + B)) := by gcongr
          _ ≤ C * (2 + B) * ((j : ℝ) + 1) ^ 2 := by
            rw [mul_assoc]; gcongr; nlinarith
      rw [div_le_iff₀ (by positivity)]
      calc variance (S (Nj (j + 1))) P ≤ C * (2 + B) * ((j : ℝ) + 1) ^ 2 := hvb
        _ = K * (1 / ((j : ℝ) + 1) ^ 2) * (((j : ℝ) + 1) ^ 2 / (n + 1)) ^ 2 := by
          simp only [K]; field_simp
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hsumm.mul_left K)]
    exact ENNReal.ofReal_ne_top
  rw [← ae_all_iff] at hBC
  filter_upwards [hBC] with ω hω
  apply tendsto_ratio_of_subsequence (hSmono ω) hdiv B Nj hNj hover
  intro η hη
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / η)
  have hn' : 1 / ((n : ℝ) + 1) ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hn
    nlinarith
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hω n)
  obtain ⟨J', hJ'⟩ := exists_nat_gt (Real.sqrt (2 * C / η))
  rw [eventually_atTop]
  refine ⟨J + J' + 1, fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h1 := hJ i (by omega)
  have h2 := hmean (Nj (i + 1))
  have hi : (J' : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast (show J' ≤ i + 1 by omega)
  have hC : C ≤ η / 2 * ((i : ℝ) + 1) ^ 2 := by
    have hs : Real.sqrt (2 * C / η) < (i : ℝ) + 1 := lt_of_lt_of_le hJ' hi
    have := Real.sq_sqrt (show 0 ≤ 2 * C / η by positivity)
    have h3 : 2 * C / η ≤ ((i : ℝ) + 1) ^ 2 := by
      rw [← this]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs.le 2
    rw [div_le_iff₀ hη] at h3
    nlinarith
  have h4 : ((i : ℝ) + 1) ^ 2 / (n + 1) ≤ η / 2 * ((i : ℝ) + 1) ^ 2 := by
    rw [div_eq_mul_one_div, mul_comm]; gcongr
  push_cast
  calc |S (Nj (i + 1)) ω - M (Nj (i + 1))|
      ≤ |S (Nj (i + 1)) ω - ∫ ω', S (Nj (i + 1)) ω' ∂P| +
          |∫ ω', S (Nj (i + 1)) ω' ∂P - M (Nj (i + 1))| := abs_sub_le _ _ _
    _ ≤ η / 2 * ((i : ℝ) + 1) ^ 2 + η / 2 * ((i : ℝ) + 1) ^ 2 := by
        gcongr
        · linarith
        · exact h2.trans hC
    _ = η * ((i : ℝ) + 1) ^ 2 := by ring

/-- `TARGETS.md` §4, bounded case: for nonnegative measurable `f_k`, if
`E ∑_{k<N} f_k ≤ K` for all `N`, then `∑_{k<N} f_k` stays bounded almost surely. -/
theorem ae_bounded_of_mean (f : ℕ → Ω → ℝ) (K : ℝ)
    (hf_meas : ∀ k, Measurable (f k)) (hf0 : ∀ k ω, 0 ≤ f k ω) (hfB : ∃ B, ∀ k ω, f k ω ≤ B)
    (hmean : ∀ N, ∫ ω, (∑ k ∈ Finset.range N, f k ω) ∂P ≤ K) :
    ∀ᵐ ω ∂P, ∃ K' : ℝ, ∀ N, ∑ k ∈ Finset.range N, f k ω ≤ K' := by
  obtain ⟨B, hB⟩ := hfB
  set F : ℕ → Ω → ENNReal := fun N ω => ENNReal.ofReal (∑ k ∈ Finset.range N, f k ω) with hF
  have hFmeas : ∀ N, Measurable (F N) := fun N =>
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun k _ => hf_meas k)
  have hFmono : Monotone F := by
    intro a b hab ω
    apply ENNReal.ofReal_le_ofReal
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hab)
      fun k _ _ => hf0 k ω
  have hint : ∀ N, ∫⁻ ω, F N ω ∂P ≤ ENNReal.ofReal K := by
    intro N
    have hnn : 0 ≤ᵐ[P] fun ω => ∑ k ∈ Finset.range N, f k ω :=
      Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun k _ => hf0 k ω
    have hinteg : Integrable (fun ω => ∑ k ∈ Finset.range N, f k ω) P := by
      refine integrable_finsetSum _ fun k _ => ?_
      refine Integrable.of_bound (C := B) (hf_meas k).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (hf0 k ω)]; exact hB k ω
    rw [← ofReal_integral_eq_lintegral_ofReal hinteg hnn]
    exact ENNReal.ofReal_le_ofReal (hmean N)
  have hsup : ∫⁻ ω, ⨆ N, F N ω ∂P ≠ ⊤ := by
    rw [lintegral_iSup hFmeas hFmono]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le hint)
  have hlt := ae_lt_top (Measurable.iSup hFmeas) hsup
  filter_upwards [hlt] with ω hω
  refine ⟨(⨆ N, F N ω).toReal, fun N => ?_⟩
  have h1 : F N ω ≤ ⨆ N, F N ω := le_iSup (fun N => F N ω) N
  have h2 : 0 ≤ ∑ k ∈ Finset.range N, f k ω := Finset.sum_nonneg fun k _ => hf0 k ω
  have := ENNReal.toReal_mono hω.ne h1
  simp only [hF, ENNReal.toReal_ofReal h2] at this
  exact this

end ChowYuIndependentBases
