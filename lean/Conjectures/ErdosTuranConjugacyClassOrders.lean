import Conjectures.ErdosTuranConjugacyClassOrders.Limit
import Conjectures.ErdosTuranConjugacyClassOrders.TheoremA

/-!
# The first missing prime power in a random conjugacy class

Choose a conjugacy class of `S_n` uniformly and let `M` be the common order of its elements. With
`b = π / √6`, `L = log n` and `t = b / √n` (`scale n`), put

* `B_n(x) = (2 b √n / L) (1 + (5 log L - x) / L)` (`lowerThreshold n x`),
* `C_n(y) = (L - 2 log L + y) / (2 t)` (`upperThreshold n y`).

Main results, none of which has an unproved hypothesis:

* `covered_limit`: the proportion of classes whose order is divisible by every prime power at most
  `B_n(x)` tends to `exp (-8 √π e^{-x/2})`. This answers a question of Erdős and Turán.
  `covered_rate` has the error `O_x((log L)^2 / L)`, `covered_partitions_limit` is the same limit for
  uniform partitions of `n`, and `limitLaw_distribution` says that the limit is a continuous
  strictly increasing distribution function.
* `order_total_variation` (Theorem A): the law of `M` is within `O(log L / L)` in total variation of
  the law of `∏ p ^ V_p` with independent exponents, `P(V_p < r) = D(t p^r)` for `r ≥ 1`, where
  `D(z) = ∏_{j ≥ 1} (1 - e^{-jz})`. Such exponents exist by `exists_exponentModel`,
  and `exponents_total_variation` is the same bound for the vector of all prime exponents.
* `pair_poisson` (Theorem B): the number of missing prime powers at most `B_n(x)` and the number of
  dividing prime powers at least `C_n(y)` are jointly within `O_{x,y}((log L)^2 / L)` of independent
  Poisson variables of means `8 √π e^{-x/2}` and `(2 / b) e^{-y/2}`. Either count may be
  restricted to primes. `both_vanish_iff` describes the event that both counts are zero.
* `bands_poisson` and `bands_tendsto` (Theorem B, bands): the same for the counts in finitely many
  disjoint bands and the two tails.
* `primeCountingRemainder`: `π(u) = ∫_2^u ds / log s + O(u / (log u)^3)`, the form of the prime
  number theorem that Theorem B uses.
-/

namespace ErdosTuranConjugacyClassOrders

open Real Filter Topology MeasureTheory ProbabilityTheory

/-- **Joint law of the two extremes.** For fixed real `x` and `y`, the proportion of conjugacy
classes of `S_n` whose least missing prime power exceeds `B_n(x)` and whose order is divisible by
no prime power that is at least `C_n(y)` is within `C (log log n)^2 / log n` of
`exp (-λ(x)) exp (-ν(y))`. -/
theorem extremes_rate (x y : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    |orderProb n {m | lowerThreshold n x < (sInf {q : ℕ | IsPrimePow q ∧ ¬ q ∣ m} : ℕ) ∧
        ∀ q : ℕ, IsPrimePow q → q ∣ m → (q : ℝ) < upperThreshold n y} -
      limitLaw x * exp (-(2 / bc * exp (-y / 2)))| ≤ C * (log (log n) ^ 2 / log n) := by
  obtain ⟨C, hC, h⟩ := pair_poisson (Or.inl rfl) (Or.inl rfl) x y
  refine ⟨C, hC, fun n hn => ?_⟩
  have h1 := h n hn {(0, 0)}
  have e : ((poissonMeasure (lowMean x).toNNReal).prod
      (poissonMeasure (highMean y).toNNReal)).real {((0 : ℕ), (0 : ℕ))} =
      limitLaw x * exp (-(2 / bc * exp (-y / 2))) := by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, poissonMeasure_real_singleton,
      poissonMeasure_real_singleton, Real.coe_toNNReal _ (lowMean_pos x).le,
      Real.coe_toNNReal _ (highMean_pos y).le]
    simp [limitLaw, lowMean, highMean]
  rw [e, ← orderProb_ne_zero] at h1
  rw [← orderProb_ne_zero]
  convert h1 using 4
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  exact and_congr_right fun hm => (both_vanish_iff n x y hm).symm

/-- The two extremes are asymptotically independent, with limit `exp (-λ(x)) exp (-ν(y))`. -/
theorem extremes_limit (x y : ℝ) :
    Tendsto (fun n : ℕ => orderProb n
      {m | lowerThreshold n x < (sInf {q : ℕ | IsPrimePow q ∧ ¬ q ∣ m} : ℕ) ∧
        ∀ q : ℕ, IsPrimePow q → q ∣ m → (q : ℝ) < upperThreshold n y}) atTop
      (𝓝 (exp (-(8 * √π * exp (-x / 2))) * exp (-(2 / bc * exp (-y / 2))))) := by
  obtain ⟨C, -, h⟩ := extremes_rate x y
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun n =>
    norm_nonneg _) ?_ (by simpa using tendsto_rateB.const_mul C))
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact h n hn

section moments

lemma hasSum_geom_moments {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasSum (fun j : ℕ => q ^ j * (1 - q) * (j : ℝ)) (q / (1 - q)) ∧
      HasSum (fun j : ℕ => q ^ j * (1 - q) * (j : ℝ) ^ 2) (q * (1 + q) / (1 - q) ^ 2) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos h0]
  have h2 : 1 - q ≠ 0 := by linarith
  have a := hasSum_coe_mul_geometric_of_norm_lt_one hq
  have b := hasSum_choose_mul_geometric_of_norm_lt_one 2 hq
  have c := hasSum_geometric_of_norm_lt_one hq
  constructor
  · convert a.mul_left (1 - q) using 1
    · funext j; ring
    · field_simp
  · convert (b.mul_left (2 * (1 - q))).sub ((a.mul_left (3 * (1 - q))).add
      (c.mul_left (2 * (1 - q)))) using 1
    · funext j; rw [Nat.cast_choose_two]; push_cast; ring
    · field_simp; ring

variable {t : ℝ} (ht : 0 < t)
include ht

/-- `G_k` is square integrable, with mean `e^{-tk} / (1 - e^{-tk})` and variance
`e^{-tk} / (1 - e^{-tk})^2`. -/
lemma model_moments {k : ℕ} (hk : k ≠ 0) :
    MemLp (fun ω : ℕ → ℕ => (ω k : ℝ)) 2 (model t) ∧
      ∫ ω, (ω k : ℝ) ∂(model t) = exp (-(t * k)) / (1 - exp (-(t * k))) ∧
      variance (fun ω : ℕ → ℕ => (ω k : ℝ)) (model t) =
        exp (-(t * k)) / (1 - exp (-(t * k))) ^ 2 := by
  obtain ⟨h0, h1⟩ := exp_mem ht hk
  set q := exp (-(t * k)) with hq
  have hp := succProb_ne_zero ht k
  have hv := coe_succProb ht hk
  obtain ⟨s1, s2⟩ := hasSum_geom_moments h0 h1
  have hmap : (model t).map (fun ω : ℕ → ℕ => ω k) = geometricMeasure (succProb t k) :=
    Measure.infinitePi_map_eval (fun k => geometricMeasure (succProb t k)) k
  have hmeas : Measurable fun ω : ℕ → ℕ => ω k := measurable_pi_apply k
  have hint2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) (geometricMeasure (succProb t k)) := by
    rw [integrable_geometricMeasure_iff hp, hv]
    refine s2.summable.congr fun j => ?_
    rw [Real.norm_of_nonneg (by positivity), sub_sub_cancel]
  have e1 : ∫ ω, (ω k : ℝ) ∂(model t) = q / (1 - q) := by
    rw [← integral_map (φ := fun ω : ℕ → ℕ => ω k) (f := fun j : ℕ => (j : ℝ))
      hmeas.aemeasurable (by fun_prop), hmap, integral_geometricMeasure hp, hv, sub_sub_cancel]
    exact s1.tsum_eq
  have e2 : ∫ ω, (ω k : ℝ) ^ 2 ∂(model t) = q * (1 + q) / (1 - q) ^ 2 := by
    rw [← integral_map (φ := fun ω : ℕ → ℕ => ω k) (f := fun j : ℕ => (j : ℝ) ^ 2)
      hmeas.aemeasurable (by fun_prop), hmap, integral_geometricMeasure hp, hv, sub_sub_cancel]
    exact s2.tsum_eq
  have hL : MemLp (fun ω : ℕ → ℕ => (ω k : ℝ)) 2 (model t) := by
    have hm : Measurable fun ω : ℕ → ℕ => (ω k : ℝ) :=
      (Measurable.of_discrete (f := fun j : ℕ => (j : ℝ))).comp hmeas
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    rw [← hmap] at hint2
    exact hint2.comp_measurable hmeas
  refine ⟨hL, e1, ?_⟩
  rw [variance_eq_sub hL, e1]
  change ∫ ω, (ω k : ℝ) ^ 2 ∂(model t) - _ = _
  have : 1 - q ≠ 0 := by linarith
  rw [e2]; field_simp; ring

/-- `meanS t I` is the expectation of `∑_{k ∈ I} k G_k`. -/
theorem integral_wsum {I : Finset ℕ} (h0 : 0 ∉ I) :
    ∫ ω, (wsum I ω : ℝ) ∂(model t) = meanS t I := by
  have hne : ∀ k ∈ I, k ≠ 0 := fun k hk h => h0 (h ▸ hk)
  simp only [wsum, Nat.cast_sum, Nat.cast_mul]
  rw [integral_finsetSum _ fun k hk =>
    ((model_moments ht (hne k hk)).1.integrable one_le_two).const_mul _]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_const_mul, (model_moments ht (hne k hk)).2.1]

/-- `varW t k` is the variance of `k G_k`. -/
theorem variance_mul {k : ℕ} (hk : k ≠ 0) :
    variance (fun ω : ℕ → ℕ => (k : ℝ) * ω k) (model t) = varW t k := by
  rw [variance_const_mul, (model_moments ht hk).2.2, varW]

/-- `varS t I` is the variance of `∑_{k ∈ I} k G_k`. -/
theorem variance_wsum {I : Finset ℕ} (h0 : 0 ∉ I) :
    variance (fun ω => (wsum I ω : ℝ)) (model t) = varS t I := by
  have hne : ∀ k ∈ I, k ≠ 0 := fun k hk h => h0 (h ▸ hk)
  have e : (fun ω => (wsum I ω : ℝ)) = ∑ k ∈ I, fun ω : ℕ → ℕ => (k : ℝ) * ω k := by
    funext ω; simp [wsum]
  rw [e, IndepFun.variance_sum (fun k hk => (model_moments ht (hne k hk)).1.const_mul _)]
  · exact Finset.sum_congr rfl fun k hk => variance_mul ht (hne k hk)
  · intro i _ j _ hij
    exact ((model_iIndepFun t).indepFun hij).comp
      (φ := fun a : ℕ => (i : ℝ) * a) (ψ := fun a : ℕ => (j : ℝ) * a) (by fun_prop) (by fun_prop)

end moments

end ErdosTuranConjugacyClassOrders
