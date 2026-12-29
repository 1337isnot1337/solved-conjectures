import Conjectures.EffectiveSelfSimilarNormality.Smooth
import Conjectures.EffectiveSelfSimilarNormality.Discrepancy

/-!
# Joint discrepancy for several bases
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

variable {m : ℕ} {μ : Measure ℝ} {p r t : Fin m → ℝ}

/-- The hypothesis on a base `b`: some `log |r i| / log b` is irrational. -/
def Incommensurable (r : Fin m → ℝ) (b : ℕ) : Prop :=
  ∃ i, Irrational (Real.log |r i| / Real.log b)

/-- The hypothesis passes to the primitive root of the base. -/
lemma Incommensurable.lens {r : Fin m → ℝ} {B v : ℕ} (hv : 1 ≤ v) (h : Incommensurable r (B ^ v)) :
    ∃ i, Irrational (lens B r i) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun ⟨q, hq⟩ => hi ⟨-q / v, ?_⟩⟩
  have hv0 : (v : ℝ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
  push_cast
  rw [hq, Real.log_pow, PisotRajchmanNormality.lens, Real.logb, neg_neg, div_div, mul_comm]

/-- **The exponential sum proposition.** Among finitely many bases the observation base `b i₀ = B ^ v`
satisfies the hypothesis, and `f i₀` is of class `C^{1,α}` near the support. The other functions are
only assumed Lipschitz on the support. If `c₀` is small enough, then for almost every `x` with
`(f i₀)' x ≠ 0` there is a constant `C` such that for all large `N` and simultaneously for all
integer vectors `k` with `k i₀ ≠ 0`, whose other active bases are smaller than `b i₀`, and with
entries at most `Q ^ (1/2)`, the exponential sum is at most `C Q ^ (-σ/6)`. -/
theorem exponential_sum_bound (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {ι : Type*} [Fintype ι] (b : ι → ℕ) (i₀ : ι)
    {B v : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B) (hv : 1 ≤ v) (hb : b i₀ = B ^ v)
    (hr : Incommensurable r (b i₀)) {f : ι → ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hf : HolderC1 α (f i₀) μ.support)
    (hf' : ∀ i ≠ i₀, ∃ Λ : ℝ, ∀ x ∈ μ.support, ∀ y ∈ μ.support, |f i x - f i y| ≤ Λ * |x - y|) :
    ∃ c₁ > 0, ∀ c₀, 0 < c₀ → c₀ ≤ c₁ → ∀ᵐ x ∂μ, deriv (f i₀) x ≠ 0 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ N : ℕ in atTop, ∀ k : ι → ℤ, k i₀ ≠ 0 → (∀ i, i ≠ i₀ → k i ≠ 0 → b i < b i₀) →
        (∀ i, |(k i : ℝ)| ≤ (rate c₀ σ B (lens B r) N : ℝ) ^ (1 / 2 : ℝ)) →
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Icc 1 N,
            Complex.exp (2 * Real.pi * Complex.I * ∑ i, (k i : ℂ) * (b i : ℂ) ^ n * (f i x : ℂ))‖
          ≤ C * (rate c₀ σ B (lens B r) N : ℝ) ^ (-(σ / 6)) := by
  have hP := h.prob
  have hS : IsCompact μ.support := h.isCompact_support
  obtain ⟨F, Λ, hΛ, hF⟩ := exists_extend (f := f) (S := μ.support) fun i => by
    by_cases hi : i = i₀
    · subst hi; exact hf.lipschitz hα hS
    · exact hf' i hi
  obtain ⟨G, hG⟩ := hf.expansion hα hS
  rw [hb] at hr
  obtain ⟨c₁, hc₁, H⟩ := exists_sum_bound h hσ0 hσ1 hμ hB2 hB (hr.lens hv) b i₀ hv hb hΛ
    (g := deriv (f i₀)) hα (fun x hx z hz => by rw [hF _ _ hx, hF _ _ hz]; exact hG x hx z hz)
  refine ⟨c₁, hc₁, fun c₀ hc₀ hc => ?_⟩
  filter_upwards [H c₀ hc₀ hc, Measure.support_mem_ae (μ := μ)] with x hx hxs hd
  obtain ⟨C, hC0, hC⟩ := hx hd
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with N hN k h1 h2 h3
  refine le_trans (le_of_eq ?_) (hN k h1 h2 h3)
  unfold avg
  rw [Complex.real_smul]
  push_cast
  congr 2
  refine sum_congr rfl fun n _ => ?_
  unfold ex orbitPhase
  congr 1
  push_cast
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hF i x hxs]
  ring

/-- The conclusion for all nonzero integer vectors when every base satisfies the hypothesis. The
largest active base plays the role of the observation base. -/
theorem exists_joint_sum_bound (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {ι : Type*} [Fintype ι] {b B v : ι → ℕ}
    (hbi : Function.Injective b) (hB2 : ∀ i, 2 ≤ B i) (hB : ∀ i, NotPower (B i)) (hv : ∀ i, 1 ≤ v i)
    (hb : ∀ i, b i = B i ^ v i) (hr : ∀ i, Incommensurable r (b i)) {f : ι → ℝ → ℝ} {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (hf : ∀ i, HolderC1 (α i) (f i) μ.support)
    (hf' : ∀ i, ∀ᵐ x ∂μ, deriv (f i) x ≠ 0) :
    ∃ c₁ > 0, ∀ c₀, 0 < c₀ → c₀ ≤ c₁ → ∀ᵐ x ∂μ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ N : ℕ in atTop, ∀ k : ι → ℤ, k ≠ 0 →
        (∀ i, |(k i : ℝ)| ≤ ((⨅ j, rate c₀ σ (B j) (lens (B j) r) N : ℕ) : ℝ) ^ (1 / 2 : ℝ)) →
        ‖avg (fun n => ex (∑ i, (k i : ℝ) * ((b i : ℝ) ^ n * f i x))) N‖
          ≤ C * ((⨅ j, rate c₀ σ (B j) (lens (B j) r) N : ℕ) : ℝ) ^ (-(σ / 6)) := by
  classical
  have hS : IsCompact μ.support := h.isCompact_support
  have H := fun i₀ => exponential_sum_bound h hσ0 hσ1 hμ b i₀ (hB2 i₀) (hB i₀) (hv i₀) (hb i₀) (hr i₀)
    (hα i₀) (hf i₀) fun i _ => (hf i).lipschitz (hα i) hS
  choose c hc H using H
  obtain ⟨c₁, hc₁, hle⟩ : ∃ c₁ > 0, ∀ i, c₁ ≤ c i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i => hι.elim i⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min c
      exact ⟨c j, hc j, hj⟩
  refine ⟨c₁, hc₁, fun c₀ hc₀ hcc => ?_⟩
  filter_upwards [ae_all_iff.2 fun i₀ => H i₀ c₀ hc₀ (hcc.trans (hle i₀)), ae_all_iff.2 hf'] with x hx hd
  choose C hC0 hC using fun i₀ => hx i₀ (hd i₀)
  refine ⟨∑ i, C i, sum_nonneg fun i _ => hC0 i, ?_⟩
  filter_upwards [eventually_all.2 hC, eventually_all.2 fun i =>
    (tendsto_rate hc₀ σ (B i) (lens (B i) r)).eventually_ge_atTop 1] with N hN hQ k hk hkQ
  -- the largest active base
  have hne : (univ.filter fun i => k i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  obtain ⟨i₀, hi₀, hmax⟩ := exists_max_image _ b hne
  have hi₀' := (mem_filter.1 hi₀).2
  have : Nonempty ι := ⟨i₀⟩
  set Q := ⨅ j, rate c₀ σ (B j) (lens (B j) r) N with hQdef
  have hQ1 : 1 ≤ Q := le_ciInf hQ
  have hQ1' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hQle : (Q : ℝ) ≤ rate c₀ σ (B i₀) (lens (B i₀) r) N := by
    exact_mod_cast ciInf_le' _ i₀
  have h1 := hN i₀ k hi₀' (fun i hi hki => lt_of_le_of_ne (hmax i (mem_filter.2 ⟨mem_univ _, hki⟩))
    fun e => hi (hbi e)) fun i => (hkQ i).trans (by gcongr)
  have h2 : ‖avg (fun n => ex (∑ i, (k i : ℝ) * ((b i : ℝ) ^ n * f i x))) N‖
      ≤ C i₀ * (rate c₀ σ (B i₀) (lens (B i₀) r) N : ℝ) ^ (-(σ / 6)) := by
    refine le_trans (le_of_eq ?_) h1
    unfold avg
    rw [Complex.real_smul]
    push_cast
    congr 2
    refine sum_congr rfl fun n _ => ?_
    unfold ex
    congr 1
    push_cast
    simp only [mul_assoc, mul_comm, mul_left_comm]
  refine h2.trans (mul_le_mul (single_le_sum (fun i _ => hC0 i) (mem_univ i₀)) ?_ (by positivity)
    (sum_nonneg fun i _ => hC0 i))
  exact Real.rpow_le_rpow_of_nonpos (by linarith) hQle (by linarith)

/-- Logarithmic powers are smaller than small powers. -/
lemma tendsto_log_pow (d : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (6 * (1 + Real.log x)) ^ d ≤ x ^ s := by
  have hs' : 0 < s / (d + 1) := by positivity
  have h1 := (isLittleO_log_rpow_atTop hs').bound (show (0 : ℝ) < 1 / 12 by norm_num)
  have h2 := (tendsto_rpow_atTop hs').eventually_ge_atTop 12
  filter_upwards [h1, h2, eventually_ge_atTop 1] with x h1 h2 hx
  have hl := Real.log_nonneg hx
  have hx0 : (0 : ℝ) < x := by linarith
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at h1
  have h3 : 6 * (1 + Real.log x) ≤ x ^ (s / (d + 1)) := by linarith
  calc _ ≤ (x ^ (s / (d + 1))) ^ d := by gcongr
    _ = x ^ (s / (d + 1) * d) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    _ ≤ x ^ s := by
        refine Real.rpow_le_rpow_of_exponent_le hx ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

/-- **The joint discrepancy bound (2).** The bases `b i = B i ^ v i` are distinct and each satisfies
the hypothesis. The functions `f i` are of class `C^{1,α i}` near the support, with derivative nonzero
almost everywhere. Then for almost every `x` the discrepancy of the points
`(b i ^ n * f i x)_i` modulo one is `O(Q(N) ^ (-σ/8))`, with `Q(N)` the least of the rates of the
bases. -/
theorem joint_discrepancy (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {ι : Type*} [Fintype ι] [Nonempty ι]
    {b B v : ι → ℕ} (hbi : Function.Injective b) (hB2 : ∀ i, 2 ≤ B i) (hB : ∀ i, NotPower (B i))
    (hv : ∀ i, 1 ≤ v i) (hb : ∀ i, b i = B i ^ v i) (hr : ∀ i, Incommensurable r (b i))
    {f : ι → ℝ → ℝ} {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hf : ∀ i, HolderC1 (α i) (f i) μ.support)
    (hf' : ∀ i, ∀ᵐ x ∂μ, deriv (f i) x ≠ 0) :
    ∃ c₁ > 0, ∀ c₀, 0 < c₀ → c₀ ≤ c₁ → ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      disc (fun n i => (b i : ℝ) ^ n * f i x) N
        ≤ C * ((⨅ j, rate c₀ σ (B j) (lens (B j) r) N : ℕ) : ℝ) ^ (-(σ / 8)) := by
  obtain ⟨c₁, hc₁, H⟩ := exists_joint_sum_bound h hσ0 hσ1 hμ hbi hB2 hB hv hb hr hα hf hf'
  refine ⟨c₁, hc₁, fun c₀ hc₀ hc => ?_⟩
  filter_upwards [H c₀ hc₀ hc] with x ⟨C, hC0, hC⟩
  set d := Fintype.card ι
  have hQt : Tendsto (fun N => ⨅ j, rate c₀ σ (B j) (lens (B j) r) N) atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [eventually_all.2 fun i =>
      (tendsto_rate hc₀ σ (B i) (lens (B i) r)).eventually_ge_atTop K] with N hN using le_ciInf hN
  refine ⟨2 ^ d * (d * 4 ^ d * 6 + C), ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1, hQt.eventually_ge_atTop 64,
    (tendsto_natCast_atTop_atTop.comp hQt).eventually
      (tendsto_log_pow d (show 0 < σ / 24 by positivity))] with N hC hN hQ64 hlog
  set Q := ⨅ j, rate c₀ σ (B j) (lens (B j) r) N
  simp only [Function.comp] at hlog
  have hQ : (64 : ℝ) ≤ Q := by exact_mod_cast hQ64
  have hQ0 : (0 : ℝ) < Q := by linarith
  have h8 : (8 : ℝ) ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := by
    calc (8 : ℝ) = 64 ^ (1 / 2 : ℝ) := by
          rw [show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ _ := by gcongr
  set H := ⌊(Q : ℝ) ^ (1 / 2 : ℝ)⌋₊
  have hH8 : 8 ≤ H := Nat.le_floor (by exact_mod_cast h8)
  have hHQ : (H : ℝ) ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
  have hH2 : (Q : ℝ) ^ (1 / 2 : ℝ) / 8 ≤ H := by
    have := Nat.lt_floor_add_one ((Q : ℝ) ^ (1 / 2 : ℝ))
    change _ < (H : ℝ) + 1 at this
    linarith
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have h1 := disc_le_of_sums (y := fun n i => (b i : ℝ) ^ n * f i x) hN hH8
    (ε := C * (Q : ℝ) ^ (-(σ / 6))) (by positivity) fun k hk hkH => hC k hk fun i => by
      refine le_trans ?_ hHQ
      rw [← Int.cast_abs]; exact_mod_cast (hkH i).le
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_left (a := (2 : ℝ) ^ d) ?_ (by positivity)).trans
    (le_of_eq (mul_assoc _ _ _).symm)
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc (d * 4 ^ d : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : (H : ℝ) ^ (-(1 / 3) : ℝ) ≤ 2 * (Q : ℝ) ^ (-(σ / 8)) := by
      calc _ ≤ ((Q : ℝ) ^ (1 / 2 : ℝ) / 8) ^ (-(1 / 3) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hH2 (by norm_num)
        _ = 2 * (Q : ℝ) ^ (-(1 / 6) : ℝ) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hQ0.le,
              show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num [Real.rpow_neg_one]
            ring
        _ ≤ _ := by
            gcongr 2 * ?_
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  · have h3 : Real.log H ≤ Real.log Q := by
      refine Real.log_le_log hH0 (hHQ.trans ?_)
      exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    have h4 : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
    calc _ ≤ C * (Q : ℝ) ^ (-(σ / 6)) * (Q : ℝ) ^ (σ / 24) := by
          gcongr
          refine le_trans ?_ hlog
          gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hQ0]; congr 2; ring

end EffectiveSelfSimilarNormality
