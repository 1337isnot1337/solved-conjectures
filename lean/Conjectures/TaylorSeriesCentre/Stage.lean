import Conjectures.TaylorSeriesCentre.Moments
import Conjectures.TaylorSeriesCentre.Points

/-!
# Lemma 4: the norm of one stage after a change of the centre

The coefficients of `h_j ∘ φ_a` are close to `(ω / n) ∑ v_ε(ω (log n - s)) conj ξ_ε ^ n`, and the
logarithmic mean of the absolute values of these sums has a lower bound by Lemma 3.
-/

namespace TaylorSeriesCentre

open MeasureTheory ComplexConjugate Filter Topology
open scoped Real ENNReal

noncomputable section

/-- The function `G[ζ, v, s, ω]` of the text. -/
def stage (ζ : ℂ) (v : ℝ → ℂ) (s ω : ℝ) (z : ℂ) : ℂ :=
  ω * ∫ σ in s..s + 1 / ω, v (ω * (σ - s)) / (1 + Real.exp σ * (1 - z * conj ζ))

/-- The Taylor coefficients of `G[ζ, v, s, ω] ∘ φ_a`. -/
def scoeff (a ζ : ℂ) (v : ℝ → ℂ) (s ω : ℝ) (n : ℕ) : ℂ :=
  ω * ∫ σ in s..s + 1 / ω, v (ω * (σ - s)) * kcoeff a ζ (Real.exp (-σ)) n

variable {a ζ : ℂ}

lemma le_add_inv {s ω : ℝ} (hω : 0 < ω) : s ≤ s + 1 / ω := by linarith [one_div_pos.2 hω]

lemma continuousOn_kcoeff_exp (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) (n : ℕ) :
    Continuous fun σ : ℝ => kcoeff a ζ (Real.exp (-σ)) n :=
  (continuousOn_kcoeff ha hζ n).comp_continuous (by fun_prop) fun σ => (Real.exp_pos _).le

lemma exp_neg_le_one {s ω σ : ℝ} (hs : 0 ≤ s) (hω : 0 < ω) (h : σ ∈ Set.uIoc s (s + 1 / ω)) :
    Real.exp (-σ) ≤ 1 := by
  rw [Set.uIoc_of_le (le_add_inv hω)] at h
  exact Real.exp_le_one_iff.2 (by linarith [h.1])

lemma hasSum_scoeff (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) {v : ℝ → ℂ} (hv : Tame v) {s ω : ℝ}
    (hs : 0 ≤ s) (hω : 0 < ω) {z : ℂ} (hz : z ∈ disc) :
    HasSum (fun n => scoeff a ζ v s ω n * z ^ n) (stage ζ v s ω (mob a z)) := by
  obtain ⟨K, hK, h1, -⟩ := id hv
  have hvc := hv.continuous
  have hd : 0 < 1 - ‖a‖ := by have := mem_disc.1 ha; linarith
  have h : HasSum (fun n => ∫ σ in s..s + 1 / ω,
      v (ω * (σ - s)) * (kcoeff a ζ (Real.exp (-σ)) n * z ^ n))
      (∫ σ in s..s + 1 / ω, v (ω * (σ - s)) / (1 + Real.exp σ * (1 - mob a z * conj ζ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => K * (1 / (1 - ‖a‖) ^ 2 * ‖z‖ ^ n)) (fun n => ?_) (fun n => ?_) ?_ (by simp) ?_
    · have := continuousOn_kcoeff_exp ha hζ n
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · refine Eventually.of_forall fun σ hσ => ?_
      rw [norm_mul, norm_mul, norm_pow]
      have := norm_kcoeff_le ha hζ (Real.exp_pos _).le (exp_neg_le_one hs hω hσ) n
      have := h1 (ω * (σ - s))
      gcongr
    · exact Eventually.of_forall fun σ _ =>
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _).mul_left _
    · refine Eventually.of_forall fun σ hσ => ?_
      have := (hasSum_kcoeff ha hζ (Real.exp_pos _) (exp_neg_le_one hs hω hσ) (le_of_lt hz)).mul_left
        (v (ω * (σ - s)))
      rw [← Complex.ofReal_inv, ← Real.exp_neg, neg_neg, mul_one_div] at this
      exact this
  have h2 := h.mul_left (ω : ℂ)
  have e : (fun n => scoeff a ζ v s ω n * z ^ n) = fun n => (ω : ℂ) * ∫ σ in s..s + 1 / ω,
      v (ω * (σ - s)) * (kcoeff a ζ (Real.exp (-σ)) n * z ^ n) := by
    funext n
    rw [scoeff, mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1
    exact intervalIntegral.integral_congr fun σ _ => by ring
  rw [e]
  exact h2

lemma tc_stage {ι : Type*} (S : Finset ι) (ha : a ∈ disc) {ζ : ι → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1)
    {v : ι → ℝ → ℂ} (hv : ∀ i, Tame (v i)) {s ω : ℝ} (hs : 0 ≤ s) (hω : 0 < ω) (n : ℕ) :
    tc (fun z => ∑ i ∈ S, stage (ζ i) (v i) s ω (mob a z)) n =
      ∑ i ∈ S, scoeff a (ζ i) (v i) s ω n := by
  refine tc_eq_of_hasSum one_pos (a := fun n => ∑ i ∈ S, scoeff a (ζ i) (v i) s ω n)
    (fun z hz => ?_) n
  rw [← disc_eq] at hz
  simp_rw [Finset.sum_mul]
  exact hasSum_sum fun i _ => hasSum_scoeff ha (hζ i) (hv i) hs hω hz

/-- The coefficients of one term are close to the frozen exponentials. -/
lemma sum_scoeff_sub_le (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) {v : ℝ → ℂ} (hv : Tame v) {s : ℝ}
    (hs : 0 ≤ s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∀ N : ℕ,
      (N : ℝ) ≤ Real.exp (s + 1 / ω) →
      ∑ n ∈ Finset.range N, ‖scoeff a ζ v s ω (n + 1) -
        ω / (n + 1) * (v (frz ω s (n + 1)) * conj (mob (-a) ζ) ^ (n + 1))‖ ≤ C * ω := by
  obtain ⟨K, hK, h1, -⟩ := id hv
  have hvc := hv.continuous
  have hP := pois_pos ha hζ
  set P := pois a ζ with hPdef
  set ξ := mob (-a) ζ with hξ
  have hξn : ‖conj ξ‖ = 1 := by
    rw [Complex.norm_conj]; exact norm_mob_of_norm_one (neg_mem_disc ha) hζ
  obtain ⟨C1, hC1, k1⟩ := kernel_compare ha hζ
  obtain ⟨C2, hC2, k2⟩ := sum_freeze_le hP hv hs
  refine ⟨K * C1 + C2, by positivity, fun ω hω hω1 N hN => ?_⟩
  have hsS : s ≤ s + 1 / ω := le_add_inv hω
  set S := s + 1 / ω with hS
  have hkc := fun n => continuousOn_kcoeff_exp ha hζ n
  have hwc : ∀ n, Continuous fun σ => (weight P n σ : ℂ) := fun n =>
    Complex.continuous_ofReal.comp (continuous_weight hP n)
  set I1 : ℕ → ℂ := fun n => ω * ∫ σ in s..S, v (ω * (σ - s)) *
    (kcoeff a ζ (Real.exp (-σ)) n - weight P n σ * conj ξ ^ n)
  set I2 : ℕ → ℂ := fun n => ω * ∫ σ in s..S, v (ω * (σ - s)) * weight P n σ
  have hsplit : ∀ n, scoeff a ζ v s ω n = I1 n + I2 n * conj ξ ^ n := by
    intro n
    have := hkc n
    have := hwc n
    simp only [I1, I2]
    rw [scoeff, mul_assoc, ← intervalIntegral.integral_mul_const, ← mul_add,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    congr 1
    exact intervalIntegral.integral_congr fun σ _ => by ring
  have hI1 : ∑ n ∈ Finset.range N, ‖I1 (n + 1)‖ ≤ K * C1 * ω := by
    have g1 : ∀ n ∈ Finset.range N, ‖I1 (n + 1)‖ ≤ ω * ∫ σ in s..S,
        K * ‖kcoeff a ζ (Real.exp (-σ)) (n + 1) - weight P (n + 1) σ * conj ξ ^ (n + 1)‖ := by
      intro n _
      have := hkc (n + 1)
      have := hwc (n + 1)
      simp only [I1]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hω.le]
      refine mul_le_mul_of_nonneg_left ?_ hω.le
      refine intervalIntegral.norm_integral_le_of_norm_le hsS (Eventually.of_forall fun σ _ => ?_)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h1 _) (norm_nonneg _)
    refine (Finset.sum_le_sum g1).trans ?_
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun n _ => ?_]
    · have g2 : ∫ σ in s..S, ∑ n ∈ Finset.range N,
          K * ‖kcoeff a ζ (Real.exp (-σ)) (n + 1) - weight P (n + 1) σ * conj ξ ^ (n + 1)‖ ≤
          ∫ σ in s..S, K * C1 * Real.exp (-σ) := by
        refine intervalIntegral.integral_mono_on hsS ?_ ?_ fun σ hσ => ?_
        · refine (continuous_finsetSum _ fun n _ => ?_).intervalIntegrable _ _
          have := hkc (n + 1)
          have := hwc (n + 1)
          fun_prop
        · exact (by fun_prop : Continuous _).intervalIntegrable _ _
        · rw [← Finset.mul_sum, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hK
          have g3 := k1 (Real.exp (-σ)) (Real.exp_pos _)
            (Real.exp_le_one_iff.2 (by linarith [hσ.1])) (N + 1)
          rw [Finset.sum_range_succ'] at g3
          exact (le_add_of_nonneg_right (norm_nonneg _)).trans g3
      have g4 : ∫ σ in s..S, K * C1 * Real.exp (-σ) ≤ K * C1 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg
          (fun x => Real.exp x), integral_exp]
        refine mul_le_of_le_one_right (by positivity) ?_
        have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        linarith [Real.exp_pos (-S)]
      calc _ ≤ ω * (K * C1) := mul_le_mul_of_nonneg_left (g2.trans g4) hω.le
        _ = _ := by ring
    · have := hkc (n + 1)
      have := hwc (n + 1)
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  calc _ ≤ ∑ n ∈ Finset.range N, (‖I1 (n + 1)‖ +
        ‖I2 (n + 1) - ω / (n + 1) * v (frz ω s (n + 1))‖) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have e : scoeff a ζ v s ω (n + 1) -
            ω / (n + 1) * (v (frz ω s (n + 1)) * conj ξ ^ (n + 1)) =
            I1 (n + 1) + (I2 (n + 1) - ω / (n + 1) * v (frz ω s (n + 1))) * conj ξ ^ (n + 1) := by
          rw [hsplit]; ring
        rw [e]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        congr 1
        rw [norm_mul, norm_pow, hξn, one_pow, mul_one]
    _ ≤ K * C1 * ω + C2 * ω := by
        rw [Finset.sum_add_distrib]
        exact add_le_add hI1 (k2 ω hω hω1 N hN)
    _ = _ := by ring

/-- Extension of a Lipschitz function on `[0, 1]`. -/
def clamp (v : ℝ → ℂ) (t : ℝ) : ℂ := v (max 0 (min 1 t))

lemma clamp_mem (t : ℝ) : max 0 (min 1 t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma tame_clamp {v : ℝ → ℂ} {K : NNReal} (hv : LipschitzOnWith K v (Set.Icc 0 1)) :
    Tame (clamp v) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨max K M, le_max_of_le_left K.2, fun t => (hM _ (clamp_mem t)).trans (le_max_right _ _),
    fun t t' => ?_⟩
  have h1 := hv.dist_le_mul _ (clamp_mem t) _ (clamp_mem t')
  rw [dist_eq_norm, Real.dist_eq] at h1
  have h2 : |max 0 (min 1 t) - max 0 (min 1 t')| ≤ |t - t'| := by
    have g1 := abs_max_sub_max_le_max 0 (min 1 t) 0 (min 1 t')
    have g2 := abs_min_sub_min_le_max 1 t 1 t'
    simp only [sub_self, abs_zero] at g1 g2
    exact g1.trans (max_le (abs_nonneg _) (g2.trans (max_le (abs_nonneg _) le_rfl)))
  calc _ ≤ (K : ℝ) * |max 0 (min 1 t) - max 0 (min 1 t')| := h1
    _ ≤ _ := by gcongr; exact le_max_left _ _

lemma stage_clamp (ζ : ℂ) (v : ℝ → ℂ) (s : ℝ) {ω : ℝ} (hω : 0 < ω) (z : ℂ) :
    stage ζ (clamp v) s ω z = stage ζ v s ω z := by
  rw [stage, stage]
  congr 1
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [Set.uIcc_of_le (le_add_inv hω)] at hσ
  have h1 : 0 ≤ ω * (σ - s) := mul_nonneg hω.le (by linarith [hσ.1])
  have h2 : ω * (σ - s) ≤ 1 := by
    calc _ ≤ ω * (1 / ω) := by gcongr; linarith [hσ.2]
      _ = 1 := mul_one_div_cancel hω.ne'
  simp only [clamp, min_eq_right h2, max_eq_right h1]

lemma pair_cases {α : Type*} {x y z w : α} (h : ({x, y} : Multiset α) = {z, w}) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  rcases Multiset.cons_eq_cons.1 h with ⟨h1, h2⟩ | ⟨-, cs, h1, h2⟩
  · exact Or.inl ⟨h1, Multiset.singleton_inj.1 h2⟩
  · have hc : cs = 0 := by
      have := congrArg Multiset.card h1
      simpa using this
    subst hc
    exact Or.inr ⟨(Multiset.singleton_inj.1 h2).symm, Multiset.singleton_inj.1 h1⟩

/-- **Lemma 4.** Let `a` be a point of the disc for which the conclusion of Lemma 3 holds. Let
`v_ε` be Lipschitz functions on `[0, 1]` with `0.99 L ≤ |v_ε| ≤ 1.01 L` and `L ≥ 0.8 · 2^(-j/2)`.
Then the lower limit of the norm of `h_j ∘ φ_a` as `ω → 0+` is at least `0.55`. -/
theorem liminf_stage_ge {lam : ℕ → ℝ} {j : ℕ} (ha : a ∈ disc)
    (hres : ∀ ε₁ ε₂ ε₃ ε₄ : Fin j → Bool,
      mob (-a) (point lam j ε₁) * mob (-a) (point lam j ε₂) =
        mob (-a) (point lam j ε₃) * mob (-a) (point lam j ε₄) →
          ({ε₁, ε₂} : Multiset (Fin j → Bool)) = {ε₃, ε₄})
    {v : (Fin j → Bool) → ℝ → ℂ} {K : (Fin j → Bool) → NNReal}
    (hv : ∀ ε, LipschitzOnWith (K ε) (v ε) (Set.Icc 0 1)) {L : ℝ}
    (hL : 0.8 * (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ L)
    (h1 : ∀ ε, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0.99 * L ≤ ‖v ε t‖)
    (h2 : ∀ ε, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖v ε t‖ ≤ 1.01 * L) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal 0.55 ≤ liminf (fun ω : ℝ => taylorNorm
      (fun z => ∑ ε, stage (point lam j ε) (v ε) s ω (mob a z))) (𝓝[>] 0) := by
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hcv := fun ε => tame_clamp (hv ε)
  have hζ := norm_point lam j
  set η : (Fin j → Bool) → ℂ := fun ε => conj (mob (-a) (point lam j ε)) with hη
  have hηn : ∀ ε, ‖η ε‖ = 1 := fun ε => by
    simp only [hη]; rw [Complex.norm_conj]; exact norm_mob_of_norm_one (neg_mem_disc ha) (hζ ε)
  have hres' : ∀ i₁ i₂ i₃ i₄, η i₁ * η i₂ = η i₃ * η i₄ →
      (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃) := by
    intro i₁ i₂ i₃ i₄ h
    simp only [hη, ← map_mul] at h
    exact pair_cases (hres _ _ _ _ ((starRingEnd ℂ).injective h))
  have hcard : (Fintype.card (Fin j → Bool) : ℝ) = 2 ^ j := by simp
  have hV : 0.64 ≤ 2 ^ j * L ^ 2 := by
    have e : ((2 : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 * 2 ^ j = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 j,
        ← Real.rpow_add (by norm_num)]
      have : -(j : ℝ) / 2 * ((2 : ℕ) : ℝ) + j = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    calc (0.64 : ℝ) = 2 ^ j * (0.8 * (2 : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 := by
          rw [mul_pow]; linear_combination (-0.64 : ℝ) * e
      _ ≤ _ := by gcongr
  obtain ⟨C, hC, k1⟩ := sum_abs_ge hηn hres' hcv hV
    (fun t => by
      calc 0.9801 * (2 ^ j * L ^ 2) = ∑ _i : Fin j → Bool, (0.99 * L) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (by positivity) (h1 i _ (clamp_mem t)) 2)
    (fun t => by
      calc _ ≤ ∑ _i : Fin j → Bool, (1.01 * L) ^ 2 := Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (h2 i _ (clamp_mem t)) 2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring) s
  choose D hD k2 using fun ε => sum_scoeff_sub_le ha (hζ ε) (hcv ε) hs
  set M := C + ∑ ε, D ε with hM
  have hM0 : 0 ≤ M := add_nonneg hC (Finset.sum_nonneg fun ε _ => hD ε)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have hsmall : ∀ᶠ ω : ℝ in 𝓝[>] 0, M * ω < 0.0095 := by
    have : Tendsto (fun ω : ℝ => M * ω) (𝓝[>] 0) (𝓝 (M * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hsmall, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)] with ω hω2 hω hω1
  rw [Set.mem_Ioi] at hω
  rw [Set.mem_Iic] at hω1
  set N := ⌊Real.exp (s + 1 / ω)⌋₊ with hN
  have hN1 : (N : ℝ) ≤ Real.exp (s + 1 / ω) := Nat.floor_le (Real.exp_pos _).le
  have hN2 : 1 ≤ ω * (harmonic N : ℝ) := by
    have := log_le_harmonic_floor _ (Real.exp_pos (s + 1 / ω)).le
    rw [Real.log_exp] at this
    calc (1 : ℝ) ≤ ω * (s + 1 / ω) := by
          rw [mul_add, mul_one_div_cancel hω.ne']; linarith [mul_nonneg hω.le hs]
      _ ≤ _ := by gcongr
  have k3 := k1 ω hω hω1 N hN2
  have hc : ∀ n, tc (fun z => ∑ ε, stage (point lam j ε) (v ε) s ω (mob a z)) n =
      ∑ ε, scoeff a (point lam j ε) (clamp (v ε)) s ω n := by
    intro n
    rw [← tc_stage Finset.univ ha hζ hcv hs hω n]
    simp only [stage_clamp _ _ _ hω]
  have k4 : 0.55 ≤ ∑ n ∈ Finset.range N,
      ‖∑ ε, scoeff a (point lam j ε) (clamp (v ε)) s ω (n + 1)‖ := by
    have g1 : ∀ n : ℕ, ω / ((n : ℝ) + 1) * ‖∑ ε, clamp (v ε) (frz ω s (n + 1)) * η ε ^ (n + 1)‖ ≤
        ‖∑ ε, scoeff a (point lam j ε) (clamp (v ε)) s ω (n + 1)‖ +
        ∑ ε, ‖scoeff a (point lam j ε) (clamp (v ε)) s ω (n + 1) -
          ω / (n + 1) * (clamp (v ε) (frz ω s (n + 1)) * η ε ^ (n + 1))‖ := by
      intro n
      have e1 : ω / ((n : ℝ) + 1) * ‖∑ ε, clamp (v ε) (frz ω s (n + 1)) * η ε ^ (n + 1)‖ =
          ‖∑ ε, (ω : ℂ) / (n + 1) * (clamp (v ε) (frz ω s (n + 1)) * η ε ^ (n + 1))‖ := by
        rw [← Finset.mul_sum, norm_mul]
        congr 1
        have : (ω : ℂ) / (n + 1) = ((ω / ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [e1]
      have := norm_sub_norm_le
        (∑ ε, (ω : ℂ) / (n + 1) * (clamp (v ε) (frz ω s (n + 1)) * η ε ^ (n + 1)))
        (∑ ε, scoeff a (point lam j ε) (clamp (v ε)) s ω (n + 1))
      rw [norm_sub_rev, ← Finset.sum_sub_distrib] at this
      have := norm_sum_le Finset.univ fun ε => scoeff a (point lam j ε) (clamp (v ε)) s ω (n + 1) -
          ω / (n + 1) * (clamp (v ε) (frz ω s (n + 1)) * η ε ^ (n + 1))
      linarith
    have g2 := k3.trans (Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) => g1 n)
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range N)] at g2
    have g3 : ∑ ε, ∑ n ∈ Finset.range N, ‖scoeff a (point lam j ε) (clamp (v ε)) s ω (n + 1) -
          ω / (n + 1) * (clamp (v ε) (frz ω s (n + 1)) * η ε ^ (n + 1))‖ ≤ (∑ ε, D ε) * ω := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun ε _ => k2 ε ω hω hω1 N hN1
    have : M * ω = C * ω + (∑ ε, D ε) * ω := by rw [hM]; ring
    linarith
  calc ENNReal.ofReal 0.55 ≤ ENNReal.ofReal (∑ n ∈ Finset.range N,
        ‖∑ ε, scoeff a (point lam j ε) (clamp (v ε)) s ω (n + 1)‖) := ENNReal.ofReal_le_ofReal k4
    _ = ∑ n ∈ Finset.range N,
        ‖tc (fun z => ∑ ε, stage (point lam j ε) (v ε) s ω (mob a z)) (n + 1)‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
        simp only [hc, ofReal_norm]
    _ ≤ ∑' n, ‖tc (fun z => ∑ ε, stage (point lam j ε) (v ε) s ω (mob a z)) (n + 1)‖ₑ :=
        ENNReal.sum_le_tsum _
    _ ≤ ∑' n, ‖tc (fun z => ∑ ε, stage (point lam j ε) (v ε) s ω (mob a z)) n‖ₑ :=
        ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1)
          fun n => ‖tc (fun z => ∑ ε, stage (point lam j ε) (v ε) s ω (mob a z)) n‖ₑ

end

end TaylorSeriesCentre
