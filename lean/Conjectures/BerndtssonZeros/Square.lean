import Conjectures.BerndtssonZeros.Local
import Mathlib.Algebra.Order.Chebyshev

/-!
# The square-summable theorem

Theorem 2: the dyadic parts of the integral (1) are square summable when `∫ t² r⁻³ dr` converges.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal

namespace BerndtssonZeros

variable {n : ℕ} {K K' : Set (Fin n → ℝ)} {u : (Fin n → ℂ) → EReal} {μ : Measure (Fin n → ℂ)}
  {t : ℝ → ℝ}

/-- The dyadic form of the integral condition. -/
lemma summable_dyadic (hpos : ∀ r, 1 ≤ r → 0 < t r) (hmono : MonotoneOn t (Ici 1))
    (hint : IntegrableOn (fun r => t r ^ 2 / r ^ 3) (Ici 1)) :
    Summable fun k : ℕ => (t (2 ^ k) / 2 ^ k) ^ 2 := by
  have hk1 : ∀ k : ℕ, (1:ℝ) ≤ 2 ^ k := fun k => one_le_pow₀ one_le_two
  refine summable_of_sum_range_le (c := 8 * ∫ r in Ici (1:ℝ), t r ^ 2 / r ^ 3)
    (fun _ => sq_nonneg _) fun N => ?_
  have hsub : ∀ k : ℕ, Ico ((2:ℝ) ^ k) (2 ^ (k + 1)) ⊆ Ici 1 := fun k r hr => (hk1 k).trans hr.1
  have step : ∀ k : ℕ, (t (2 ^ k) / 2 ^ k) ^ 2 ≤
      8 * ∫ r in Ico ((2:ℝ) ^ k) (2 ^ (k + 1)), t r ^ 2 / r ^ 3 := fun k => by
    have h0 : (0:ℝ) < 2 ^ k := by positivity
    have : ∫ _ in Ico ((2:ℝ) ^ k) (2 ^ (k + 1)), t (2 ^ k) ^ 2 / (2 ^ (k + 1)) ^ 3 ≤
        ∫ r in Ico ((2:ℝ) ^ k) (2 ^ (k + 1)), t r ^ 2 / r ^ 3 := by
      refine setIntegral_mono_on (integrableOn_const measure_Ico_lt_top.ne)
        (hint.mono_set (hsub k)) measurableSet_Ico fun r hr => ?_
      have hr0 : 0 < r := h0.trans_le hr.1
      have := hmono (hk1 k) (hsub k hr) hr.1
      have := (hpos _ (hk1 k)).le
      have := hr.2.le
      gcongr
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (by rw [pow_succ]; linarith)] at this
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 8))
    rw [pow_succ]; field_simp; ring
  calc _ ≤ ∑ k ∈ Finset.range N, 8 * ∫ r in Ico ((2:ℝ) ^ k) (2 ^ (k + 1)), t r ^ 2 / r ^ 3 :=
        Finset.sum_le_sum fun k _ => step k
    _ = 8 * ∫ r in ⋃ k ∈ Finset.range N, Ico ((2:ℝ) ^ k) (2 ^ (k + 1)), t r ^ 2 / r ^ 3 := by
        rw [← Finset.mul_sum, integral_biUnion_finset _ (fun _ _ => measurableSet_Ico) ?_
          fun k _ => hint.mono_set (hsub k)]
        have h2 : Monotone fun k : ℕ => (2:ℝ) ^ k := (pow_right_strictMono₀ one_lt_two).monotone
        intro i _ j _ hij
        refine Set.disjoint_left.2 fun r hi hj => ?_
        rcases lt_or_gt_of_ne hij with h | h
        · exact absurd (hi.2.trans_le ((h2 h).trans hj.1)) (lt_irrefl _)
        · exact absurd (hj.2.trans_le ((h2 h).trans hi.1)) (lt_irrefl _)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint ?_ ?_) (by norm_num)
        · exact (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun r hr => by
            have := zero_le_one.trans (mem_Ici.1 hr)
            change (0:ℝ) ≤ t r ^ 2 / r ^ 3
            positivity)
        · exact (iUnion₂_subset fun k _ => hsub k).eventuallyLE

/-- A finite number of rays suffices for the shells. -/
lemma exists_rays (hK : IsOpenConvexCone K) (hu : ClassP K u) (hK' : WellInside K' K) :
    ∃ (J : Type) (_ : Fintype J) (x : J → Fin n → ℝ) (ρ C : J → ℝ)
      (l : J → (Fin n → ℝ) →L[ℝ] ℝ), (∀ j, Loc K u (x j) (ρ j) (C j) (l j) ∧ ρ j ≤ 1) ∧
      ∀ v ∈ K', 1 ≤ euc v → euc v ≤ 2 → ∃ j, dist v ((3/2 : ℝ) • x j) ≤ ρ j / 4 := by
  classical
  obtain ⟨C, hC, hg⟩ := hu.growth_re hK
  have loc : ∀ p ∈ K, p ≠ 0 → ∃ ρ > 0, ρ ≤ 1 ∧ ∃ l, Loc K u ((2/3 : ℝ) • p) ρ C l := by
    intro p hp hp0
    have hx : (2/3 : ℝ) • p ∈ K := hK.smul_mem _ (by norm_num) _ hp
    have hx0 : (2/3 : ℝ) • p ≠ 0 := smul_ne_zero (by norm_num) hp0
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hK.isOpen _ hx
    have h0 := norm_pos_iff.2 hx0
    obtain ⟨l, l1, l2⟩ := exists_lam hx0
    set ρ := min 1 (min (r / 16) (‖(2/3 : ℝ) • p‖ / 16))
    have a1 : ρ ≤ r / 16 := (min_le_right _ _).trans (min_le_left _ _)
    have a2 : ρ ≤ ‖(2/3 : ℝ) • p‖ / 16 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ρ, by positivity, min_le_left _ _, l, hK, hu, by positivity, by linarith, ?_, l1, l2,
      hC, hg⟩
    exact (closedBall_subset_ball (by linarith)).trans hb
  set S := closure K' ∩ {v | 1 ≤ euc v ∧ euc v ≤ 2} with hS
  have hSc : IsCompact S := by
    have c := continuous_euc (n := n)
    have cl : IsClosed {v : Fin n → ℝ | 1 ≤ euc v ∧ euc v ≤ 2} :=
      (isClosed_le continuous_const c).inter (isClosed_le c continuous_const)
    refine (isCompact_closedBall (0 : Fin n → ℝ) 2).of_isClosed_subset (isClosed_closure.inter cl)
      fun v hv => ?_
    exact mem_closedBall_zero_iff.2 ((norm_le_euc v).trans hv.2.2)
  have hS0 : ∀ p ∈ S, p ∈ K ∧ p ≠ 0 := fun p hp => by
    have : p ≠ 0 := fun h => by
      have := hp.2.1; rw [h] at this; simp [euc] at this; linarith
    exact ⟨hK'.closure_subset ⟨hp.1, this⟩, this⟩
  choose! ρ hρ hρ1 l hl using loc
  obtain ⟨s, hs⟩ := hSc.elim_nhds_subcover' (fun p _ => ball p (ρ p / 4)) fun p hp =>
    ball_mem_nhds _ (by have := hρ p (hS0 p hp).1 (hS0 p hp).2; positivity)
  refine ⟨s, inferInstance, fun j => (2/3 : ℝ) • (j : S), fun j => ρ (j : S), fun _ => C,
    fun j => l (j : S), fun j => ?_, fun v hv h1 h2 => ?_⟩
  · obtain ⟨a, b⟩ := hS0 _ (j : S).2
    exact ⟨hl _ a b, hρ1 _ a b⟩
  · obtain ⟨p, hp, hd⟩ := mem_iUnion₂.1 (hs ⟨subset_closure hv, h1, h2⟩)
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [smul_smul]; norm_num
    exact (mem_ball.1 hd).le

lemma measurableSet_shell (hK' : IsOpen K') (hmono : MonotoneOn t (Ici 1)) (k : ℕ) :
    MeasurableSet {z : Fin n → ℂ | reV z ∈ K' ∧ 2 ^ k ≤ euc (reV z) ∧ euc (reV z) < 2 ^ (k + 1) ∧
      euc (imV z) < t (euc (reV z))} := by
  have m1 : Measurable fun z : Fin n → ℂ => euc (reV z) :=
    (continuous_euc.comp continuous_reV).measurable
  have m2 : Measurable fun z : Fin n → ℂ => euc (imV z) :=
    (continuous_euc.comp continuous_imV).measurable
  have m3 : Measurable fun r => t (max 1 r) := Monotone.measurable fun a b hab =>
    hmono (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (le_max_left _ _)) (max_le_max_left _ hab)
  have e : {z : Fin n → ℂ | reV z ∈ K' ∧ 2 ^ k ≤ euc (reV z) ∧ euc (reV z) < 2 ^ (k + 1) ∧
      euc (imV z) < t (euc (reV z))} = {z : Fin n → ℂ | reV z ∈ K' ∧ 2 ^ k ≤ euc (reV z) ∧
        euc (reV z) < 2 ^ (k + 1) ∧ euc (imV z) < t (max 1 (euc (reV z)))} := by
    ext z
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    rw [max_eq_right ((one_le_pow₀ one_le_two).trans h)]
  rw [e]
  exact (hK'.preimage continuous_reV).measurableSet.inter ((measurableSet_le measurable_const m1).inter
    ((measurableSet_lt m1 measurable_const).inter (measurableSet_lt m2 (m3.comp m1))))

/-- **Theorem 2.** Let `t` be positive, nondecreasing and doubling on `[1, ∞)` with
`∫₁^∞ t(r)² r⁻³ dr < ∞`. Then the dyadic parts `s_k` of the integral (1) satisfy `∑ s_k² < ∞`. -/
theorem shell_sq_summable (hK : IsOpenConvexCone K) (hK' : WellInside K' K) (hu : ClassP K u)
    (hμ : IsRieszMeasure u (Tube K) μ) (hpos : ∀ r, 1 ≤ r → 0 < t r) (hmono : MonotoneOn t (Ici 1))
    (hdbl : ∃ D : ℝ, ∀ r, 1 ≤ r → t (2 * r) ≤ D * t r)
    (hint : IntegrableOn (fun r => t r ^ 2 / r ^ 3) (Ici 1)) :
    ∑' k, shell μ K' t k ^ 2 < ⊤ := by
  classical
  obtain ⟨D, hD⟩ := hdbl
  have hk1 : ∀ k : ℕ, (1:ℝ) ≤ 2 ^ k := fun k => one_le_pow₀ one_le_two
  have hD0 : 0 < D := by
    have := hD 1 le_rfl; have h1 := hpos (2 * 1) (by norm_num); have h2 := hpos 1 le_rfl
    by_contra h'; push Not at h'; nlinarith
  obtain ⟨J, _, x, ρ, C, l, hloc, hcov⟩ := exists_rays hK hu hK'
  set τ : ℕ → ℝ := fun k => 8 * D * (t (2 ^ k) / 2 ^ k) with hτ
  have τ0 : ∀ k, 0 < τ k := fun k => by have := hpos _ (hk1 k); positivity
  have hτm : ∀ k, 2 ^ k * τ k = 8 * D * t (2 ^ k) := fun k => by simp only [hτ]; field_simp
  have hmono' : ∀ k, τ 0 ≤ 2 ^ k * τ k := fun k => by
    rw [hτm]; simp only [hτ, pow_zero, div_one]
    gcongr
    exact hmono (mem_Ici.2 le_rfl) (hk1 k) (hk1 k)
  have hsum : Summable fun k => τ k ^ 2 := by
    simp only [hτ, mul_pow _ (_ / _)]
    exact (summable_dyadic hpos hmono hint).mul_left _
  have hq := fun j => (hloc j).1.square (hloc j).2 hμ τ0 hmono' hsum
  set R : ℝ := (8 * D) ^ (n - 1) with hR
  have q0 : ∀ j k, 0 ≤ qq μ (x j) (ρ j) τ k := fun j k => by
    have := τ0 k; unfold qq; positivity
  have bound : ∀ k, shell μ K' t k ≤ ENNReal.ofReal (R * ∑ j, qq μ (x j) (ρ j) τ k) := by
    intro k
    have h0 : (0:ℝ) < 2 ^ k := by positivity
    have ht := hpos _ (hk1 k)
    set B := ⋃ j, box (x j) (ρ j) k (2 ^ k * τ k / 8) with hB
    set w : ℝ := ((2 ^ k) ^ n * t (2 ^ k) ^ (n - 1))⁻¹ with hw
    have hfin : ∀ j, μ (box (x j) (ρ j) k (2 ^ k * τ k / 8)) < ⊤ := fun j => by
      have hc : IsCompact (box (x j) (ρ j) k (2 ^ k * τ k / 8)) := by
        have c1 := continuous_reV (n := n); have c2 := continuous_imV (n := n)
        have a1 : IsClosed {z : Fin n → ℂ | dist ((2 ^ k : ℝ)⁻¹ • reV z) ((3/2 : ℝ) • x j) ≤
          ρ j / 4} := isClosed_le (by fun_prop) continuous_const
        have a2 : IsClosed {z : Fin n → ℂ | ‖imV z‖ ≤ 2 ^ k * τ k / 8} :=
          isClosed_le (by fun_prop) continuous_const
        refine (((isCompact_closedBall ((3/2 : ℝ) • x j) (ρ j / 4)).prod (isCompact_closedBall
          (0 : Fin n → ℝ) (2 ^ k * τ k / 8))).image (f := fun p => cpx ((2 ^ k : ℝ) • p.1) p.2)
          ?_).of_isClosed_subset (a1.inter a2) fun z hz => ?_
        · exact continuous_cpx.comp (by fun_prop : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            ((2 ^ k : ℝ) • p.1, p.2))
        · refine ⟨((2 ^ k : ℝ)⁻¹ • reV z, imV z), ⟨hz.1, mem_closedBall_zero_iff.2 hz.2⟩, ?_⟩
          dsimp only
          rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul, cpx_reV_imV]
      refine hμ.finite _ hc fun z hz => ?_
      have hz1 : dist ((2 ^ k : ℝ)⁻¹ • reV z) ((3/2 : ℝ) • x j) ≤ ρ j / 2 := hz.1.trans (by
        have := (hloc j).1.pos; linarith)
      have h1 := (hloc j).1.near hz1 h0
      rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul] at h1
      exact (hloc j).1.WW_subset h1
    have hsub : {z : Fin n → ℂ | reV z ∈ K' ∧ 2 ^ k ≤ euc (reV z) ∧ euc (reV z) < 2 ^ (k + 1) ∧
        euc (imV z) < t (euc (reV z))} ⊆ B := by
      rintro z ⟨z1, z2, z3, z4⟩
      have e1 : euc ((2 ^ k : ℝ)⁻¹ • reV z) = (2 ^ k)⁻¹ * euc (reV z) := by
        rw [euc_smul, abs_of_pos (by positivity)]
      obtain ⟨j, hj⟩ := hcov ((2 ^ k : ℝ)⁻¹ • reV z) (hK'.smul_mem _ (by positivity) _ z1)
        (by rw [e1, le_inv_mul_iff₀ h0]; linarith)
        (by rw [e1, inv_mul_le_iff₀ h0, ← pow_succ]; exact z3.le)
      refine mem_iUnion.2 ⟨j, hj, ?_⟩
      rw [hτm]
      have a1 : t (euc (reV z)) ≤ D * t (2 ^ k) := by
        refine le_trans (hmono ((hk1 k).trans z2) (hk1 (k + 1)) z3.le) ?_
        rw [pow_succ, mul_comm]; exact hD _ (hk1 k)
      linarith [norm_le_euc (imV z)]
    calc shell μ K' t k ≤ ∫⁻ z in {z : Fin n → ℂ | reV z ∈ K' ∧ 2 ^ k ≤ euc (reV z) ∧
          euc (reV z) < 2 ^ (k + 1) ∧ euc (imV z) < t (euc (reV z))}, ENNReal.ofReal w ∂μ := by
          refine setLIntegral_mono' ?_ fun z hz => ?_
          · exact measurableSet_shell hK'.isOpen hmono k
          refine ENNReal.ofReal_le_ofReal ?_
          have a1 := hz.2.1
          have a2 := hmono (hk1 k) ((hk1 k).trans a1) a1
          have a3 := euc_nonneg (reV z)
          rw [hw]; gcongr
      _ ≤ ENNReal.ofReal w * μ B := by
          rw [setLIntegral_const]; gcongr
      _ ≤ ENNReal.ofReal w * ∑ j, μ (box (x j) (ρ j) k (2 ^ k * τ k / 8)) := by
          gcongr; exact (measure_iUnion_le _).trans (by rw [tsum_fintype])
      _ = ENNReal.ofReal (w * ∑ j, μ.real (box (x j) (ρ j) k (2 ^ k * τ k / 8))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
            fun _ _ => measureReal_nonneg]
          congr 1
          exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_toReal (hfin j).ne).symm
      _ = _ := by
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases Nat.eq_zero_or_pos n with hn | hn
          · subst hn
            exact absurd (hloc j).1.x0_pos (by rw [Subsingleton.elim (x j) 0]; simp)
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have e : τ k ^ m = (8 * D) ^ m * t (2 ^ k) ^ m / (2 ^ k) ^ m := by
            simp only [hτ]; rw [mul_pow, div_pow]; ring
          have e5 : (2:ℝ) ^ (k * (2 * (m + 1) - 1)) = (2 ^ k) ^ m * 2 ^ k * (2 ^ k) ^ m := by
            rw [show 2 * (m + 1) - 1 = (m + 1) + m by omega, pow_mul, pow_add, pow_succ]
          rw [qq, hw, hR, e5, Nat.add_sub_cancel, e, pow_succ]
          field_simp
  have hs : Summable fun k => (R * ∑ j, qq μ (x j) (ρ j) τ k) ^ 2 := by
    have hs1 : Summable fun k => R ^ 2 * (Fintype.card J * ∑ j, qq μ (x j) (ρ j) τ k ^ 2) :=
      ((summable_sum fun j _ => hq j).mul_left _).mul_left _
    refine hs1.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_
    rw [mul_pow]; gcongr
    exact sq_sum_le_card_mul_sum_sq
  calc _ ≤ ∑' k, ENNReal.ofReal ((R * ∑ j, qq μ (x j) (ρ j) τ k) ^ 2) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [ENNReal.ofReal_pow (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => q0 j k))]
        gcongr; exact bound k
    _ < ⊤ := hs.tsum_ofReal_lt_top

end BerndtssonZeros
