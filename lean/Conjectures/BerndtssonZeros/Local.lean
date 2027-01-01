import Conjectures.BerndtssonZeros.Uniform
import Conjectures.BerndtssonZeros.Mass

/-!
# Square summability near one ray

The Riesz mass of dyadic boxes around one direction, normalised as in the integral (1), is square
summable.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal ContDiff

namespace BerndtssonZeros

variable {n : ℕ} {K : Set (Fin n → ℝ)} {u : (Fin n → ℂ) → EReal} {x₀ : Fin n → ℝ} {ρ C : ℝ}
  {l : (Fin n → ℝ) →L[ℝ] ℝ} {μ : Measure (Fin n → ℂ)}

lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞)))

lemma uk_eq (v : (Fin n → ℂ) → ℝ) (k : ℕ) : ∀ z, uk v k z = v ((2 ^ k : ℝ) • z) / 2 ^ k := by
  induction k with
  | zero => intro z; simp [uk]
  | succ k ih =>
    intro z
    rw [uk, dil, ih, smul_smul, pow_succ]; field_simp

lemma levi_scale {f : (Fin n → ℂ) → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (z w : Fin n → ℂ) :
    levi (fun z => f (c • z)) z w = c ^ 2 * levi f (c • z) w := by
  rw [levi, levi, second_scale hf, second_scale hf]; ring

lemma lap_affine {f : (Fin n → ℂ) → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (a z : Fin n → ℂ) :
    lap (fun z => f (c • (z + a))) z = c ^ 2 * lap f (c • (z + a)) := by
  simp only [lap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [levi_shift (fun z => f (c • z)), levi_scale hf]

lemma finrank_cn : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
  rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex, mul_comm]

/-- The box at scale `2ᵏ`. -/
def box (x₀ : Fin n → ℝ) (ρ : ℝ) (k : ℕ) (T : ℝ) : Set (Fin n → ℂ) :=
  {z | dist ((2 ^ k : ℝ)⁻¹ • reV z) ((3/2 : ℝ) • x₀) ≤ ρ / 4 ∧ ‖imV z‖ ≤ T}

lemma Loc.near (h : Loc K u x₀ ρ C l) {x : Fin n → ℝ} (hx : dist x ((3/2 : ℝ) • x₀) ≤ ρ / 2)
    {s : ℝ} (hs : 0 < s) : 0 < l (s • x) ∧ ‖s • x - l (s • x) • x₀‖ < 8 * ρ * l (s • x) := by
  have hρ := h.pos; have hx0 := h.x0_pos; have hle := h.le
  have hd : ‖x - (3/2 : ℝ) • x₀‖ ≤ ρ / 2 := by rwa [← dist_eq_norm]
  have l1 : |l x - 3/2| * ‖x₀‖ ≤ ρ / 2 := by
    have := h.lam_le (x - (3/2 : ℝ) • x₀)
    rw [map_sub, map_smul, h.lam_one, smul_eq_mul, mul_one] at this
    exact this.trans hd
  have l2 : |l x - 3/2| ≤ 1/2 := by
    by_contra h'; push Not at h'
    nlinarith [mul_lt_mul_of_pos_right h' hx0]
  have b := abs_le.1 l2
  rw [map_smul, smul_eq_mul]
  refine ⟨mul_pos hs (by linarith), ?_⟩
  have e : s • x - (s * l x) • x₀ = s • ((x - (3/2 : ℝ) • x₀) - (l x - 3/2) • x₀) := by
    ext i; simp; ring
  rw [e, norm_smul, Real.norm_of_nonneg hs.le]
  calc _ ≤ s * (ρ / 2 + ρ / 2) := by
        gcongr
        refine (norm_sub_le _ _).trans (add_le_add hd ?_)
        rw [norm_smul]; exact l1
    _ < s * (8 * ρ * 1) := by gcongr; linarith
    _ ≤ s * (8 * ρ * l x) := by gcongr; linarith
    _ = _ := by ring

lemma Loc.UU_lap (h : Loc K u x₀ ρ C l) {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Tube K) :
    ∫ z, UU u x₀ C l z * lap φ z = ∫ z, (u z).toReal * lap φ z := by
  have i2 := fun w => (h.UU_levi hφ hc hs w).1
  have i1 : ∀ w, Integrable fun z => UU u x₀ C l z * levi φ z w := fun w => by
    have := (i2 w).sub ((integral_lin_levi l hφ hc w).1.const_mul (2 * C * ‖x₀‖))
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, UU]; ring
  simp_rw [lap, Finset.mul_sum]
  rw [integral_finsetSum _ fun _ _ => i1 _, integral_finsetSum _ fun _ _ => i2 _]
  exact Finset.sum_congr rfl fun i _ => (h.UU_levi hφ hc hs _).2

/-- One scale: the mass of a box is the limit of integrals of the smooth approximations. -/
lemma Loc.scale (h : Loc K u x₀ ρ C l) (hμ : IsRieszMeasure u (Tube K) μ) (k : ℕ) {τ : ℝ}
    (hτ : 0 < τ) {y : Fin n → ℝ} (hy : ‖y‖ ≤ 2 ^ k * τ / 8) {e : ℝ} (he : 0 < e) :
    ∃ φ : (Fin n → ℂ) → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ (∀ z, φ z ≤ 1) ∧
      (∀ z, φ z ≠ 0 → dist (reV z) ((3/2 : ℝ) • x₀) ≤ ρ / 2 ∧ ‖imV z‖ ≤ τ / 2) ∧
      ∃ δ₀ > 0, ∀ δ (_ : 0 < δ) (hr : 0 < ρ * δ), δ ≤ δ₀ →
        μ.real (box x₀ ρ k (2 ^ k * τ / 8)) / 2 ^ (k * (2 * n - 1)) ≤
          (∫ z, uk (fun z => app u x₀ ρ C l δ hr (z + cm Complex.I y)) k z * lap φ z) + e := by
  have hρ := h.pos
  let b1 : ContDiffBump ((3/2 : ℝ) • x₀) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  let b2 : ContDiffBump (0 : Fin n → ℝ) := ⟨τ / 4, τ / 2, by positivity, by linarith⟩
  set φ : (Fin n → ℂ) → ℝ := fun z => b1 (reV z) * b2 (imV z) with hφ
  have cφ' : ContDiff ℝ ∞ φ :=
    (b1.contDiff.comp (contDiff_reV (m := ⊤))).mul (b2.contDiff.comp (contDiff_imV (m := ⊤)))
  have cφ : ContDiff ℝ 2 φ := cφ'.of_le two_le_infty
  have φ0 : ∀ z, 0 ≤ φ z := fun z => mul_nonneg b1.nonneg b2.nonneg
  have φ1 : ∀ z, φ z ≤ 1 := fun z =>
    (mul_le_of_le_one_right b1.nonneg b2.le_one).trans b1.le_one
  have φs : ∀ z, φ z ≠ 0 → dist (reV z) ((3/2 : ℝ) • x₀) ≤ ρ / 2 ∧ ‖imV z‖ ≤ τ / 2 := fun z hz => by
    have a1 : b1 (reV z) ≠ 0 := left_ne_zero_of_mul hz
    have a2 : b2 (imV z) ≠ 0 := right_ne_zero_of_mul hz
    rw [← Function.mem_support, b1.support_eq] at a1
    rw [← Function.mem_support, b2.support_eq, mem_ball_zero_iff] at a2
    exact ⟨(mem_ball.1 a1).le, a2.le⟩
  have hc : HasCompactSupport φ := by
    refine HasCompactSupport.intro (((isCompact_closedBall ((3/2 : ℝ) • x₀) (ρ / 2)).prod
      (isCompact_closedBall (0 : Fin n → ℝ) (τ / 2))).image continuous_cpx) fun z hz => ?_
    by_contra h'
    obtain ⟨a1, a2⟩ := φs z h'
    exact hz ⟨(reV z, imV z), ⟨a1, mem_closedBall_zero_iff.2 a2⟩, cpx_reV_imV z⟩
  refine ⟨φ, cφ, hc, φ1, φs, ?_⟩
  set c : ℝ := (2 ^ k)⁻¹ with hcdef
  have hc0 : 0 < c := by positivity
  set a := -cm Complex.I y with ha
  set ψ : (Fin n → ℂ) → ℝ := fun z => φ (c • (z + a)) with hψ
  have cψ' : ContDiff ℝ ∞ ψ := cφ'.comp ((contDiff_id.add contDiff_const).const_smul c)
  have cψ : ContDiff ℝ 2 ψ := cψ'.of_le two_le_infty
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph
    ((Homeomorph.addRight a).trans (Homeomorph.smulOfNeZero c hc0.ne'))
  have re1 : ∀ z, reV (c • (z + a)) = c • reV z := fun z => by ext i; simp [reV, ha]
  have hsW : tsupport ψ ⊆ WW x₀ ρ l := by
    have : tsupport ψ ⊆ {z | dist (c • reV z) ((3/2 : ℝ) • x₀) ≤ ρ / 2} := by
      have cr := continuous_reV (n := n)
      refine closure_minimal (fun z hz => ?_) (isClosed_le (by fun_prop) continuous_const)
      have := (φs _ hz).1; rwa [re1] at this
    intro z hz
    have h1 := h.near (this hz) (inv_pos.2 hc0)
    rw [smul_smul, inv_mul_cancel₀ hc0.ne', one_smul] at h1
    exact h1
  have hsK := hsW.trans h.WW_subset
  set Φ := lap ψ with hΦ
  have cΦ : Continuous Φ := continuous_lap cψ
  have Φsub : tsupport Φ ⊆ tsupport ψ := closure_minimal (fun z hz => by
    by_contra h'; exact hz (lap_zero h')) (isClosed_tsupport _)
  have Φc : HasCompactSupport Φ := HasCompactSupport.intro hψc fun z hz => lap_zero hz
  set m : ℝ := 2 ^ (k * (2 * n - 1)) with hm
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have := h.x0_pos
      rw [Subsingleton.elim x₀ 0, norm_zero] at this; exact absurd this (lt_irrefl _)
    · exact h0
  have hm1 : 1 ≤ m := one_le_pow₀ one_le_two
  have hm0 : 0 < m := by positivity
  obtain ⟨δ₀, hδ₀, hw⟩ := h.weak cΦ Φc (Φsub.trans hsW) he
  refine ⟨δ₀, hδ₀, fun δ hδ hr hδ1 => ?_⟩
  set v := app u x₀ ρ C l δ hr with hv
  have e1 : ∫ z, v z * Φ z = m * ∫ z, uk (fun z => v (z + cm Complex.I y)) k z * lap φ z := by
    have hk : (2 ^ k : ℝ) * c = 1 := mul_inv_cancel₀ (by positivity)
    set H : (Fin n → ℂ) → ℝ := fun z => v ((2 ^ k : ℝ) • z - a) * lap φ z with hH
    have a1 : ∀ z, uk (fun z => v (z + cm Complex.I y)) k z * lap φ z = c * H z := fun z => by
      rw [uk_eq]; simp only [hH, ha, sub_neg_eq_add, hcdef]; ring
    have a2 : ∀ z, v z * Φ z = c ^ 2 * H (c • (z + a)) := fun z => by
      simp only [hH, hΦ, hψ]
      rw [lap_affine cφ, smul_smul, hk, one_smul, add_sub_cancel_right]; ring
    simp_rw [a1, a2]
    rw [integral_const_mul, integral_const_mul, integral_add_right_eq_self (fun z => H (c • z)) a,
      Measure.integral_comp_smul, finrank_cn, smul_eq_mul, abs_of_pos (by positivity),
      ← mul_assoc, ← mul_assoc]
    congr 1
    have : m = (c ^ (2 * n - 1))⁻¹ := by rw [hm, hcdef, inv_pow, inv_inv, pow_mul]
    rw [this]
    obtain ⟨j, hj⟩ : ∃ j, 2 * n = j + 1 := ⟨2 * n - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel]; field_simp; ring
  have e2 : ∫ z, UU u x₀ C l z * Φ z = ∫ z, ψ z ∂μ := by
    rw [h.UU_lap cψ hψc hsK, hμ.integral_eq ψ cψ' hψc hsK]
  have e3 : μ.real (box x₀ ρ k (2 ^ k * τ / 8)) ≤ ∫ z, ψ z ∂μ := by
    have h1 : ∀ z ∈ box x₀ ρ k (2 ^ k * τ / 8), ψ z = 1 := fun z hz => by
      have b1' : b1 (reV (c • (z + a))) = 1 := b1.one_of_mem_closedBall (by
        rw [re1]; exact hz.1)
      have b2' : b2 (imV (c • (z + a))) = 1 := b2.one_of_mem_closedBall (by
        have : imV (c • (z + a)) = c • (imV z - y) := by ext i; simp [imV, ha]; ring
        rw [this, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0.le]
        calc c * ‖imV z - y‖ ≤ c * (2 ^ k * τ / 8 + 2 ^ k * τ / 8) := by
              gcongr; exact (norm_sub_le _ _).trans (add_le_add hz.2 hy)
          _ = (2 ^ k * c) * (τ / 4) := by ring
          _ = τ / 4 := by rw [mul_inv_cancel₀ (by positivity), one_mul])
      simp only [hψ, hφ]; rw [b1', b2', one_mul]
    have hbm : MeasurableSet (box x₀ ρ k (2 ^ k * τ / 8)) := by
      have c1 := continuous_reV (n := n); have c2 := continuous_imV (n := n)
      have a1 : IsClosed {z : Fin n → ℂ | dist ((2 ^ k : ℝ)⁻¹ • reV z) ((3/2 : ℝ) • x₀) ≤ ρ / 4} :=
        isClosed_le (by fun_prop) continuous_const
      have a2 : IsClosed {z : Fin n → ℂ | ‖imV z‖ ≤ 2 ^ k * τ / 8} :=
        isClosed_le (by fun_prop) continuous_const
      exact (a1.inter a2).measurableSet
    have hfin : μ (tsupport ψ) < ⊤ := hμ.finite _ hψc hsK
    have iψ : Integrable ψ μ := by
      have : IntegrableOn ψ (tsupport ψ) μ := by
        refine Measure.integrableOn_of_bounded (M := 1) hfin.ne
          cψ.continuous.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (φ0 _)]; exact φ1 _
      rwa [integrableOn_iff_integrable_of_support_subset (subset_tsupport _)] at this
    have : μ.real (box x₀ ρ k (2 ^ k * τ / 8)) = ∫ z in box x₀ ρ k (2 ^ k * τ / 8), ψ z ∂μ := by
      rw [setIntegral_congr_fun hbm h1]; simp
    rw [this]
    exact setIntegral_le_integral iψ (Eventually.of_forall fun z => φ0 _)
  have h2 := (abs_le.1 (hw δ hδ hr hδ1)).1
  rw [e1, e2] at h2
  rw [div_le_iff₀ hm0]
  nlinarith

/-- The normalised mass of the box at scale `2ᵏ`. -/
noncomputable def qq (μ : Measure (Fin n → ℂ)) (x₀ : Fin n → ℝ) (ρ : ℝ) (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  μ.real (box x₀ ρ k (2 ^ k * τ k / 8)) / (2 ^ (k * (2 * n - 1)) * τ k ^ (n - 1))

/-- The normalised masses along one ray are square summable. -/
theorem Loc.square (h : Loc K u x₀ ρ C l) (hρ1 : ρ ≤ 1) (hμ : IsRieszMeasure u (Tube K) μ)
    {τ : ℕ → ℝ} (hτ : ∀ k, 0 < τ k) (hmono : ∀ k, τ 0 ≤ 2 ^ k * τ k)
    (hsum : Summable fun k => τ k ^ 2) :
    Summable fun k => qq μ x₀ ρ τ k ^ 2 := by
  have hρ := h.pos
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have := h.x0_pos
      rw [Subsingleton.elim x₀ 0, norm_zero] at this; exact absurd this (lt_irrefl _)
    · exact h0
  obtain ⟨M, y, hy, hM⟩ := h.exists_shift (ε₀ := τ 0 / 8) (by have := hτ 0; positivity)
  obtain ⟨D, hD, hmass⟩ := mass_bound x₀ hρ hρ1 M
  have q0 : ∀ k, 0 ≤ qq μ x₀ ρ τ k := fun k => by have := hτ k; unfold qq; positivity
  set f : ℕ → ℝ := fun k => if τ k ≤ ρ / 32 then qq μ x₀ ρ τ k ^ 2 else 0 with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by simp only [hf]; split_ifs <;> positivity
  have hyk : ∀ k, ‖y‖ ≤ 2 ^ k * τ k / 8 := fun k => hy.trans (by have := hmono k; linarith)
  choose φ c1 c2 c3 c4 d hd hsc using fun k => h.scale hμ k (hτ k) (hyk k)
    (e := τ k ^ 2 * τ k ^ (n - 1)) (by have := hτ k; positivity)
  have hfs : Summable f := by
    refine summable_of_sum_range_le (c := 2 * (D + 1) ^ 2 * (D + ∑' k, τ k ^ 2)) hf0 fun N => ?_
    obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ k < N, δ₀ ≤ d k := by
      induction N with
      | zero => exact ⟨1, one_pos, by simp⟩
      | succ N ih =>
        obtain ⟨a, ha, hb⟩ := ih
        refine ⟨min a (d N), lt_min ha (hd N), fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | h1
        · exact (min_le_left _ _).trans (hb k h1)
        · rw [h1]; exact min_le_right _ _
    obtain ⟨δ, hδ1, hδ, hr, hJ⟩ := hM δ₀ hδ₀
    obtain ⟨A, hA0, hAs, hA⟩ := hmass _ ((h.good hδ hr).shift y) hJ
    have step : ∀ k ∈ Finset.range N, f k ≤ 2 * (D + 1) ^ 2 * (A k + τ k ^ 2) := fun k hk => by
      have hk' := Finset.mem_range.1 hk
      have ht := hτ k
      have hpos : 0 ≤ 2 * (D + 1) ^ 2 * (A k + τ k ^ 2) := by have := hA0 k; positivity
      simp only [hf]; split_ifs with hs
      swap; · exact hpos
      have h1 := hA k (τ k) ht hs (φ k) (c1 k) (c2 k) (c3 k) (c4 k)
      have h2 := hsc k δ hδ hr (hδ1.trans (hle k hk'))
      set J := ∫ z, uk (fun z => app u x₀ ρ C l δ hr (z + cm Complex.I y)) k z * lap (φ k) z
      have hqq : qq μ x₀ ρ τ k ≤ (D + 1) * (√(A k) + τ k) := by
        obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        have hj' : n - 1 = j := by omega
        have hq : qq μ x₀ ρ τ k = μ.real (box x₀ ρ k (2 ^ k * τ k / 8)) / 2 ^ (k * (2 * n - 1)) /
          τ k ^ (n - 1) := by rw [qq, div_div]
        rw [hq, div_le_iff₀ (by positivity)]
        refine h2.trans ?_
        have h3 : J ≤ D * (τ k ^ (n - 1) * (√(A k) + τ k)) := by
          have : τ k * J ≤ τ k * (D * (τ k ^ (n - 1) * (√(A k) + τ k))) := by
            refine h1.trans (le_of_eq ?_)
            rw [show τ k ^ n = τ k ^ (n - 1) * τ k from by rw [← pow_succ]; congr 1; omega]
            ring
          exact le_of_mul_le_mul_left this ht
        have h4 : τ k ^ 2 ≤ √(A k) + τ k := by
          have : τ k ≤ 1 := by linarith
          nlinarith [Real.sqrt_nonneg (A k)]
        have h5 := mul_le_mul_of_nonneg_right h4 (pow_pos ht (n - 1)).le
        linarith
      calc qq μ x₀ ρ τ k ^ 2 ≤ ((D + 1) * (√(A k) + τ k)) ^ 2 := by gcongr; exact q0 k
        _ = (D + 1) ^ 2 * (√(A k) + τ k) ^ 2 := by ring
        _ ≤ (D + 1) ^ 2 * (2 * (√(A k) ^ 2 + τ k ^ 2)) := by
            gcongr; nlinarith [sq_nonneg (√(A k) - τ k)]
        _ = _ := by rw [Real.sq_sqrt (hA0 k)]; ring
    refine (Finset.sum_le_sum step).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    gcongr
    · exact hAs N
    · exact hsum.sum_le_tsum _ fun _ _ => sq_nonneg _
  refine (summable_congr_cofinite ?_).1 hfs
  have t0 : Tendsto (fun k => τ k ^ 2) cofinite (𝓝 0) := hsum.tendsto_cofinite_zero
  filter_upwards [t0.eventually (gt_mem_nhds (show 0 < (ρ / 32) ^ 2 by positivity))] with k hk
  have : τ k ≤ ρ / 32 := (lt_of_pow_lt_pow_left₀ 2 (by positivity) hk).le
  simp only [hf]; rw [ite_eq_left_of_eq_true _ _ (by simpa using this)]

end BerndtssonZeros
