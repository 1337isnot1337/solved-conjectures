import Conjectures.PartialCubeProfiles.CntUp

/-! # The number of centres: the lower exponent -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- **Multiplicity.** At all large dyadic horizons no site is visited more than a constant times `log n` to the power `d/(d-2)` times. -/
lemma mult (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ᶠ k : ℕ in atTop, ∀ (T : Finset ℕ) (y : Site d), (∀ t ∈ T, t < 2 ^ k ∧ pos ω t = y) →
    (T.card : ℝ) ≤ 2 * gC * dy d k ^ d := by
  have hg : (0 : ℝ) < gC := by norm_num [gC]
  let E : ℕ → ℕ → Set (Steps d) := fun k i => shift i ⁻¹' {ω | ∃ M : ℕ, gC * 2 * 1 ^ 2 < occT (dy d k) 0 ω M (indicator (Metric.ball 0 1) 1)}
  have hdy := dy_tendsto hd
  have hsum : Summable fun k : ℕ => Pr (⋃ i ∈ Finset.range (2 ^ k), E k i) := by
    refine (summable_exp one_pos 2).of_norm_bounded_eventually_nat ?_
    filter_upwards [hdy.eventually_ge_atTop 20000, hdy.eventually_ge_atTop (d : ℝ), s_tendsto.eventually_ge_atTop 0] with k h1 h2 h3
    rw [Real.norm_of_nonneg (Pr_nonneg _)]
    have h4 := growth_prob hd h1 h2 (0 : Site d) 0 (A := 2) (by norm_num) (R := 1) le_rfl
    rw [show dy d k ^ (d - 2) = k * Real.log 2 from scl_pow hd h3] at h4
    refine (Pr_biUnion _ _).trans ((Finset.sum_le_sum fun i _ => (Pr_shift_le i _).trans h4).trans (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [← exp_scale, mul_left_comm, ← Real.exp_add]; congr 2; ring
  filter_upwards [bc hsum] with ω hω
  filter_upwards [hω, hdy.eventually_gt_atTop 0] with k h1 h2 T y hT
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  set i := T.min' hne
  have hi := T.min'_mem hne
  simp only [mem_iUnion, not_exists] at h1
  have h3 : ∀ M, occT (dy d k) 0 (shift i ω) M (indicator (Metric.ball 0 1) 1) ≤ gC * 2 * 1 ^ 2 := fun M =>
    not_lt.1 fun hcon => h1 i (Finset.mem_range.2 (hT i hi).1) ⟨M, hcon⟩
  have h4 := h3 (T.max' hne + 1)
  rw [occT, div_le_iff₀ (by positivity)] at h4
  have h5 : ((T.image fun t => t - i).card : ℝ) ≤ ∑ j ∈ Finset.range (T.max' hne + 1), indicator (Metric.ball (0 : Eu d) 1) 1 ((dy d k)⁻¹ • emb (0 + pos (shift i ω) j)) := by
    have h6 : T.image (fun t => t - i) ⊆ Finset.range (T.max' hne + 1) := fun j hj => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
      have := T.le_max' t ht
      exact Finset.mem_range.2 (by omega)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h6 fun j _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun _ => (1 : ℝ)) fun j hj => ?_)
    · simp
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
      have h7 := pos_add ω i (t - i)
      rw [Nat.add_sub_cancel' (T.min'_le t ht), (hT t ht).2, (hT i hi).2, left_eq_add] at h7
      rw [h7, add_zero, show emb (0 : Site d) = 0 by ext; simp [emb], smul_zero, indicator_of_mem (Metric.mem_ball_self one_pos)]; rfl
  rw [Finset.card_image_of_injOn] at h5
  · linarith
  · intro t ht u hu h
    have a1 := T.min'_le t ht
    have a2 := T.min'_le u hu
    change t - i = u - i at h
    omega

/-- **Many successes.** Blocks with success probability `n^(-θ)` have at least `n^g` successes before time `n^γ` if `g < γ - θ`. -/
lemma many (hd : 3 ≤ d) {θ γ g σ : ℝ} (hθ : 0 ≤ θ) (hg : 0 < g) (hγ : θ + g < γ) (hσ : 0 ≤ σ) (A : ℝ → Set (Steps d)) (hA : ∀ r, Dep (len d σ r) (· ∈ A r))
    (hp : ∀ᶠ r : ℝ in atTop, Real.exp (-(θ * r ^ (d - 2))) ≤ Pr (A r)) :
    ∀ᵐ ω ∂(W d), ∀ᶠ k : ℕ in atTop, ∃ T : Finset ℕ, Real.exp (g * (k * Real.log 2)) ≤ T.card ∧
      ∀ t ∈ T, 1 ≤ t ∧ ((t + len d σ (dy d k) : ℕ) : ℝ) ≤ Real.exp (γ * (k * Real.log 2)) ∧ shift t ω ∈ A (dy d k) := by
  set δ := (γ - θ - g) / 2 with hδdef
  have hδ : 0 < δ := by simp only [hδdef]; linarith
  let M : ℕ → ℕ := fun k => ⌈Real.exp ((θ + δ) * (k * Real.log 2))⌉₊
  let J : ℕ → ℕ := fun k => ⌈Real.exp (g * (k * Real.log 2))⌉₊
  let L : ℕ → ℕ := fun k => len d σ (dy d k)
  let a : ℕ → ℕ → ℕ := fun k u => L k + u * (M k * L k)
  let E : ℕ → ℕ → Set (Steps d) := fun k u => {ω | ∀ m < M k, shift (a k u + m * L k) ω ∉ A (dy d k)}
  have hdy := dy_tendsto hd
  have up : ∀ {x : ℝ}, 0 ≤ x → (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := fun {x} hx => by
    have := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
    linarith [Real.one_le_exp hx]
  have hsum : Summable fun k : ℕ => Pr (⋃ u ∈ Finset.range (J k), E k u) := by
    refine (summable_exp one_pos 2).of_norm_bounded_eventually_nat ?_
    have h0 : ∀ᶠ k : ℕ in atTop, (g + 1) * (k * Real.log 2) ≤ Real.exp (δ * (k * Real.log 2)) := by
      have h1 : Tendsto (fun s : ℝ => (g + 1) * δ⁻¹ * ((δ * s) ^ 1 * Real.exp (-(δ * s)))) atTop (𝓝 ((g + 1) * δ⁻¹ * 0)) :=
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hδ)).const_mul _
      rw [mul_zero] at h1
      filter_upwards [s_tendsto.eventually (h1.eventually_le_const zero_lt_one)] with k h2
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (δ * (k * Real.log 2))).le
      refine le_trans (le_of_eq ?_) (h3.trans (one_mul _).le)
      rw [mul_assoc, mul_assoc ((δ * (k * Real.log 2)) ^ 1), ← Real.exp_add, neg_add_cancel, Real.exp_zero]; field_simp
    filter_upwards [hdy.eventually hp, s_tendsto.eventually_ge_atTop 0, h0] with k h1 h2 h3
    rw [Real.norm_of_nonneg (Pr_nonneg _)]
    rw [show dy d k ^ (d - 2) = k * Real.log 2 from scl_pow hd h2] at h1
    set s := (k : ℝ) * Real.log 2
    have h4 : Real.exp (δ * s) ≤ Pr (A (dy d k)) * M k := by
      calc Real.exp (δ * s) = Real.exp (-(θ * s)) * Real.exp ((θ + δ) * s) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul h1 (Nat.le_ceil _) (Real.exp_pos _).le (Pr_nonneg _)
    calc _ ≤ ∑ u ∈ Finset.range (J k), Real.exp (-((g + 1) * s)) := (Pr_biUnion _ _).trans (Finset.sum_le_sum fun u _ =>
            (none_le (hA _) _ _).trans (Real.exp_le_exp.2 (by linarith)))
      _ = J k * Real.exp (-((g + 1) * s)) := by simp
      _ ≤ 2 * Real.exp (g * s) * Real.exp (-((g + 1) * s)) := mul_le_mul_of_nonneg_right (up (by positivity)) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 * s)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  filter_upwards [bc hsum] with ω hω
  filter_upwards [hω, s_tendsto.eventually_ge_atTop 0, len_small hd hσ 5 hδ] with k h1 h2 h3
  set s := (k : ℝ) * Real.log 2
  simp only [mem_iUnion, not_exists] at h1
  have h4 : ∀ u : ℕ, ∃ m, u < J k → m < M k ∧ shift (a k u + m * L k) ω ∈ A (dy d k) := fun u => by
    by_cases hu : u < J k
    · have := h1 u (Finset.mem_range.2 hu)
      simp only [E, mem_ofPred_eq, not_forall, not_not] at this
      obtain ⟨m, h5, h6⟩ := this
      exact ⟨m, fun _ => ⟨h5, h6⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose m hm using h4
  have hL : 1 ≤ L k := by simp only [L, len]; omega
  have hlt : ∀ u v, u < v → u < J k → a k u + m u * L k < a k v + m v * L k := fun u v huv hu => by
    have b1 : (m u + 1) * L k ≤ M k * L k := Nat.mul_le_mul_right _ (hm u hu).1
    have b2 : (u + 1) * (M k * L k) ≤ v * (M k * L k) := Nat.mul_le_mul_right _ huv
    simp only [a]; nlinarith
  refine ⟨(Finset.range (J k)).image fun u => a k u + m u * L k, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    · exact Nat.le_ceil _
    · intro u hu v hv h
      have hu' := Finset.mem_range.1 (Finset.mem_coe.1 hu)
      have hv' := Finset.mem_range.1 (Finset.mem_coe.1 hv)
      rcases lt_trichotomy u v with h5 | h5 | h5
      · exact absurd h (hlt u v h5 hu').ne
      · exact h5
      · exact absurd h (hlt v u h5 hv').ne'
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
    have hu' := Finset.mem_range.1 hu
    refine ⟨by simp only [a]; omega, ?_, (hm u hu').2⟩
    have b1 : a k u + m u * L k + L k ≤ (J k * M k + 1) * L k := by
      have c1 : (m u + 1) * L k ≤ M k * L k := Nat.mul_le_mul_right _ (hm u hu').1
      have c2 : (u + 1) * (M k * L k) ≤ J k * (M k * L k) := Nat.mul_le_mul_right _ hu'
      simp only [a]; nlinarith
    have b2 : ((a k u + m u * L k + L k : ℕ) : ℝ) ≤ (J k * M k + 1) * L k := by exact_mod_cast b1
    refine b2.trans ?_
    have hθδ : 0 ≤ (θ + δ) * s := by positivity
    have hgs : 0 ≤ g * s := by positivity
    have b3 : (J k : ℝ) * M k + 1 ≤ 5 * Real.exp ((g + θ + δ) * s) := by
      have c1 : (J k : ℝ) * M k ≤ (2 * Real.exp (g * s)) * (2 * Real.exp ((θ + δ) * s)) := mul_le_mul (up hgs) (up hθδ) (Nat.cast_nonneg _) (by positivity)
      have c2 : Real.exp (g * s) * Real.exp ((θ + δ) * s) = Real.exp ((g + θ + δ) * s) := by rw [← Real.exp_add]; congr 1; ring
      have c3 : 1 ≤ Real.exp ((g + θ + δ) * s) := Real.one_le_exp (by positivity)
      nlinarith
    calc ((J k : ℝ) * M k + 1) * L k ≤ 5 * Real.exp ((g + θ + δ) * s) * L k := mul_le_mul_of_nonneg_right b3 (Nat.cast_nonneg _)
      _ = Real.exp ((g + θ + δ) * s) * (5 * L k) := by ring
      _ ≤ Real.exp ((g + θ + δ) * s) * Real.exp (δ * s) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (γ * s) := by rw [← Real.exp_add]; congr 1; simp only [hδdef]; ring

/-- **The lower bound for the number of centres.** -/
theorem cnt_lower (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {c g : ℝ} (hc : 0 ≤ c)
    (h : Ca d p b a < ENNReal.ofReal c) (hg : 0 < g) (hgc : g < min 1 (2 * β) - c) : ∀ᵐ ω ∂(W d), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ g ≤ Zn ω p b a β n := by
  have hgC : (0 : ℝ) < gC := by norm_num [gC]
  set τ := min 1 (2 * β)
  set ξ := (τ - c - g) / 5 with hξdef
  have hξ : 0 < ξ := by simp only [hξdef]; linarith
  set γ := τ - ξ with hγdef
  have hγ0 : 0 < γ := by simp only [hγdef]; linarith
  have hγ1 : γ < 1 := by have := min_le_left 1 (2 * β); simp only [hγdef]; linarith
  have hγ2 : γ < 2 * β := by have := min_le_right 1 (2 * β); simp only [hγdef]; linarith
  -- the block event
  obtain ⟨H, h1, h2⟩ := Ca_slack hd hp hp1 ha h
  set η := cov a H - p * (2 * a) ^ d
  have hη : 0 < η := sub_pos.2 h2
  obtain ⟨δ, h3, h4, -, h5⟩ := vol_near (d := d) ha (half_pos hη)
  obtain ⟨φ, p1, p2, p3⟩ := cube_test (d := d) (show a - δ < a by linarith)
  have h6 := (cov_test h1.hom.meas p1 p2 p3).1
  have h7 := cov_diff h1.hom.meas (show 0 ≤ a - δ by linarith) (show a - δ ≤ a by linarith)
  let O : Set (Stat d) := {S | p * (2 * a) ^ d + η / 2 < S (some (star d), φ)}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_apply _)
  have hHO : prof H ∈ O := by
    change p * (2 * a) ^ d + η / 2 < prof H (some (star d), φ)
    simp only [η] at h5 ⊢; linarith
  obtain ⟨σ, hσ, hσb, hev⟩ := fixed_lower hd hb h1 hO hHO hξ
  let A : ℝ → Set (Steps d) := fun r => {ω | p * (2 * a) ^ d + η / 2 < trT (wt (star d)) r 0 ω (len d σ r) φ.1}
  have hA : ∀ r, Dep (len d σ r) (· ∈ A r) := fun r => by
    refine Dep.comp (f := fun ω => trT (wt (star d)) r 0 ω (len d σ r) φ.1) (fun ω ω' hh => ?_) fun x => p * (2 * a) ^ d + η / 2 < x
    simp only [trT]
    have : ∀ z, prodW (wt (star d)) 0 ω (len d σ r) z = prodW (wt (star d)) 0 ω' (len d σ r) z := fun z => dep_prodW _ 0 z le_rfl ω ω' hh
    simp only [this]
  have hpA : ∀ᶠ r : ℝ in atTop, Real.exp (-((c + ξ) * r ^ (d - 2))) ≤ Pr (A r) := by
    filter_upwards [hev] with r hr
    refine hr.trans (Pr_mono fun ω hω => hω (len d σ r) ?_)
    have := Nat.le_ceil (σ * r ^ d)
    rw [len]; push_cast; linarith
  have hdy := dy_tendsto hd
  have hlen : ∀ᶠ k : ℕ in atTop, ((len d σ (dy d k) : ℕ) : ℝ≥0∞) ≤ b * ENNReal.ofReal (dy d k ^ d) := by
    obtain ⟨σ', a1, a2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hσb
    have a3 : σ < σ' := by
      rw [← ENNReal.ofReal_coe_nnreal] at a1
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hσ.le).1 a1
    have a4 : Tendsto (fun k => (σ' - σ) * dy d k ^ d) atTop atTop := ((tendsto_pow_atTop (NeZero.ne d)).comp hdy).const_mul_atTop (sub_pos.2 a3)
    filter_upwards [a4.eventually_ge_atTop 2, hdy.eventually_gt_atTop 0] with k a5 a6
    refine le_trans ?_ (mul_le_mul_left a2.le _)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul σ'.coe_nonneg, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (Nat.ceil_lt_add_one (a := σ * dy d k ^ d) (by positivity)).le
    rw [len]; push_cast; linarith
  have hlog := log2_tendsto
  have hgrid : ∀ᶠ n : ℕ in atTop, p * (2 * a * (rad d n / dy d (Nat.log 2 n)) + 1 / dy d (Nat.log 2 n)) ^ d < p * (2 * a) ^ d + η / 2 := by
    have e1 : Tendsto (fun n : ℕ => p * (2 * a * (rad d n / dy d (Nat.log 2 n)) + 1 / dy d (Nat.log 2 n)) ^ d) atTop (𝓝 (p * (2 * a * 1 + 0) ^ d)) :=
      (((rad_ratio hd).const_mul (2 * a)).add (tendsto_const_nhds.div_atTop (hdy.comp hlog))).pow d |>.const_mul p
    rw [mul_one, add_zero] at e1
    exact e1.eventually_lt_const (by linarith)
  have hN0 : Tendsto (fun k : ℕ => ⌊Real.exp (γ * (k * Real.log 2))⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (s_tendsto.const_mul_atTop hγ0))
  filter_upwards [mult hd, many hd (θ := c + ξ) (γ := γ) (g := g + ξ) (by positivity) (by positivity) (by simp only [hγdef, hξdef]; linarith) hσ.le A hA hpA,
    max_dist] with ω w1 w2 w3
  have w4 := hN0.eventually (w3 (β / γ - 1 / 2) (by rw [sub_pos, div_lt_div_iff₀ (by norm_num) hγ0]; linarith))
  filter_upwards [hlog.eventually w1, hlog.eventually w2, hlog.eventually w4, hlog.eventually hlen, hgrid, hlog.eventually (hdy.eventually_gt_atTop 0),
    hlog.eventually (dy_small hd (2 ^ g * (2 * gC)) hξ), eventually_gt_atTop 0] with n a1 ⟨T, a2, a3⟩ a4 a5 a6 a7 a8 a9
  set k := Nat.log 2 n
  set s := (k : ℝ) * Real.log 2
  have hs : 0 ≤ s := by have := Real.log_pos one_lt_two; positivity
  have b0 : dy d k ≤ rad d n := dy_le_rad hd a9.ne'
  have hn2 : (n : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hn1 : (2 : ℝ) ^ k ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 a9.ne'
  have hγs : Real.exp (γ * s) ≤ 2 ^ k := by rw [← exp_scale]; exact Real.exp_le_exp.2 (mul_le_of_le_one_left hs hγ1.le)
  have hL : 1 ≤ len d σ (dy d k) := by rw [len]; omega
  -- every success gives a centre
  have hsub : ((T.image (pos ω) : Finset (Site d)) : Set (Site d)) ⊆ ctr ω p b a β n := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    obtain ⟨c1, c2, c3⟩ := a3 t ht
    refine ⟨?_, t, t + len d σ (dy d k) - 1, c1, by omega, ?_, ?_, ?_⟩
    · have d1 : t ≤ ⌊Real.exp (γ * s)⌋₊ := Nat.le_floor (le_trans (by push_cast; linarith [(Nat.cast_nonneg (len d σ (dy d k)) : (0 : ℝ) ≤ _)]) c2)
      refine (a4 t d1).trans ?_
      have hβγ : 1 / 2 + (β / γ - 1 / 2) = β / γ := by ring
      rw [hβγ]
      calc (⌊Real.exp (γ * s)⌋₊ : ℝ) ^ (β / γ) ≤ Real.exp (γ * s) ^ (β / γ) := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) (by positivity)
        _ = ((2 : ℝ) ^ k) ^ β := by rw [exp_rpow, ← Real.exp_mul]; congr 1; field_simp; rfl
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hn1 hβ.le
    · have : t + len d σ (dy d k) ≤ n := by exact_mod_cast c2.trans (hγs.trans hn1)
      omega
    · rw [show t + len d σ (dy d k) - 1 + 1 - t = len d σ (dy d k) by omega]
      refine a5.trans ?_
      gcongr
    · have d1 := le_count (r := dy d k) (a := a) (z := pos ω t) (ω := ω) (i := t) (j := t + len d σ (dy d k) - 1) (l := ⌊a * rad d n⌋₊) a7 c1 (by omega) p1 p3
        (by have := Nat.lt_floor_add_one (a * rad d n)
            have := mul_le_mul_of_nonneg_left b0 ha.le
            linarith)
      rw [gam_eq, Nat.sub_add_cancel c1, sub_self, show t + len d σ (dy d k) - 1 + 1 - t = len d σ (dy d k) by omega] at d1
      have d2 : p * (2 * a) ^ d + η / 2 < gam0 (dy d k) 0 (shift t ω) (len d σ (dy d k)) (some (star d), φ) := c3
      have d3 := (a6.trans d2).le.trans d1
      rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow] at d3
      refine le_trans ?_ d3
      rw [cube_card]; push_cast
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) hp.le
      have d4 := Nat.floor_le (show 0 ≤ a * rad d n by have := a7.trans_le b0; positivity)
      have d5 : (2 * a * (rad d n / dy d k) + 1 / dy d k) * dy d k = 2 * (a * rad d n) + 1 := by field_simp
      rw [d5]; linarith
  have e1 : ((T.image (pos ω)).card : ℝ) ≤ Zn ω p b a β n := by
    rw [Zn, ← ncard_coe_finset]; exact_mod_cast ncard_le_ncard hsub (ctr_fin _ _ _ _ _ _)
  have e2 : T.card ≤ ⌊2 * gC * dy d k ^ d⌋₊ * (T.image (pos ω)).card := by
    refine Finset.card_le_mul_card_image T _ fun y _ => Nat.le_floor (a1 _ y fun t ht => ?_)
    obtain ⟨f1, f2⟩ := Finset.mem_filter.1 ht
    refine ⟨?_, f2⟩
    have : ((t + len d σ (dy d k) : ℕ) : ℝ) ≤ 2 ^ k := (a3 t f1).2.1.trans hγs
    have : t + len d σ (dy d k) ≤ 2 ^ k := by exact_mod_cast this
    omega
  have e3 : Real.exp ((g + ξ) * s) ≤ 2 * gC * dy d k ^ d * Zn ω p b a β n := by
    calc _ ≤ (T.card : ℝ) := a2
      _ ≤ (⌊2 * gC * dy d k ^ d⌋₊ : ℝ) * ((T.image (pos ω)).card : ℝ) := by exact_mod_cast e2
      _ ≤ _ := mul_le_mul (Nat.floor_le (by positivity)) e1 (Nat.cast_nonneg _) (by positivity)
  have e4 : (n : ℝ) ^ g ≤ 2 ^ g * Real.exp (g * s) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hn2 hg.le).trans (le_of_eq ?_)
    rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), exp_rpow, mul_comm]
  have e5 : 2 ^ g * Real.exp (g * s) * Real.exp (ξ * s) ≤ Zn ω p b a β n * Real.exp (ξ * s) := by
    calc _ = 2 ^ g * Real.exp ((g + ξ) * s) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 ^ g * (2 * gC * dy d k ^ d * Zn ω p b a β n) := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = (2 ^ g * (2 * gC) * dy d k ^ d) * Zn ω p b a β n := by ring
      _ ≤ Real.exp (ξ * s) * Zn ω p b a β n := mul_le_mul_of_nonneg_right a8 (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  exact e4.trans (le_of_mul_le_mul_right e5 (Real.exp_pos _))

/-- **The number of distinct centres, formula (14).** Let `τ = min(1, 2β)` and let `C = C_(p,b)(a)` be the cost at radius `a`. If `C < τ`, then almost surely the
number of distinct centres `z` with `|z| ≤ n^β` qualifying at exactly the radius `⌊a R_n⌋` is `n^(τ - C + o(1))`. If `C > τ`, which includes infinite cost,
then almost surely there are none for all large `n`. -/
theorem centres (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    (Ca d p b a < ENNReal.ofReal (min 1 (2 * β)) → ∀ᵐ ω ∂(W d),
      Tendsto (fun n : ℕ => Real.log (Zn ω p b a β n) / Real.log n) atTop (𝓝 (min 1 (2 * β) - (Ca d p b a).toReal))) ∧
    (ENNReal.ofReal (min 1 (2 * β)) < Ca d p b a → ∀ᵐ ω ∂(W d), ∀ᶠ n : ℕ in atTop, Zn ω p b a β n = 0) := by
  set τ := min 1 (2 * β)
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  constructor
  · intro h
    have hf : Ca d p b a ≠ ∞ := (h.trans_le le_top).ne
    have hC0 : 0 < Ca d p b a := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (Ip_pos hd hp hp1 _).ne'
    set C := (Ca d p b a).toReal
    have hC : 0 < C := ENNReal.toReal_pos hC0.ne' hf
    have e : Ca d p b a = ENNReal.ofReal C := (ENNReal.ofReal_toReal hf).symm
    have hCτ : C < τ := by rw [e, ENNReal.ofReal_lt_ofReal_iff hτ] at h; exact h
    have up : ∀ m : ℕ, ∀ᵐ ω ∂(W d), ∀ᶠ n : ℕ in atTop, (Zn ω p b a β n : ℝ) ≤ (n : ℝ) ^ (τ - max 0 (C - 1 / ((m : ℝ) + 1))) := fun m => by
      have h1 : max 0 (C - 1 / ((m : ℝ) + 1)) < C := max_lt hC (by have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                                                                   linarith)
      exact (cnt_upper hd hp hp1 ha hβ (le_max_left _ _) (by rw [e]; exact (ENNReal.ofReal_lt_ofReal_iff hC).2 h1)).mono fun ω hω => hω.mono fun n hn => hn.1
    have lo : ∀ m : ℕ, 2 / ((m : ℝ) + 1) < τ - C → ∀ᵐ ω ∂(W d), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (τ - C - 2 / ((m : ℝ) + 1)) ≤ Zn ω p b a β n := fun m hm => by
      have h0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have h2 : 2 / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
      exact cnt_lower hd hp hp1 hb ha hβ (c := C + 1 / ((m : ℝ) + 1)) (by positivity) (by rw [e]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
        (by linarith) (by change _ < τ - _; linarith)
    filter_upwards [ae_all_iff.2 up, ae_all_iff.2 fun m => ae_all_iff.2 (lo m)] with ω w1 w2
    have l1 : Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      rw [mul_zero] at this; exact this.congr fun m => by ring
    refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨m, h1, h2⟩ := ((l1.eventually_lt_const (sub_pos.2 hu)).and (l1.eventually_lt_const (sub_pos.2 hCτ))).exists
      filter_upwards [w2 m h2, eventually_gt_atTop 1] with n h3 h4
      have hn : (1 : ℝ) < n := by exact_mod_cast h4
      have h5 := Real.log_le_log (by positivity) h3
      rw [Real.log_rpow (by linarith)] at h5
      rw [lt_div_iff₀ (Real.log_pos hn)]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (Real.log_pos hn)) h5
    · obtain ⟨m, h1, h2⟩ := ((l1.eventually_lt_const (sub_pos.2 hu)).and (l1.eventually_lt_const (sub_pos.2 hCτ))).exists
      filter_upwards [w1 m, w2 m h2, eventually_gt_atTop 1] with n h3 h3' h4
      have hn : (1 : ℝ) < n := by exact_mod_cast h4
      have h0 : (0 : ℝ) < Zn ω p b a β n := lt_of_lt_of_le (by positivity) h3'
      have h5 := Real.log_le_log h0 h3
      rw [Real.log_rpow (by linarith)] at h5
      rw [div_lt_iff₀ (Real.log_pos hn)]
      refine lt_of_le_of_lt h5 (mul_lt_mul_of_pos_right ?_ (Real.log_pos hn))
      have h6 := le_max_right 0 (C - 1 / ((m : ℝ) + 1))
      have h7 : 2 / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
      have h8 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  · intro h
    exact (cnt_upper hd hp hp1 ha hβ hτ.le h).mono fun ω hω => hω.mono fun n hn => hn.2 le_rfl

end PartialCubeProfiles
