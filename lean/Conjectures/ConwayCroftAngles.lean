import Conjectures.ConwayCroftAngles.SmallAngles
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Small and nearly straight angles in planar point sets

Formalization of `results/conway-croft-erdos-guy-angle-distribution/PROOF.md`.
Angles are unoriented and in radians. `F α` and `G α` are the limits of the least
proportion of angles strictly above, respectively strictly below, `α` among all
`3 (n choose 3)` angles of `n` points with no three collinear.

Main statements: `explicit_bounds`, `two_sided`, `two_orders`, `log_F_limit`,
`G_constants`, and `theorem6_points` with `theorem6_limit`.
-/

open Filter Finset
open scoped Classical Topology Real

namespace ConwayCroftAngles

/-! ## The theorem -/

/-- Elementary inequalities for the integer `k = ⌈π/ε⌉`. -/
lemma ceil_facts {ε : ℝ} (hε : 0 < ε) (hε3 : ε < π / 3) {k : ℕ} (hk : k = ⌈π / ε⌉₊) :
    4 ≤ k ∧ π / ε ≤ k ∧ (k : ℝ) < π / ε + 1 ∧ π / k ≤ ε ∧ ε < π / ((k - 1 : ℕ) : ℝ) := by
  have ht : 3 < π / ε := by
    rw [lt_div_iff₀ hε]; linarith
  have h1 : π / ε ≤ k := hk ▸ Nat.le_ceil _
  have h2 : (k : ℝ) < π / ε + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have h4 : 4 ≤ k := by
    have : (3 : ℝ) < k := ht.trans_le h1
    exact_mod_cast this
  have hk0 : (0 : ℝ) < k := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast h4
    linarith
  refine ⟨h4, h1, h2, ?_, ?_⟩
  · rw [div_le_iff₀ hk0]
    rw [div_le_iff₀ hε] at h1
    linarith
  · have h5 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h6 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ k := by exact_mod_cast h4
      linarith
    rw [h5, lt_div_iff₀ h6, mul_comm, ← lt_div_iff₀ hε]
    linarith

/-- The four explicit bounds, with `k = ⌈π/ε⌉`, `s = k - 1` and `M = 2^k`. -/
theorem explicit_bounds {ε : ℝ} (hε : 0 < ε) (hε3 : ε < π / 3) :
    let k := ⌈π / ε⌉₊
    let s := k - 1
    let M := 2 ^ k
    (1 / (3 * (M.choose 2 : ℝ)) ≤ F (π - ε) ∧ F (π - ε) ≤ 16 / 3 / (4 : ℝ) ^ k) ∧
      (1 / (2 * k) + k / 6 * Real.sin (π / (2 * k)) ^ 2 ≤ G ε ∧
        G ε ≤ 1 / s - 1 / (3 * (s : ℝ) ^ 2)) := by
  intro k s M
  obtain ⟨h4, -, -, hkε, hεs⟩ := ceil_facts hε hε3 (k := k) rfl
  have hs : 2 ≤ s := by omega
  refine ⟨⟨F_lower (by omega) hkε, ?_⟩, G_lower (by omega) hkε, G_upper_of_lt hs hε hεs⟩
  refine (F_upper_of_lt hs hε hεs).trans (le_of_eq ?_)
  obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e1 : s - 1 = j := by omega
  have e2 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e1, e2, hj, pow_add]
  field_simp
  ring

/-- The two orders with explicit constants, for `t = π/ε`. -/
theorem two_sided {ε : ℝ} (hε : 0 < ε) (hε3 : ε < π / 3) :
    (1 / 6 * (4 : ℝ) ^ (-(π / ε)) ≤ F (π - ε) ∧
        F (π - ε) ≤ 16 / 3 * (4 : ℝ) ^ (-(π / ε))) ∧
      (ε / (2 * π) ≤ G ε ∧ G ε ≤ 3 * ε / (2 * π)) := by
  obtain ⟨⟨F1, F2⟩, G1, G2⟩ := explicit_bounds hε hε3
  set k := ⌈π / ε⌉₊ with hk
  obtain ⟨h4, h1, h2, -, -⟩ := ceil_facts hε hε3 hk
  have h4' : (4 : ℝ) ≤ k := by exact_mod_cast h4
  have hk0 : (0 : ℝ) < k := by linarith
  have hpow : (4 : ℝ) ^ (-(k : ℝ)) = ((4 : ℝ) ^ k)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hlo : (4 : ℝ) ^ (-(π / ε)) / 4 ≤ ((4 : ℝ) ^ k)⁻¹ := by
    rw [← hpow]
    have : (4 : ℝ) ^ (-(π / ε)) / 4 = (4 : ℝ) ^ (-(π / ε) - 1) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hhi : ((4 : ℝ) ^ k)⁻¹ ≤ (4 : ℝ) ^ (-(π / ε)) := by
    rw [← hpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hε' : ε = π / (π / ε) := by
    have := Real.pi_pos
    field_simp
  set t := π / ε with ht
  have ht3 : 3 < t := by
    rw [ht, lt_div_iff₀ hε]; linarith
  have ht0 : 0 < t := by linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine le_trans ?_ F1
    set P := (4 : ℝ) ^ k with hP
    have hP0 : 0 < P := by positivity
    have e : ((2 ^ k).choose 2 : ℝ) = ((2 : ℝ) ^ k) * ((2 : ℝ) ^ k - 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; rfl
    have e4 : P = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [hP, ← mul_pow]; norm_num
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hC : 0 < ((2 ^ k).choose 2 : ℝ) := by
      rw [e]; nlinarith
    have h3 : 3 * ((2 ^ k).choose 2 : ℝ) ≤ 3 / 2 * P := by
      rw [e, e4]; nlinarith
    have h5 : 1 / (3 / 2 * P) ≤ 1 / (3 * ((2 ^ k).choose 2 : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) h3
    refine le_trans ?_ h5
    have h6 : 1 / (3 / 2 * P) = 2 / 3 * P⁻¹ := by field_simp
    rw [h6]
    linarith
  · refine F2.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hhi (by norm_num)
  · refine le_trans ?_ G1
    have hsin : 1 / (k : ℝ) ≤ Real.sin (π / (2 * k)) := by
      have h := Real.mul_le_sin (x := π / (2 * k)) (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith))
      refine le_trans (le_of_eq ?_) h
      have := Real.pi_pos
      field_simp
    have hsin2 := pow_le_pow_left₀ (by positivity) hsin 2
    have h7 : 2 / (3 * (k : ℝ)) ≤
        1 / (2 * k) + k / 6 * Real.sin (π / (2 * k)) ^ 2 := by
      refine le_trans (le_of_eq ?_)
        (add_le_add_right (mul_le_mul_of_nonneg_left hsin2 (by positivity)) _)
      field_simp
      ring
    refine le_trans ?_ h7
    have h8 : ε / (2 * π) = 1 / (2 * t) := by
      rw [ht]; have := Real.pi_pos; field_simp
    rw [h8, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · refine G2.trans ?_
    have h5 : (((k - 1 : ℕ)) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h8 : 3 * ε / (2 * π) = 1 / (2 * t / 3) := by
      rw [ht]; have := Real.pi_pos; field_simp
    have h9 : 1 / (((k - 1 : ℕ)) : ℝ) ≤ 1 / (2 * t / 3) := by
      rw [h5]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [h8]
    have : (0 : ℝ) ≤ 1 / (3 * (((k - 1 : ℕ)) : ℝ) ^ 2) := by positivity
    linarith

/-- The statement of the two orders, with common constants. -/
theorem two_orders :
    ∃ F G : ℝ → ℝ,
      (∀ α : ℝ, 0 < α → α < Real.pi →
        IsLimitOfMinima (fun θ => α < θ) (F α) ∧
        IsLimitOfMinima (fun θ => θ < α) (G α)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ ε : ℝ, 0 < ε → ε < Real.pi / 3 →
          c * Real.rpow 4 (-(Real.pi / ε)) ≤ F (Real.pi - ε) ∧
          F (Real.pi - ε) ≤ C * Real.rpow 4 (-(Real.pi / ε)) ∧
          c * ε ≤ G ε ∧ G ε ≤ C * ε := by
  refine ⟨ConwayCroftAngles.F, ConwayCroftAngles.G, fun α _ _ =>
    ⟨isLimitOfMinima_limFrac _, isLimitOfMinima_limFrac _⟩,
    1 / (2 * π), 16 / 3, by positivity, by norm_num, fun ε hε hε3 => ?_⟩
  obtain ⟨⟨F1, F2⟩, G1, G2⟩ := two_sided hε hε3
  have hπ := Real.pi_gt_three
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ (-(π / ε)) := Real.rpow_nonneg (by norm_num) _
  have hc : 1 / (2 * π) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  simp only [Real.rpow_eq_pow]
  refine ⟨(mul_le_mul_of_nonneg_right hc h4).trans F1, F2, le_trans (le_of_eq (by ring)) G1,
    G2.trans ?_⟩
  have e : 3 * ε / (2 * π) = 3 / (2 * π) * ε := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hε.le
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ## Consequences: the logarithmic rate and the constants for small angles -/

theorem log_F_limit :
    Tendsto (fun ε => ε * Real.log (F (π - ε))) (𝓝[>] 0) (𝓝 (-(π * Real.log 4))) := by
  have key : ∀ ε, 0 < ε → ε < π / 3 →
      ε * Real.log (1 / 6) - π * Real.log 4 ≤ ε * Real.log (F (π - ε)) ∧
      ε * Real.log (F (π - ε)) ≤ ε * Real.log (16 / 3) - π * Real.log 4 := by
    intro ε hε hε3
    obtain ⟨⟨F1, F2⟩, -⟩ := two_sided hε hε3
    have h4 : (0 : ℝ) < (4 : ℝ) ^ (-(π / ε)) := Real.rpow_pos_of_pos (by norm_num) _
    have e : ∀ c : ℝ, 0 < c → ε * Real.log (c * (4 : ℝ) ^ (-(π / ε))) =
        ε * Real.log c - π * Real.log 4 := by
      intro c hc
      rw [Real.log_mul hc.ne' h4.ne', Real.log_rpow (by norm_num)]
      field_simp
      ring
    have l0 : 0 < 1 / 6 * (4 : ℝ) ^ (-(π / ε)) := by positivity
    constructor
    · rw [← e _ (by norm_num)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log l0 F1) hε.le
    · rw [← e _ (by norm_num)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (l0.trans_le F1) F2) hε.le
  have lim : ∀ c : ℝ, Tendsto (fun ε : ℝ => ε * c - π * Real.log 4) (𝓝[>] 0)
      (𝓝 (-(π * Real.log 4))) := by
    intro c
    have : Tendsto (fun ε : ℝ => ε * c - π * Real.log 4) (𝓝 0) (𝓝 (0 * c - π * Real.log 4)) :=
      ((continuous_id.mul continuous_const).sub continuous_const).tendsto 0
    rw [zero_mul, zero_sub] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < π / 3 := by
    have h : ∀ᶠ ε : ℝ in 𝓝 0, ε < π / 3 := eventually_lt_nhds (by positivity)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with ε h1 h2
    exact ⟨h1, h2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (Real.log (1 / 6)))
    (lim (Real.log (16 / 3))) ?_ ?_
  · filter_upwards [ev] with ε h using (key ε h.1 h.2).1
  · filter_upwards [ev] with ε h using (key ε h.1 h.2).2

/-- For every `δ > 0`, `1/2 + π²/24 - δ ≤ π G(ε)/ε ≤ 1 + δ` for all small enough `ε > 0`. -/
theorem G_constants {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 / 2 + π ^ 2 / 24 - δ ≤ π * G ε / ε ∧ π * G ε / ε ≤ 1 + δ := by
  have htop : Tendsto (fun ε : ℝ => π / ε) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop Real.pi_pos
  have hk : Tendsto (fun ε : ℝ => (⌈π / ε⌉₊ : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp htop)
  -- the ratio `(π/ε)/k` tends to one
  have hr : Tendsto (fun ε : ℝ => (π / ε) / (⌈π / ε⌉₊ : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun ε : ℝ => 1 - (⌈π / ε⌉₊ : ℝ)⁻¹) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      (tendsto_inv_atTop_zero.comp hk).const_sub 1
    rw [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hk.eventually_gt_atTop 0] with ε (hε : 0 < ε) h0
      have h2 := Nat.ceil_lt_add_one (R := ℝ) (show 0 ≤ π / ε by positivity)
      rw [le_div_iff₀ h0, sub_mul, one_mul, inv_mul_cancel₀ h0.ne']
      linarith
    · filter_upwards [hk.eventually_gt_atTop 0] with ε h0
      exact (div_le_one h0).2 (Nat.le_ceil _)
  -- `k sin(π/(2k))` tends to `π/2`
  have hsinc : Tendsto (fun ε : ℝ => (⌈π / ε⌉₊ : ℝ) * Real.sin (π / (2 * (⌈π / ε⌉₊ : ℝ))))
      (𝓝[>] 0) (𝓝 (π / 2)) := by
    have h0 : Tendsto (fun ε : ℝ => π / (2 * (⌈π / ε⌉₊ : ℝ))) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact Tendsto.div_atTop tendsto_const_nhds (hk.const_mul_atTop two_pos)
      · filter_upwards [hk.eventually_gt_atTop 0] with ε h
        have := Real.pi_pos
        exact (show (0 : ℝ) < π / (2 * (⌈π / ε⌉₊ : ℝ)) by positivity).ne'
    have h1 : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      have := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simp only [zero_add, Real.sin_zero, sub_zero, smul_eq_mul, Real.cos_zero] at this
      refine this.congr fun x => ?_
      rw [div_eq_inv_mul]
    have h2 := (h1.comp h0).const_mul (π / 2)
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [hk.eventually_gt_atTop 0] with ε h
    have := Real.pi_pos
    simp only [Function.comp]
    field_simp
  have hlow : Tendsto (fun ε : ℝ => (π / ε) / (⌈π / ε⌉₊ : ℝ) *
      (1 / 2 + ((⌈π / ε⌉₊ : ℝ) * Real.sin (π / (2 * (⌈π / ε⌉₊ : ℝ)))) ^ 2 / 6))
      (𝓝[>] 0) (𝓝 (1 * (1 / 2 + (π / 2) ^ 2 / 6))) :=
    hr.mul (((hsinc.pow 2).div_const 6).const_add _)
  have e : 1 * (1 / 2 + (π / 2) ^ 2 / 6) = 1 / 2 + π ^ 2 / 24 := by ring
  rw [e] at hlow
  have hup : Tendsto (fun ε : ℝ => (π / ε) / (π / ε - 1)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun ε : ℝ => 1 + (π / ε - 1)⁻¹) (𝓝[>] 0) (𝓝 (1 + 0)) := by
      refine (tendsto_inv_atTop_zero.comp ?_).const_add 1
      exact tendsto_atTop_add_const_right _ (-1) htop
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [htop.eventually_gt_atTop 1] with ε h
    have : π / ε - 1 ≠ 0 := (sub_pos.2 h).ne'
    rw [eq_div_iff this, add_mul, inv_mul_cancel₀ this]
    ring
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < π / 3 := by
    have h : ∀ᶠ ε : ℝ in 𝓝 0, ε < π / 3 := eventually_lt_nhds (by positivity)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with ε h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [ev, hlow.eventually_const_le (show 1 / 2 + π ^ 2 / 24 - δ <
    1 / 2 + π ^ 2 / 24 by linarith), hup.eventually_le_const (show (1 : ℝ) < 1 + δ by linarith)]
    with ε hε h1 h2
  obtain ⟨-, G1, G2⟩ := explicit_bounds hε.1 hε.2
  obtain ⟨h4, c1, c2, -, -⟩ := ceil_facts hε.1 hε.2 rfl
  set k := ⌈π / ε⌉₊ with hk'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hG : π * G ε / ε = π / ε * G ε := by ring
  have ht : 0 ≤ π / ε := by
    have := hε.1
    positivity
  have ht3 : 3 < π / ε := by
    rw [lt_div_iff₀ hε.1]; linarith [hε.2]
  rw [hG]
  constructor
  · refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left G1 ht))
    field_simp
  · refine le_trans ?_ h2
    have h5 : (((k - 1 : ℕ)) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h6 : G ε ≤ 1 / (π / ε - 1) := by
      refine G2.trans ?_
      have h7 : 1 / (((k - 1 : ℕ)) : ℝ) ≤ 1 / (π / ε - 1) := by
        rw [h5]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have : (0 : ℝ) ≤ 1 / (3 * (((k - 1 : ℕ)) : ℝ) ^ 2) := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_left h6 ht).trans (le_of_eq ?_)
    rw [mul_one_div]

/-! ## The printed Theorem 6 of Conway, Croft, Erdős and Guy, read in radians -/

/-- For every integer `h ≥ 2` there are `2^(2h)` points with no three collinear and no angle
above `π - 1/h`, although `log₂ n = 2h > h`. -/
theorem theorem6_points {h : ℕ} (hh : 2 ≤ h) :
    ∃ P : Finset Plane, P.card = 2 ^ (2 * h) ∧ noThreeCollinear P ∧
      angleCount P (fun θ => π - 1 / h < θ) = 0 := by
  have h0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hε : (1 : ℝ) / h < π / ((2 * h + 1 : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ h0 (by positivity)]
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    push_cast
    nlinarith [Real.pi_gt_three]
  obtain ⟨Q, h1, h2, h3⟩ := construction (s := 2 * h + 1) (by omega) (by positivity) hε 1
  rw [show 2 * h + 1 - 1 = 2 * h by omega] at h1 h3
  refine ⟨Q.image e, ?_, (noThreeCollinear_image Q).2 h2, ?_⟩
  · rw [card_image_of_injective _ e.injective, h1, mul_one]
  · rw [angleCount_image]
    rw [Nat.choose_eq_zero_of_lt (by norm_num), mul_zero] at h3
    exact Nat.le_zero.1 h3

/-- `F(π - 1/h) ≤ 1/(3·16^h) < 2/8^h`, against the printed bound `F(π - ε) ≥ 2/8^(1/ε)`. -/
theorem theorem6_limit {h : ℕ} (hh : 2 ≤ h) :
    F (π - 1 / h) ≤ 1 / (3 * (16 : ℝ) ^ h) ∧
      1 / (3 * (16 : ℝ) ^ h) < 2 / (8 : ℝ) ^ h := by
  have h0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hε : (1 : ℝ) / h < π / ((2 * h + 1 : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ h0 (by positivity)]
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    push_cast
    nlinarith [Real.pi_gt_three]
  constructor
  · refine (F_upper_of_lt (s := 2 * h + 1) (by omega) (by positivity) hε).trans (le_of_eq ?_)
    rw [show 2 * h + 1 - 1 = 2 * h by omega, ← pow_mul,
      show 2 * h * 2 = 4 * h by ring, pow_mul]
    norm_num
  · have h8 : (8 : ℝ) ^ h ≤ 16 ^ h := pow_le_pow_left₀ (by norm_num) (by norm_num) h
    have p8 : (0 : ℝ) < 8 ^ h := by positivity
    rw [div_lt_div_iff₀ (by positivity) p8]
    linarith

/-! ### Remarks of the written pages -/

/-- PROOF: "the lower bound for F exceeds (2/3)4^{-k}". -/
lemma F_lower_exceeds {k : ℕ} (hk : 0 < k) :
    2 / 3 / (4 : ℝ) ^ k < 1 / (3 * ((2 ^ k).choose 2 : ℝ)) := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have e : ((2 ^ k).choose 2 : ℝ) = ((2 : ℝ) ^ k) * ((2 : ℝ) ^ k - 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; rfl
  have e4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  have hC : 0 < ((2 ^ k).choose 2 : ℝ) := by rw [e]; nlinarith
  rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity), e, e4]
  nlinarith

/-- REVIEW: the recurrence bound `8/27 · 4^{-k}` (a consequence of the stronger bound). -/
lemma F_recurrence_bound {ε : ℝ} (hε : 0 < ε) (hε3 : ε < π / 3) :
    8 / 27 / (4 : ℝ) ^ ⌈π / ε⌉₊ < F (π - ε) := by
  obtain ⟨⟨F1, -⟩, -⟩ := explicit_bounds hε hε3
  obtain ⟨h4, -⟩ := ceil_facts hε hε3 rfl
  have h := F_lower_exceeds (k := ⌈π / ε⌉₊) (by omega)
  refine lt_of_lt_of_le (lt_trans ?_ h) F1
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

/-- PROOF and REVIEW: `2/(3k) ≤` lower bound for `G`. -/
lemma G_two_thirds {ε : ℝ} (hε : 0 < ε) (hε3 : ε < π / 3) :
    2 / (3 * (⌈π / ε⌉₊ : ℝ)) ≤ G ε := by
  obtain ⟨-, G1, -⟩ := explicit_bounds hε hε3
  obtain ⟨h4, -⟩ := ceil_facts hε hε3 rfl
  set k := ⌈π / ε⌉₊
  have h4' : (4 : ℝ) ≤ k := by exact_mod_cast h4
  have hsin : 1 / (k : ℝ) ≤ Real.sin (π / (2 * k)) := by
    have h := Real.mul_le_sin (x := π / (2 * k)) (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith))
    refine le_trans (le_of_eq ?_) h
    have := Real.pi_pos
    field_simp
  have hsin2 := pow_le_pow_left₀ (by positivity) hsin 2
  refine le_trans (le_trans (le_of_eq ?_)
    (add_le_add_right (mul_le_mul_of_nonneg_left hsin2 (by positivity)) _)) G1
  have : (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- REVIEW: the sector estimate `G ≥ 1/⌈2π/ε⌉`, for `ε < π/3`. -/
lemma G_sector {ε : ℝ} (hε : 0 < ε) (hε3 : ε < π / 3) :
    1 / (⌈2 * π / ε⌉₊ : ℝ) ≤ G ε := by
  obtain ⟨h4, h1, h2, -⟩ := ceil_facts hε hε3 rfl
  refine le_trans ?_ (G_two_thirds hε hε3)
  set k := ⌈π / ε⌉₊
  have h4' : (4 : ℝ) ≤ k := by exact_mod_cast h4
  have hr : 2 * π / ε ≤ (⌈2 * π / ε⌉₊ : ℝ) := Nat.le_ceil _
  have e : 2 * π / ε = 2 * (π / ε) := by ring
  rw [e] at hr ⊢
  have h3 : (0 : ℝ) < (⌈2 * (π / ε)⌉₊ : ℝ) := by
    refine lt_of_lt_of_le ?_ hr
    have := Real.pi_pos; positivity
  rw [div_le_div_iff₀ h3 (by positivity)]
  linarith

/-- REVIEW: the regular polygon estimate `G ≤ 2ε/π`, for `ε < π/3`. -/
lemma G_polygon {ε : ℝ} (hε : 0 < ε) (hε3 : ε < π / 3) : G ε ≤ 2 * ε / π := by
  obtain ⟨-, -, h⟩ := two_sided hε hε3
  refine h.trans ?_
  have := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hε (mul_pos this this)]

/-- PROOF: the `liminf` / `limsup` form. -/
lemma G_liminf_limsup :
    1 / 2 + π ^ 2 / 24 ≤ liminf (fun ε => π * G ε / ε) (𝓝[>] 0) ∧
      liminf (fun ε => π * G ε / ε) (𝓝[>] 0) ≤ limsup (fun ε => π * G ε / ε) (𝓝[>] 0) ∧
      limsup (fun ε => π * G ε / ε) (𝓝[>] 0) ≤ 1 := by
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun ε => π * G ε / ε) :=
    isBoundedUnder_of_eventually_le (a := 1 + 1) ((G_constants one_pos).mono fun _ h => h.2)
  have hb' : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (fun ε => π * G ε / ε) :=
    isBoundedUnder_of_eventually_ge (a := 1 / 2 + π ^ 2 / 24 - 1)
      ((G_constants one_pos).mono fun _ h => h.1)
  refine ⟨?_, liminf_le_limsup hb hb', ?_⟩
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := le_liminf_of_le hb.isCoboundedUnder_ge ((G_constants hδ).mono fun _ h => h.1)
    linarith
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    exact limsup_le_of_le hb'.isCoboundedUnder_le ((G_constants hδ).mono fun _ h => h.2)

/-- REVIEW: the error in `log F(π-ε) + (π/ε) log 4` stays bounded. -/
lemma log_error_bounded :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < π / 3 →
      |Real.log (F (π - ε)) + π / ε * Real.log 4| ≤ C := by
  refine ⟨max |Real.log (1 / 6)| |Real.log (16 / 3)|, fun ε hε hε3 => ?_⟩
  obtain ⟨⟨F1, F2⟩, -⟩ := two_sided hε hε3
  have h4 : (0 : ℝ) < (4 : ℝ) ^ (-(π / ε)) := Real.rpow_pos_of_pos (by norm_num) _
  have e : ∀ c : ℝ, 0 < c → Real.log (c * (4 : ℝ) ^ (-(π / ε))) =
      Real.log c - π / ε * Real.log 4 := by
    intro c hc
    rw [Real.log_mul hc.ne' h4.ne', Real.log_rpow (by norm_num)]; ring
  have l0 : 0 < 1 / 6 * (4 : ℝ) ^ (-(π / ε)) := by positivity
  have a := Real.log_le_log l0 F1
  have b := Real.log_le_log (l0.trans_le F1) F2
  rw [e _ (by norm_num)] at a b
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log (1 / 6))
    have := le_max_left |Real.log (1 / 6)| |Real.log (16 / 3)|
    linarith
  · have := le_abs_self (Real.log (16 / 3))
    have := le_max_right |Real.log (1 / 6)| |Real.log (16 / 3)|
    linarith

/-- PROOF: de Caen's bound for the large-angle count of a point set itself. -/
lemma large_count_bound {k : ℕ} (hk : 0 < k) {ε : ℝ} (hkε : π / k ≤ ε) (P : Finset ℂ)
    (hP : 2 ^ k < P.card) :
    ((P.card : ℝ) - (2 ^ k : ℕ)) / ((P.card : ℝ) - 2) / ((2 ^ k).choose 2 : ℝ) ≤
      (cnt (fun θ => π - ε < θ) P : ℝ) / (P.card.choose 3 : ℝ) := by
  set p : ℝ → Prop := fun θ => π - ε < θ
  set B := (P.powersetCard 3).filter (fun T => w p T ≠ 0) with hB
  have h1 := deCaen P B (2 ^ k) (two_le_two_pow hk) hP
    (fun T hT => by
      have := mem_powersetCard.1 (mem_filter.1 hT).1
      exact ⟨this.2, this.1⟩)
    (fun S hS hg => by
      refine card_le_two_pow hk hkε S fun T hT h3 => ?_
      by_contra h
      exact hg T (mem_filter.2 ⟨mem_powersetCard.2 ⟨hT.trans hS, h3⟩, h⟩) hT)
  have h2 : B.card ≤ cnt p P := by
    rw [card_eq_sum_ones]
    refine (sum_le_sum fun T hT => ?_).trans
      (sum_le_sum_of_subset (s := B) (filter_subset _ _))
    exact Nat.one_le_iff_ne_zero.2 (mem_filter.1 hT).2
  refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast h2

/-- REVIEW: in the triangle `(0,0), (a,a²), (1,0)` the middle angle tends to `π`. -/
lemma thin_triangle :
    Tendsto (fun a : ℝ => EuclideanGeometry.angle (0 : ℂ) ⟨a, a ^ 2⟩ 1) (𝓝[>] 0) (𝓝 π) := by
  have key : ∀ᶠ a : ℝ in 𝓝[>] 0, EuclideanGeometry.angle (0 : ℂ) ⟨a, a ^ 2⟩ 1 =
      InnerProductGeometry.angle (⟨-1, -a⟩ : ℂ) ⟨1 - a, -a ^ 2⟩ := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have e1 : (0 : ℂ) - ⟨a, a ^ 2⟩ = a • (⟨-1, -a⟩ : ℂ) := by
      apply Complex.ext
      · simp
      · simp; ring
    have e2 : (1 : ℂ) - ⟨a, a ^ 2⟩ = ⟨1 - a, -a ^ 2⟩ := by
      apply Complex.ext <;> simp
    rw [angle_def, e1, e2, InnerProductGeometry.angle_smul_left_of_pos _ _ ha]
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have h1 : (⟨-1, -0⟩ : ℂ) = -1 := by apply Complex.ext <;> simp
  have h2 : (⟨1 - 0, -0 ^ 2⟩ : ℂ) = 1 := by apply Complex.ext <;> simp
  have c1 : Continuous fun a : ℝ => (⟨-1, -a⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_neg)
  have c2 : Continuous fun a : ℝ => (⟨1 - a, -a ^ 2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.sub continuous_id).prodMk (continuous_pow 2).neg)
  have hpt : Tendsto (fun a : ℝ => ((⟨-1, -a⟩ : ℂ), (⟨1 - a, -a ^ 2⟩ : ℂ))) (𝓝 0)
      (𝓝 ((-1 : ℂ), (1 : ℂ))) := by
    have := (c1.prodMk c2).tendsto 0
    rwa [h1, h2] at this
  have hang := (InnerProductGeometry.continuousAt_angle (x := ((-1 : ℂ), (1 : ℂ)))
    (by simp) (by simp)).tendsto.comp hpt
  dsimp only at hang
  rw [InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_self one_ne_zero,
    sub_zero] at hang
  exact hang.mono_left nhdsWithin_le_nhds

/-- REVIEW: the limiting fraction of triples with a repeated cloud is `3/q - 2/q²`. -/
lemma repeated_cloud {q : ℕ} (hq : 0 < q) :
    Tendsto (fun m : ℕ => (((q * m).choose 3 : ℝ) - (q.choose 3 : ℝ) * (m : ℝ) ^ 3) /
      ((q * m).choose 3 : ℝ)) atTop (𝓝 (3 / q - 2 / (q : ℝ) ^ 2)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h := ((tendsto_natDiv 0 (1 / q)).mul (tendsto_natDiv 0 (2 / q))).const_mul
    (((q : ℝ) - 1) * ((q : ℝ) - 2) / (q : ℝ) ^ 2) |>.const_sub 1
  have e : 1 - ((q : ℝ) - 1) * ((q : ℝ) - 2) / (q : ℝ) ^ 2 * (1 * 1) =
      3 / q - 2 / (q : ℝ) ^ 2 := by
    field_simp
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hqm : (m : ℝ) ≤ q * m := le_mul_of_one_le_left (by positivity) hq1
  have a : (q : ℝ) * m - 1 ≠ 0 := (show (0 : ℝ) < q * m - 1 by linarith).ne'
  have b : (q : ℝ) * m - 2 ≠ 0 := (show (0 : ℝ) < q * m - 2 by linarith).ne'
  have m0 : (m : ℝ) ≠ 0 := by positivity
  have q0 : (q : ℝ) ≠ 0 := hq0.ne'
  have c : (m : ℝ) - 1 / q = (q * m - 1) / q := by field_simp
  have d : (m : ℝ) - 2 / q = (q * m - 2) / q := by field_simp
  rw [c, d, choose_three_cast, choose_three_cast, Nat.cast_mul]
  field_simp
  ring

end ConwayCroftAngles
