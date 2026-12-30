import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Stirling's expansion of `log Γ` with a signed remainder

For every real `z > 0` the remainder after the `B₁₆` term lies between `0` and the `B₁₈` term.
-/

namespace LyonGammaMedian

open Real Filter Topology Finset

/-- Binet's function. -/
noncomputable def mu (z : ℝ) : ℝ := log (Gamma z) - ((z - 1 / 2) * log z - z + log (2 * π) / 2)

/-- `B_{2k}/(2k(2k-1))` for `k = 1, …, 9`. -/
noncomputable def stirlingCoeff : ℕ → ℝ
  | 0 => 1 / 12
  | 1 => -1 / 360
  | 2 => 1 / 1260
  | 3 => -1 / 1680
  | 4 => 1 / 1188
  | 5 => -691 / 360360
  | 6 => 1 / 156
  | 7 => -3617 / 122400
  | 8 => 43867 / 244188
  | _ => 0

noncomputable def S (K : ℕ) (z : ℝ) : ℝ := ∑ k ∈ range K, stirlingCoeff k * z⁻¹ ^ (2 * k + 1)

noncomputable def S1 (K : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range K, stirlingCoeff k * -(2 * k + 1) * z⁻¹ ^ (2 * k + 2)

noncomputable def S2 (K : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range K, stirlingCoeff k * ((2 * k + 1) * (2 * k + 2)) * z⁻¹ ^ (2 * k + 3)

lemma hasDerivAt_inv_pow (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun z => z⁻¹ ^ (n + 1)) (-(n + 1) * z⁻¹ ^ (n + 2)) z := by
  refine ((hasDerivAt_inv hz).pow (n + 1)).congr_deriv ?_
  rw [Nat.add_sub_cancel]
  push_cast
  rw [← inv_pow z 2, pow_add z⁻¹ n 2]
  ring

lemma hasDerivAt_S (K : ℕ) {z : ℝ} (hz : z ≠ 0) : HasDerivAt (S K) (S1 K z) z := by
  unfold S S1
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  refine ((hasDerivAt_inv_pow (2 * k) hz).const_mul (stirlingCoeff k)).congr_deriv ?_
  push_cast; ring

lemma hasDerivAt_S1 (K : ℕ) {z : ℝ} (hz : z ≠ 0) : HasDerivAt (S1 K) (S2 K z) z := by
  unfold S1 S2
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  refine ((hasDerivAt_inv_pow (2 * k + 1) hz).const_mul
    (stirlingCoeff k * -(2 * k + 1))).congr_deriv ?_
  rw [show 2 * k + 1 + 2 = 2 * k + 3 from rfl]; push_cast; ring

lemma tendsto_invpow_sum (K : ℕ) (a : ℕ → ℝ) (e : ℕ → ℕ) (he : ∀ k, e k ≠ 0) :
    Tendsto (fun z : ℝ => ∑ k ∈ range K, a k * z⁻¹ ^ e k) atTop (𝓝 0) := by
  have := tendsto_finsetSum (range K) (fun k (_ : k ∈ range K) =>
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (e k)).const_mul (a k))
  simpa [zero_pow (he _)] using this

lemma tendsto_S (K : ℕ) : Tendsto (S K) atTop (𝓝 0) :=
  tendsto_invpow_sum K _ _ (fun _ => by omega)
lemma tendsto_S1 (K : ℕ) : Tendsto (S1 K) atTop (𝓝 0) :=
  tendsto_invpow_sum K _ _ (fun _ => by omega)

/-- `μ(z) - μ(z+1)`. -/
noncomputable def dmu (z : ℝ) : ℝ := (z + 1 / 2) * (log (z + 1) - log z) - 1

lemma mu_sub {z : ℝ} (hz : 0 < z) : mu z - mu (z + 1) = dmu z := by
  have h : log (Gamma (z + 1)) = log z + log (Gamma z) := by
    rw [Gamma_add_one hz.ne', log_mul hz.ne' (Gamma_pos_of_pos hz).ne']
  unfold mu dmu; rw [h]; ring

noncomputable def D (K : ℕ) (z : ℝ) : ℝ := dmu z - (S K z - S K (z + 1))
noncomputable def D1 (K : ℕ) (z : ℝ) : ℝ :=
  log (z + 1) - log z + (z + 1 / 2) * ((z + 1)⁻¹ - z⁻¹) - (S1 K z - S1 K (z + 1))
noncomputable def D2 (K : ℕ) (z : ℝ) : ℝ :=
  1 / (2 * z ^ 2 * (z + 1) ^ 2) - (S2 K z - S2 K (z + 1))

lemma hasDerivAt_D (K : ℕ) {z : ℝ} (hz : 0 < z) : HasDerivAt (D K) (D1 K z) z := by
  have h1 : z + 1 ≠ 0 := by positivity
  have s := (hasDerivAt_S K hz.ne').sub ((hasDerivAt_S K h1).comp_add_const z 1)
  have l := (((hasDerivAt_id z).add_const 1).log h1).sub ((hasDerivAt_id z).log hz.ne')
  have := ((((hasDerivAt_id z).add_const (1/2)).mul l).sub_const 1).sub s
  refine this.congr_deriv ?_
  unfold D1; simp only [id, Pi.sub_apply]; field_simp

lemma hasDerivAt_D1 (K : ℕ) {z : ℝ} (hz : 0 < z) : HasDerivAt (D1 K) (D2 K z) z := by
  have h1 : z + 1 ≠ 0 := by positivity
  have s := (hasDerivAt_S1 K hz.ne').sub ((hasDerivAt_S1 K h1).comp_add_const z 1)
  have l := (((hasDerivAt_id z).add_const 1).log h1).sub ((hasDerivAt_id z).log hz.ne')
  have i := (((hasDerivAt_id z).add_const 1).inv h1).sub (hasDerivAt_inv hz.ne')
  have := (l.add (((hasDerivAt_id z).add_const (1/2)).mul i)).sub s
  refine this.congr_deriv ?_
  unfold D2; simp only [id, Pi.sub_apply, Pi.inv_apply]; have := hz.ne'; field_simp; ring

lemma tendsto_log_succ : Tendsto (fun z : ℝ => log (z + 1) - log z) atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => log (1 + z⁻¹)) atTop (𝓝 (log (1 + 0))) :=
    (tendsto_inv_atTop_zero.const_add 1).log (by norm_num)
  rw [add_zero, log_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  have h1 : z + 1 ≠ 0 := by positivity
  rw [← log_div h1 hz.ne']
  congr 1; have := hz.ne'; field_simp

lemma tendsto_mul_log_succ :
    Tendsto (fun z : ℝ => (z + 1 / 2) * (log (z + 1) - log z)) atTop (𝓝 1) := by
  have a : Tendsto (fun z : ℝ => z * log (1 + 1 / z)) atTop (𝓝 1) := by
    have lo : Tendsto (fun z : ℝ => 1 - (z + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_id)).const_sub 1
    rw [sub_zero] at lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
    all_goals
      filter_upwards [eventually_gt_atTop 0] with z hz
      have h1 : 0 < 1 + 1 / z := by positivity
    · have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h1) hz.le
      have e : z * (1 - (1 + 1 / z)⁻¹) = 1 - (z + 1)⁻¹ := by
        have : z + 1 ≠ 0 := by positivity
        have := hz.ne'; field_simp; ring
      linarith
    · have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h1) hz.le
      have e : z * (1 + 1 / z - 1) = 1 := by have := hz.ne'; field_simp; ring
      linarith
  have := a.add (tendsto_log_succ.const_mul (1/2))
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  have h1 : z + 1 ≠ 0 := by positivity
  have e : log (1 + 1 / z) = log (z + 1) - log z := by
    rw [← log_div h1 hz.ne']; congr 1; have := hz.ne'; field_simp
  rw [e]; ring

lemma tendsto_shift {f : ℝ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun z => f z - f (z + 1)) atTop (𝓝 0) := by
  have := h.sub (h.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id))
  rwa [sub_zero] at this

lemma tendsto_D (K : ℕ) : Tendsto (D K) atTop (𝓝 0) := by
  have := (tendsto_mul_log_succ.sub_const 1).sub (tendsto_shift (tendsto_S K))
  rwa [sub_self, sub_zero] at this

lemma tendsto_D1 (K : ℕ) : Tendsto (D1 K) atTop (𝓝 0) := by
  have i : Tendsto (fun z : ℝ => (z + 1 / 2) * ((z + 1)⁻¹ - z⁻¹)) atTop (𝓝 0) := by
    have i0 := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have i1 : Tendsto (fun z : ℝ => (z + 1)⁻¹) atTop (𝓝 0) :=
      i0.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    have := (i1.const_mul (-1)).add ((i1.sub i0).const_mul (1/2))
    simp only [sub_zero, mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with z hz
    have h1 : z + 1 ≠ 0 := by positivity
    have := hz.ne'; field_simp; ring
  have := (tendsto_log_succ.add i).sub (tendsto_shift (tendsto_S1 K))
  rwa [add_zero, sub_zero] at this

lemma nonpos_of_deriv_nonneg {f f' : ℝ → ℝ} (hd : ∀ z, 0 < z → HasDerivAt f (f' z) z)
    (h0 : ∀ z, 0 < z → 0 ≤ f' z) (ht : Tendsto f atTop (𝓝 0)) {z : ℝ} (hz : 0 < z) :
    f z ≤ 0 := by
  have mono : MonotoneOn f (Set.Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ioi 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ioi] at ht; exact (hd t ht).hasDerivWithinAt
    · rw [interior_Ioi] at ht; exact h0 t ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop z] with t htz
  exact mono hz (hz.trans_le htz) htz

lemma D_nonneg_of_D2 {K : ℕ} (h : ∀ z, 0 < z → 0 ≤ D2 K z) {z : ℝ} (hz : 0 < z) : 0 ≤ D K z := by
  have a : ∀ z, 0 < z → D1 K z ≤ 0 := fun z hz =>
    nonpos_of_deriv_nonneg (fun t ht => hasDerivAt_D1 K ht) h (tendsto_D1 K) hz
  have := nonpos_of_deriv_nonneg (f := fun z => -D K z) (f' := fun z => -D1 K z)
    (fun t ht => (hasDerivAt_D K ht).neg) (fun t ht => neg_nonneg.2 (a t ht))
    (by have := (tendsto_D K).neg; rwa [neg_zero] at this) hz
  linarith

lemma D_nonpos_of_D2 {K : ℕ} (h : ∀ z, 0 < z → D2 K z ≤ 0) {z : ℝ} (hz : 0 < z) : D K z ≤ 0 := by
  have a : ∀ z, 0 < z → 0 ≤ D1 K z := fun z hz => by
    have := nonpos_of_deriv_nonneg (f := fun z => -D1 K z) (f' := fun z => -D2 K z)
      (fun t ht => (hasDerivAt_D1 K ht).neg) (fun t ht => neg_nonneg.2 (h t ht))
      (by have := (tendsto_D1 K).neg; rwa [neg_zero] at this) hz
    linarith
  exact nonpos_of_deriv_nonneg (fun t ht => hasDerivAt_D K ht) a (tendsto_D K) hz

lemma D2_eight {z : ℝ} (hz : 0 < z) : 0 ≤ D2 8 z := by
  have e : D2 8 z = (533203385 * z ^ 14 + 3732423695 * z ^ 13 + 13522734303 * z ^ 12 + 32614897783 * z ^ 11 + 57444290215 * z ^ 10 + 77207652795 * z ^ 9 + 80948409227 * z ^ 8 + 66815427641 * z ^ 7 + 43408774729 * z ^ 6 + 22001570085 * z ^ 5 + 8536196757 * z ^ 4 + 2451894445 * z ^ 3 + 491808317 * z ^ 2 + 61550489 * z ^ 1 + 3620617 * z ^ 0) / (510510*z ^ 17*(z + 1) ^ 17) := by
    have h1 : z + 1 ≠ 0 := by positivity
    have := hz.ne'
    unfold D2 S2
    simp only [sum_range_succ, sum_range_zero, stirlingCoeff]
    push_cast
    simp only [inv_pow]
    field_simp
    ring
  rw [e]; positivity

lemma D2_nine {z : ℝ} (hz : 0 < z) : D2 9 z ≤ 0 := by
  have e : D2 9 z = -((107779163583 * z ^ 16 + 862233308664 * z ^ 15 + 3612349379184 * z ^ 14 + 10197362752668 * z ^ 13 + 21303700067772 * z ^ 12 + 34488100166160 * z ^ 11 + 44354489554008 * z ^ 10 + 45919205903034 * z ^ 9 + 38477564123606 * z ^ 8 + 26078060860544 * z ^ 7 + 14202170156504 * z ^ 6 + 6133644790988 * z ^ 5 + 2054944251932 * z ^ 4 + 515367037328 * z ^ 3 + 91108987112 * z ^ 2 + 10130864315 * z ^ 1 + 533203385 * z ^ 0) / (9699690*z ^ 19*(z + 1) ^ 19)) := by
    have h1 : z + 1 ≠ 0 := by positivity
    have := hz.ne'
    unfold D2 S2
    simp only [sum_range_succ, sum_range_zero, stirlingCoeff]
    push_cast
    simp only [inv_pow]
    field_simp
    ring
  rw [e, neg_nonpos]; positivity

/-! ### `μ → 0` -/

lemma tendsto_mu_nat : Tendsto (fun n : ℕ => mu n) atTop (𝓝 0) := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity : √π ≠ 0)
  have := h.sub_const (log (√π))
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have fac : (n.factorial : ℝ) = n * Gamma n := by
    rw [← Gamma_nat_eq_factorial, Gamma_add_one n0.ne']
  have G := Gamma_pos_of_pos n0
  unfold Stirling.stirlingSeq mu
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_sqrt (by positivity), log_sqrt pi_pos.le, fac, log_mul n0.ne' G.ne',
    log_mul two_ne_zero n0.ne', log_div n0.ne' (exp_pos 1).ne', log_exp,
    log_mul two_ne_zero pi_pos.ne']
  ring

lemma logGamma_interp {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) :
    log (Gamma n) + s * log (n - 1) ≤ log (Gamma (n + s)) ∧
      log (Gamma (n + s)) ≤ log (Gamma n) + s * log n := by
  have n1 : (1:ℝ) < n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have cv := convexOn_log_Gamma
  have rec_ : ∀ t : ℝ, 0 < t → log (Gamma (t + 1)) = log t + log (Gamma t) := fun t ht => by
    rw [Gamma_add_one ht.ne', log_mul ht.ne' (Gamma_pos_of_pos ht).ne']
  constructor
  · have m1 : (0:ℝ) < n - 1 := by linarith
    have h := cv.slope_mono_adjacent (x := (n:ℝ) - 1) (y := n) (z := n + s)
      (Set.mem_Ioi.2 m1) (Set.mem_Ioi.2 (by linarith)) (by linarith) (by linarith)
    have r := rec_ _ m1
    rw [sub_add_cancel] at r
    simp only [Function.comp_apply] at h
    rw [show (n:ℝ) - (n - 1) = 1 by ring, div_one, add_sub_cancel_left, le_div_iff₀ s0] at h
    rw [r] at h ⊢
    linarith
  · have h := cv.2 (Set.mem_Ioi.2 n0) (Set.mem_Ioi.2 (show (0:ℝ) < n + 1 by linarith))
      (show 0 ≤ 1 - s by linarith) s0.le (by ring)
    simp only [Function.comp_apply, smul_eq_mul] at h
    rw [show (1 - s) * (n:ℝ) + s * (n + 1) = n + s by ring, rec_ _ n0] at h
    linarith

lemma tendsto_mu : Tendsto mu atTop (𝓝 0) := by
  -- write `z = n + s` with `n = ⌈z⌉ - 1`, `s ∈ (0,1]`
  set n : ℝ → ℕ := fun z => ⌈z⌉₊ - 1 with hn
  have nt : Tendsto n atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp tendsto_nat_ceil_atTop
  have nr : Tendsto (fun z => (n z : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp nt
  have facts : ∀ᶠ z : ℝ in atTop, 2 ≤ n z ∧ 0 < z - n z ∧ z - n z ≤ 1 := by
    filter_upwards [eventually_gt_atTop 3] with z hz
    have c1 := Nat.le_ceil z
    have c2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ z by linarith)
    have c3 : 3 < ⌈z⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hz)
    have e : (n z : ℝ) = ⌈z⌉₊ - 1 := by
      simp only [hn]; rw [Nat.cast_sub (by omega)]; simp
    exact ⟨by simp only [hn]; omega, by linarith, by linarith⟩
  -- bounds
  have low : Tendsto (fun z => mu (n z) - 2 * (n z : ℝ)⁻¹ - 2 * (((n z : ℝ) - 1)⁻¹)) atTop
      (𝓝 (0 - 2 * 0 - 2 * 0)) := by
    refine ((tendsto_mu_nat.comp nt).sub ((tendsto_inv_atTop_zero.comp nr).const_mul 2)).sub
      ((tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (-1) nr)).const_mul 2)
  have high : Tendsto (fun z => mu (n z) + 2 * (n z : ℝ)⁻¹) atTop (𝓝 (0 + 2 * 0)) :=
    (tendsto_mu_nat.comp nt).add ((tendsto_inv_atTop_zero.comp nr).const_mul 2)
  norm_num only at low high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  all_goals
    filter_upwards [facts, eventually_gt_atTop 0] with z ⟨h2, s0, s1⟩ z0
    set m : ℝ := (n z : ℝ) with hm
    set s : ℝ := z - m with hs
    have m2 : (2:ℝ) ≤ m := by rw [hm]; exact_mod_cast h2
    have m0 : (0:ℝ) < m := by linarith
    have zs : z = m + s := by rw [hs]; ring
    have I := logGamma_interp h2 s0 s1
    rw [← hm, ← zs] at I
    have key : mu z - mu m = (log (Gamma z) - log (Gamma m) - s * log m)
        + (s - (z - 1 / 2) * (log z - log m)) := by
      unfold mu; rw [zs]; ring
    have lz : log z - log m = log (1 + s / m) := by
      rw [← log_div z0.ne' m0.ne']; congr 1; rw [zs]; have := m0.ne'; field_simp
    have sm : 0 ≤ s / m := div_nonneg s0.le m0.le
    have u1 : log z - log m ≤ s / m := by
      rw [lz]; have := log_le_sub_one_of_pos (show 0 < 1 + s / m by positivity); linarith
    have l1 : s / z ≤ log z - log m := by
      have h := one_sub_inv_le_log_of_pos (show 0 < z / m by positivity)
      rw [log_div z0.ne' m0.ne', inv_div] at h
      have e : 1 - m / z = s / z := by rw [hs]; have := z0.ne'; field_simp
      rwa [e] at h
  · have g : -(2 * (m - 1)⁻¹) ≤ log (Gamma z) - log (Gamma m) - s * log m := by
      have m1 : 0 < m - 1 := by linarith
      have h := one_sub_inv_le_log_of_pos (show 0 < (m - 1) / m by positivity)
      rw [log_div m1.ne' m0.ne', inv_div] at h
      have e : 1 - m / (m - 1) = -(m - 1)⁻¹ := by have := m1.ne'; field_simp; ring
      rw [e] at h
      have i0 : 0 ≤ (m - 1)⁻¹ := (inv_pos.2 m1).le
      have := mul_le_mul_of_nonneg_left h s0.le
      have := mul_le_of_le_one_left i0 s1
      linarith [I.1]
    have t : -(2 * m⁻¹) ≤ s - (z - 1 / 2) * (log z - log m) := by
      have h := mul_le_mul_of_nonneg_left u1 (show 0 ≤ z - 1 / 2 by linarith)
      have e : (z - 1 / 2) * (s / m) = s + (s - 1 / 2) * s / m := by
        rw [zs]; have := m0.ne'; field_simp; ring
      have : (s - 1 / 2) * s / m ≤ 2 * m⁻¹ := by
        rw [← div_eq_mul_inv]; gcongr; nlinarith
      linarith
    linarith
  · have g : log (Gamma z) - log (Gamma m) - s * log m ≤ 0 := by linarith [I.2]
    have t : s - (z - 1 / 2) * (log z - log m) ≤ 2 * m⁻¹ := by
      have h := mul_le_mul_of_nonneg_left l1 (show 0 ≤ z - 1 / 2 by linarith)
      have e : (z - 1 / 2) * (s / z) = s - s / (2 * z) := by
        have := z0.ne'; field_simp
      have : s / (2 * z) ≤ 2 * m⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) m0]
        have : s * m ≤ 1 * z := mul_le_mul s1 (by linarith) m0.le zero_le_one
        linarith
      linarith
    linarith

lemma le_of_telescope {f : ℝ → ℝ} (h : ∀ z, 0 < z → f (z + 1) ≤ f z)
    (ht : Tendsto f atTop (𝓝 0)) {z : ℝ} (hz : 0 < z) : 0 ≤ f z := by
  have step : ∀ n : ℕ, f (z + n) ≤ f z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (z + n) (by positivity)
      rw [Nat.cast_succ, ← add_assoc]; exact this.trans ih
  refine le_of_tendsto (ht.comp
    (tendsto_atTop_add_const_left atTop z tendsto_natCast_atTop_atTop)) ?_
  exact Eventually.of_forall step

/-- Stirling's expansion through `B₁₆`: the remainder is between `0` and the `B₁₈` term. -/
theorem stirling_remainder {z : ℝ} (hz : 0 < z) :
    0 ≤ mu z - S 8 z ∧ mu z - S 8 z ≤ 43867 / 244188 * z⁻¹ ^ 17 := by
  have t : ∀ K, Tendsto (fun z => mu z - S K z) atTop (𝓝 0) := fun K => by
    have := tendsto_mu.sub (tendsto_S K); rwa [sub_zero] at this
  have lo : 0 ≤ mu z - S 8 z := by
    refine le_of_telescope (f := fun z => mu z - S 8 z) (fun t ht => ?_) (t 8) hz
    have h1 := D_nonneg_of_D2 (fun _ h => D2_eight h) ht
    have h2 := mu_sub ht
    unfold D at h1; linarith
  have hi : 0 ≤ S 9 z - mu z := by
    refine le_of_telescope (f := fun z => S 9 z - mu z) (fun t ht => ?_)
      (by have := (t 9).neg; simpa using this) hz
    have h1 := D_nonpos_of_D2 (fun _ h => D2_nine h) ht
    have h2 := mu_sub ht
    unfold D at h1; linarith
  have e : S 9 z = S 8 z + 43867 / 244188 * z⁻¹ ^ 17 := by
    unfold S; rw [sum_range_succ]; rfl
  exact ⟨lo, by linarith⟩

end LyonGammaMedian
