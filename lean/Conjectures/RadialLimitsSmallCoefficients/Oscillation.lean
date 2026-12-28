import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Sequences with prescribed lower and upper limits, and passage to radial limits

For Corollary 3 one needs real sequences with increments tending to zero and with prescribed lower
and upper limits in `[-∞, ∞]`.  The written proof interpolates with weights built from `log k`; here
the weights are built from the integer square root, so that they take the values `0` and `1` exactly.
-/

open Filter Topology Set

namespace RadialLimitsSmallCoefficients

noncomputable section

/-- The truncation level `k ^ (1/4)`. -/
def lam (k : ℕ) : ℝ := √(√(k : ℝ))

theorem lam_nonneg (k : ℕ) : 0 ≤ lam k := Real.sqrt_nonneg _

theorem lam_sq (k : ℕ) : lam k ^ 2 = √(k : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem lam_tendsto : Tendsto lam atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem lam_mono (k : ℕ) : lam k ≤ lam (k + 1) := by
  unfold lam; push_cast; gcongr; linarith

theorem lam_diff : Tendsto (fun k => lam (k + 1) - lam k) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun k => sub_nonneg.2 (lam_mono k)) ?_
    lam_tendsto.inv_tendsto_atTop
  filter_upwards [lam_tendsto.eventually_gt_atTop 0] with k hk
  have h1 : lam (k + 1) ^ 2 - lam k ^ 2 ≤ 1 := by
    rw [lam_sq, lam_sq, sub_le_iff_le_add', Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
    push_cast
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  change _ ≤ (lam k)⁻¹
  rw [← one_div, le_div_iff₀ hk]
  nlinarith [lam_mono k, sub_nonneg.2 (lam_mono k)]

/-- The interpolation weight.  With `m = ⌊√k⌋` and `i = k - m²` it is `min i (2m+1-i) / m`. -/
def tt (k : ℕ) : ℝ :=
  (min (k - Nat.sqrt k * Nat.sqrt k) (2 * Nat.sqrt k + 1 - (k - Nat.sqrt k * Nat.sqrt k)) : ℕ) /
    (Nat.sqrt k : ℝ)

theorem tt_nonneg (k : ℕ) : 0 ≤ tt k := by unfold tt; positivity

theorem tt_le_one (k : ℕ) : tt k ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  norm_cast
  omega

theorem sqrt_sq_add {m i : ℕ} (hi : i ≤ 2 * m) : Nat.sqrt (m * m + i) = m := by
  symm
  rw [Nat.eq_sqrt]
  exact ⟨by omega, by nlinarith⟩

theorem tt_eq {m i : ℕ} (hi : i ≤ 2 * m) :
    tt (m * m + i) = (min i (2 * m + 1 - i) : ℕ) / (m : ℝ) := by
  rw [tt, sqrt_sq_add hi, Nat.add_sub_cancel_left]

theorem tt_step (k : ℕ) (hk : 0 < k) : |tt (k + 1) - tt k| ≤ 1 / (Nat.sqrt k : ℝ) := by
  obtain ⟨m, i, hi, rfl⟩ : ∃ m i, i ≤ 2 * m ∧ k = m * m + i := by
    refine ⟨Nat.sqrt k, k - Nat.sqrt k * Nat.sqrt k, ?_, ?_⟩
    · have : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
      rw [Nat.add_mul, Nat.mul_add] at this; omega
    · have := Nat.sqrt_le k; omega
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · omega
    · exact h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [tt_eq hi, sqrt_sq_add hi]
  rcases Nat.lt_or_ge i (2 * m) with h | h
  · rw [show m * m + i + 1 = m * m + (i + 1) by ring, tt_eq (show i + 1 ≤ 2 * m by omega),
      ← sub_div, abs_div, abs_of_pos hm']
    gcongr
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add]; norm_cast; omega
    · rw [sub_le_iff_le_add]; norm_cast; omega
  · obtain rfl : i = 2 * m := by omega
    rw [show m * m + 2 * m + 1 = (m + 1) * (m + 1) + 0 by ring, tt_eq (by omega)]
    simp only [Nat.zero_min, Nat.cast_zero, zero_div, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    gcongr
    norm_cast
    omega

theorem tt_zero_freq : ∃ᶠ k in atTop, tt k = 0 := by
  rw [frequently_atTop]
  intro N
  refine ⟨N * N + 0, by nlinarith, ?_⟩
  rw [tt_eq (by omega)]; simp

theorem tt_one_freq : ∃ᶠ k in atTop, tt k = 1 := by
  rw [frequently_atTop]
  intro N
  refine ⟨(N + 1) * (N + 1) + (N + 1), by nlinarith, ?_⟩
  rw [tt_eq (by omega), min_eq_left (by omega)]
  exact div_self (by positivity)

theorem lam_mul_step : Tendsto (fun k => lam (k + 1) * |tt (k + 1) - tt k|) atTop (𝓝 0) := by
  have h2 : Tendsto (fun k => 8 * (lam k)⁻¹) atTop (𝓝 0) := by
    simpa using lam_tendsto.inv_tendsto_atTop.const_mul 8
  refine squeeze_zero' (Eventually.of_forall fun k => mul_nonneg (lam_nonneg _) (abs_nonneg _)) ?_ h2
  filter_upwards [eventually_ge_atTop 1, lam_tendsto.eventually_gt_atTop 0] with k hk hl
  set m := Nat.sqrt k with hm
  have hm1 : 0 < m := Nat.sqrt_pos.2 hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h3 : √(k : ℝ) ≤ 2 * m := by
    rw [Real.sqrt_le_left (by positivity)]
    have : k < (m + 1) * (m + 1) := Nat.lt_succ_sqrt k
    have : (k : ℝ) < (m + 1) * (m + 1) := by exact_mod_cast this
    nlinarith
  have h4 : lam (k + 1) ≤ 2 * lam k := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, lam_sq, lam_sq, Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; nlinarith
  have h5 := lam_sq k
  calc _ ≤ (2 * lam k) * (1 / m) := mul_le_mul h4 (tt_step k (by omega)) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← div_eq_mul_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hl]
      nlinarith

theorem ecoe_min (x y : ℝ) : ((min x y : ℝ) : EReal) = min (x : EReal) y :=
  EReal.coe_strictMono.monotone.map_min

theorem ecoe_max (x y : ℝ) : ((max x y : ℝ) : EReal) = max (x : EReal) y :=
  EReal.coe_strictMono.monotone.map_max

/-- Truncation of an extended real number to `[-l, l]`. -/
def clip (l : ℝ) (c : EReal) : ℝ := (max ((-l : ℝ) : EReal) (min c (l : ℝ))).toReal

theorem clip_coe (l x : ℝ) : clip l (x : EReal) = max (-l) (min x l) := by
  rw [clip, ← ecoe_min, ← ecoe_max, EReal.toReal_coe]

theorem clip_top {l : ℝ} (hl : 0 ≤ l) : clip l ⊤ = l := by
  rw [clip, min_eq_right le_top, ← ecoe_max, EReal.toReal_coe, max_eq_right (by linarith)]

theorem clip_bot (l : ℝ) : clip l ⊥ = -l := by
  rw [clip, min_eq_left bot_le, max_eq_left bot_le, EReal.toReal_coe]

theorem clip_coe_eq (l : ℝ) (c : EReal) :
    (clip l c : EReal) = max ((-l : ℝ) : EReal) (min c (l : ℝ)) := by
  refine EReal.coe_toReal ?_ ?_
  · exact ne_of_lt (max_lt (EReal.coe_lt_top _) ((min_le_right _ _).trans_lt (EReal.coe_lt_top _)))
  · exact ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_max_left _ _))

theorem clip_mono (l : ℝ) {c d : EReal} (h : c ≤ d) : clip l c ≤ clip l d := by
  rw [← EReal.coe_le_coe_iff, clip_coe_eq, clip_coe_eq]
  gcongr

theorem abs_clip_le {l : ℝ} (hl : 0 ≤ l) (c : EReal) : |clip l c| ≤ l := by
  have h1 := clip_mono l (bot_le (a := c))
  have h2 := clip_mono l (le_top (a := c))
  rw [clip_bot] at h1; rw [clip_top hl] at h2
  exact abs_le.2 ⟨h1, h2⟩

theorem clip_diff {l l' : ℝ} (h0 : 0 ≤ l) (hl : l ≤ l') (c : EReal) :
    |clip l' c - clip l c| ≤ l' - l := by
  induction c with
  | bot => rw [clip_bot, clip_bot, abs_le]; constructor <;> linarith
  | top => rw [clip_top h0, clip_top (h0.trans hl), abs_of_nonneg (by linarith)]
  | coe x =>
    rw [clip_coe, clip_coe, abs_le]
    constructor <;> rcases le_total x l with h1 | h1 <;> rcases le_total x l' with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;>
      rcases le_total (-l) x with h3 | h3 <;> rcases le_total (-l') x with h4 | h4 <;>
      simp only [max_def] <;> split_ifs <;> linarith

theorem clip_tendsto (c : EReal) : Tendsto (fun k => (clip (lam k) c : EReal)) atTop (𝓝 c) := by
  induction c with
  | bot =>
    simp only [clip_bot]
    exact EReal.tendsto_coe_nhds_bot_iff.2 (tendsto_neg_atTop_atBot.comp lam_tendsto)
  | top =>
    simp only [clip_top (lam_nonneg _)]
    exact EReal.tendsto_coe_nhds_top_iff.2 lam_tendsto
  | coe x =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [lam_tendsto.eventually_ge_atTop |x|] with k hk
    obtain ⟨h1, h2⟩ := abs_le.1 hk
    rw [clip_coe, min_eq_left h2, max_eq_right h1]

theorem clip_measurable (l : ℝ) : Measurable (clip l) := by
  unfold clip
  exact measurable_ereal_toReal.comp (measurable_const.max (measurable_id.min measurable_const))

/-- The interpolating sequence between the truncations of `c` and `d`. -/
def osc (k : ℕ) (c d : EReal) : ℝ := (1 - tt k) * clip (lam k) c + tt k * clip (lam k) d

theorem osc_diff (c d : EReal) : Tendsto (fun k => osc (k + 1) c d - osc k c d) atTop (𝓝 0) := by
  have h : Tendsto (fun k => (lam (k + 1) - lam k) + 2 * (lam (k + 1) * |tt (k + 1) - tt k|))
      atTop (𝓝 0) := by simpa using lam_diff.add (lam_mul_step.const_mul 2)
  refine squeeze_zero_norm (fun k => ?_) h
  have a1 := clip_diff (lam_nonneg k) (lam_mono k) c
  have a2 := clip_diff (lam_nonneg k) (lam_mono k) d
  have a3 := abs_clip_le (lam_nonneg (k + 1)) c
  have a4 := abs_clip_le (lam_nonneg (k + 1)) d
  have t0 := tt_nonneg k
  have t1 := tt_le_one k
  have e : osc (k + 1) c d - osc k c d =
      (1 - tt k) * (clip (lam (k + 1)) c - clip (lam k) c) +
        tt k * (clip (lam (k + 1)) d - clip (lam k) d) +
        (tt (k + 1) - tt k) * (clip (lam (k + 1)) d - clip (lam (k + 1)) c) := by
    unfold osc; ring
  rw [e, Real.norm_eq_abs]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (sub_nonneg.2 t1)]
  have b1 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 t1)
  have b2 := mul_le_mul_of_nonneg_left a2 t0
  have b3 : |clip (lam (k + 1)) d - clip (lam (k + 1)) c| ≤ 2 * lam (k + 1) := by
    refine (abs_sub _ _).trans ?_; linarith
  have b4 := mul_le_mul_of_nonneg_left b3 (abs_nonneg (tt (k + 1) - tt k))
  linarith

theorem osc_bounds (k : ℕ) {c d : EReal} (h : c ≤ d) :
    clip (lam k) c ≤ osc k c d ∧ osc k c d ≤ clip (lam k) d := by
  have := clip_mono (lam k) h
  have t0 := tt_nonneg k
  have t1 := tt_le_one k
  unfold osc
  constructor <;> nlinarith

theorem osc_liminf {c d : EReal} (h : c ≤ d) :
    liminf (fun k => (osc k c d : EReal)) atTop = c := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
    refine liminf_le_of_frequently_le' ?_
    refine (tt_zero_freq.and_eventually ((clip_tendsto c).eventually_lt_const he)).mono fun k hk => ?_
    rw [osc, hk.1, sub_zero, zero_mul, add_zero, one_mul]
    exact hk.2.le
  · refine (clip_tendsto c).liminf_eq.symm.trans_le ?_
    exact liminf_le_liminf (Eventually.of_forall fun k =>
      EReal.coe_le_coe_iff.2 (osc_bounds k h).1)

theorem osc_limsup {c d : EReal} (h : c ≤ d) :
    limsup (fun k => (osc k c d : EReal)) atTop = d := by
  refine le_antisymm ?_ ?_
  · refine le_trans ?_ (clip_tendsto d).limsup_eq.le
    exact limsup_le_limsup (Eventually.of_forall fun k =>
      EReal.coe_le_coe_iff.2 (osc_bounds k h).2)
  · refine le_of_forall_lt_imp_le_of_dense fun e he => ?_
    refine le_limsup_of_frequently_le' ?_
    refine (tt_one_freq.and_eventually ((clip_tendsto d).eventually_const_lt he)).mono fun k hk => ?_
    rw [osc, hk.1, sub_self, zero_mul, zero_add, one_mul]
    exact hk.2.le

/-- Sequences or functions whose difference tends to zero have the same lower and upper limits. -/
theorem lims_congr {ι : Type*} {l : Filter ι} [l.NeBot] {x y : ι → ℝ}
    (h : Tendsto (fun i => x i - y i) l (𝓝 0)) :
    liminf (fun i => (x i : EReal)) l = liminf (fun i => (y i : EReal)) l ∧
      limsup (fun i => (x i : EReal)) l = limsup (fun i => (y i : EReal)) l := by
  have key : ∀ {x y : ι → ℝ}, Tendsto (fun i => x i - y i) l (𝓝 0) →
      liminf (fun i => (x i : EReal)) l ≤ liminf (fun i => (y i : EReal)) l ∧
        limsup (fun i => (x i : EReal)) l ≤ limsup (fun i => (y i : EReal)) l := by
    intro x y h
    have h' : Tendsto (fun i => ((x i - y i : ℝ) : EReal)) l (𝓝 0) := by
      exact_mod_cast (continuous_coe_real_ereal.tendsto 0).comp h
    have e : (fun i => (x i : EReal)) =
        (fun i => ((x i - y i : ℝ) : EReal)) + fun i => (y i : EReal) := by
      ext i; rw [Pi.add_apply, ← EReal.coe_add, sub_add_cancel]
    have s := h'.limsup_eq
    constructor
    · rw [e]
      refine (EReal.liminf_add_le (.inl ?_) (.inl ?_)).trans (by rw [s, zero_add]) <;> rw [s] <;> simp
    · rw [e]
      refine (EReal.limsup_add_le (.inl ?_) (.inl ?_)).trans (by rw [s, zero_add]) <;> rw [s] <;> simp
  have h2 : Tendsto (fun i => y i - x i) l (𝓝 0) := by simpa using h.neg
  exact ⟨le_antisymm (key h).1 (key h2).1, le_antisymm (key h).2 (key h2).2⟩

/-- Statement (C) turns lower and upper limits of a sequence into radial ones. -/
theorem radial_transfer {r : ℕ → ℝ} (hr : StrictMono r) (hr1 : ∀ k, r k < 1)
    (hrt : Tendsto r atTop (𝓝 1)) {x : ℝ → ℝ} {y : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Icc (r k) (r (k + 1)), |x t - y (k + 1)| ≤ ε) :
    liminf (fun t => (x t : EReal)) (𝓝[<] 1) = liminf (fun k => (y k : EReal)) atTop ∧
      limsup (fun t => (x t : EReal)) (𝓝[<] 1) = limsup (fun k => (y k : EReal)) atTop := by
  classical
  have hex : ∀ t : ℝ, r 0 ≤ t → t < 1 → ∃ k, t ∈ Icc (r k) (r (k + 1)) := by
    intro t h0 h1
    have hx : ∃ k, t < r k := (hrt.eventually_const_lt h1).exists
    rcases hk : Nat.find hx with _ | k
    · have := Nat.find_spec hx
      rw [hk] at this; linarith
    · refine ⟨k, not_lt.1 (Nat.find_min hx (show k < Nat.find hx by omega)), ?_⟩
      have := Nat.find_spec hx
      rw [hk] at this; exact this.le
  let κ : ℝ → ℕ := fun t => if ht : r 0 ≤ t ∧ t < 1 then (hex t ht.1 ht.2).choose else 0
  have hκ : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Icc (r (κ t)) (r (κ t + 1)) := by
    filter_upwards [Ioo_mem_nhdsLT (hr1 0)] with t ht
    have ht' : r 0 ≤ t ∧ t < 1 := ⟨ht.1.le, ht.2⟩
    simp only [κ, dite_eq_left ht']
    exact (hex t ht'.1 ht'.2).choose_spec
  have hκt : Tendsto κ (𝓝[<] 1) atTop := by
    rw [tendsto_atTop]
    intro K
    filter_upwards [hκ, Ioo_mem_nhdsLT (hr1 K)] with t h1 h2
    have : K < κ t + 1 := hr.lt_iff_lt.1 (h2.1.trans_le h1.2)
    omega
  have hκt' : Tendsto (fun t => κ t + 1) (𝓝[<] 1) atTop :=
    (tendsto_add_atTop_iff_nat 1).2 tendsto_id |>.comp hκt
  have hd1 : Tendsto (fun t => x t - y (κ t + 1)) (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hκt.eventually (h (ε / 2) (by positivity)), hκ] with t h1 h2
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith [h1 t h2]
  have hrt' : Tendsto r atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hrt, Eventually.of_forall hr1⟩
  have hd2 : Tendsto (fun k => x (r k) - y (k + 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h (ε / 2) (by positivity)] with k hk
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith [hk (r k) ⟨le_rfl, (hr (Nat.lt_succ_self k)).le⟩]
  obtain ⟨a1, a2⟩ := lims_congr hd1
  obtain ⟨b1, b2⟩ := lims_congr hd2
  have c1 := Filter.liminf_nat_add (fun k => (y k : EReal)) 1
  have c2 := Filter.limsup_nat_add (fun k => (y k : EReal)) 1
  set X : ℝ → EReal := fun t => (x t : EReal)
  set Y : ℕ → EReal := fun k => (y k : EReal)
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [← c1, ← b1]
    change liminf X (𝓝[<] 1) ≤ liminf X (map r atTop)
    exact liminf_le_liminf_of_le hrt'
  · rw [a1]
    change liminf Y atTop ≤ liminf Y (map (fun t => κ t + 1) (𝓝[<] 1))
    exact liminf_le_liminf_of_le hκt'
  · rw [a2]
    change limsup Y (map (fun t => κ t + 1) (𝓝[<] 1)) ≤ limsup Y atTop
    exact limsup_le_limsup_of_le hκt'
  · rw [← c2, ← b2]
    change limsup X (map r atTop) ≤ limsup X (𝓝[<] 1)
    exact limsup_le_limsup_of_le hrt'

end

end RadialLimitsSmallCoefficients
