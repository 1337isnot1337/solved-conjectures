import Conjectures.Asides.Xkcd2529Tail

/-! # Fixed-spacing logarithmic lower bound -/

namespace MarbleWalk

open Filter Topology

theorem log_nat_top : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem const_over_log (x : ℝ) :
    Tendsto (fun k : ℕ => x / Real.log k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop log_nat_top

noncomputable def level (b : ℝ) (k : ℕ) := ⌊b * Real.log k⌋₊

theorem level_top {b : ℝ} (hb : 0 < b) : Tendsto (level b) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [log_nat_top.eventually (eventually_ge_atTop ((n : ℝ)/b))] with k hk
  exact Nat.le_floor ((div_le_iff₀ hb).mp hk |>.trans_eq (mul_comm _ _))

theorem level_scale {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ => (level b k : ℝ) / Real.log k) atTop (𝓝 b) := by
  have h₁ : Tendsto (fun k : ℕ => b - 1 / Real.log k) atTop (𝓝 b) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub (const_over_log 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
  · filter_upwards [log_nat_top.eventually (eventually_gt_atTop 0)] with k hk
    rw [le_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne']
    exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  · filter_upwards [log_nat_top.eventually (eventually_gt_atTop 0)] with k hk
    rw [div_le_iff₀ hk]
    exact Nat.floor_le (mul_nonneg hb.le hk.le)

private theorem telescope {u v : ℕ → ℝ} {x y : ℝ}
    (hv : Tendsto v atTop atTop)
    (h₁ : Tendsto (fun k => u k / v k) atTop (𝓝 x))
    (h₂ : Tendsto (fun k : ℕ => v k / Real.log k) atTop (𝓝 y)) :
    Tendsto (fun k : ℕ => u k / Real.log k) atTop (𝓝 (x*y)) := by
  apply (h₁.mul h₂).congr'
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with k hk
  rw [← mul_div_assoc, div_mul_cancel₀ _ hk.ne']

private theorem detour_scale {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ => logCount (2 * (N*(level b k+1)+2)) / Real.log k)
      atTop (𝓝 (Real.log μ * (2 * N * b))) := by
  let u (k : ℕ) := 2 * (N*(level b k+1)+2)
  have ht : Tendsto u atTop atTop := by
    refine tendsto_atTop_mono ?_ (level_top hb)
    intro k
    have := Nat.le_mul_of_pos_left (level b k+1) hN
    unfold u
    omega
  have h := (level_scale hb).const_mul (2 * (N : ℝ))
  have h' := h.add (const_over_log (2 * N + 4))
  rw [add_zero] at h'
  refine telescope (v := fun k => (u k : ℝ)) (tendsto_natCast_atTop_atTop.comp ht)
    (log_growth.comp ht) ?_
  apply h'.congr'
  refine Eventually.of_forall fun k => ?_
  dsimp only [u]
  push_cast
  ring

private theorem rate {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ => (Real.log 34 + Real.log (level b k) +
      logCount (2 * (N*(level b k+1)+2))) / Real.log k)
      atTop (𝓝 (Real.log μ * (2 * N * b))) := by
  have ht : Tendsto (fun k => (level b k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (level_top hb)
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have e := telescope (u := fun k => Real.log (level b k)) ht (hlog.comp ht) (level_scale hb)
  have h := ((const_over_log (Real.log 34)).add e).add (detour_scale hN hb)
  simpa only [add_div, zero_mul, zero_add] using h

/-- Below the stated coefficient, the probability of a smaller score tends to zero. -/
theorem level_lower_tail {N : ℕ} (hN : 0 < N) {b : ℝ}
    (hb : 0 < b) (hb' : b < 1 / (2 * N * Real.log μ)) :
    Tendsto (fun k => lowerTail N k (level b k)) atTop (𝓝 0) := by
  have hpos : (0 : ℝ) < 2 * N * Real.log μ :=
    mul_pos (by positivity) log_mu_pos
  have hlt : Real.log μ * (2 * N * b) < 1 := by
    rw [lt_div_iff₀ hpos] at hb'
    convert hb' using 1
    ring
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun k => ha.trans_le (lowerTail_nonneg _ _ _)
  intro ε hε
  have h : Tendsto (fun k : ℕ => Real.log ε / Real.log k + 1) atTop (𝓝 1) := by
    simpa using (const_over_log (Real.log ε)).add (tendsto_const_nhds (x := 1))
  filter_upwards [(rate hN hb).eventually_lt h hlt, eventually_gt_atTop (0 : ℕ),
    log_nat_top.eventually (eventually_gt_atTop 0), (level_top hb).eventually
      (eventually_gt_atTop 0)] with k hk kn hkpos hlev
  apply lt_of_le_of_lt (single_tail hN kn _)
  rw [div_lt_iff₀ (by exact_mod_cast kn : (0:ℝ) < k)]
  rw [div_lt_iff₀ hkpos, add_mul, div_mul_cancel₀ _ hkpos.ne', one_mul] at hk
  have ht : (0:ℝ) < level b k := by exact_mod_cast hlev
  have hn : (0:ℝ) < k := by exact_mod_cast kn
  have hc := count_pos (2*(N*(level b k+1)+2))
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) hc.ne', Real.log_mul (by norm_num) ht.ne',
    Real.log_mul hε.ne' hn.ne']
  exact hk

/-- Liminf statement in eventual form. It includes divergence to infinity
faster than any fixed multiple of log k as a possible outcome. -/
theorem logarithmic_lower {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : a < 1/(2*N*Real.log μ)) :
    ∀ᶠ k : ℕ in atTop, a ≤ mean N k / Real.log k := by
  have hc : 0 < 1 / (2 * N * Real.log μ) :=
    one_div_pos.mpr (mul_pos (by positivity) log_mu_pos)
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha hc)
  obtain ⟨hab,hpos⟩ := max_lt_iff.mp hb
  have h := (tendsto_const_nhds (x := b)).mul
    ((tendsto_const_nhds (x := 1)).sub (level_lower_tail hN hpos hb'))
  rw [sub_zero,mul_one] at h
  filter_upwards [h.eventually (lt_mem_nhds hab),
    log_nat_top.eventually (eventually_gt_atTop 0)] with k hk hlog
  rw [le_div_iff₀ hlog]
  calc
    a * Real.log k ≤ b * (1-lowerTail N k (level b k)) * Real.log k :=
      mul_le_mul_of_nonneg_right (le_of_lt hk) hlog.le
    _ = (b * Real.log k) * (1-lowerTail N k (level b k)) := by ring
    _ ≤ ((level b k : ℝ)+1) * (1-lowerTail N k (level b k)) :=
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (sub_nonneg.mpr (lowerTail_le_one _ _ _))
    _ ≤ _ := mean_ge_tail _ _ _

theorem diverges {N : ℕ} (hN : 0 < N) : Tendsto (mean N) atTop atTop := by
  let c : ℝ := 1/(2*N*Real.log μ)
  have hc : 0 < c := one_div_pos.mpr (mul_pos (by positivity) log_mu_pos)
  apply tendsto_atTop_mono' _ _ (log_nat_top.const_mul_atTop (half_pos hc))
  filter_upwards [logarithmic_lower hN (half_lt_self hc),
    log_nat_top.eventually (eventually_gt_atTop 0)] with k hk hlog
  exact (le_div_iff₀ hlog).mp hk

/-- Every power strictly below the limiting lower-tail exponent works. -/
theorem stretched {N : ℕ} (hN : 0 < N) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hl : Real.log μ * (2*N*b) + d < 1) :
    ∀ᶠ k : ℕ in atTop, lowerTail N k (level b k) ≤ 2 * Real.exp (-((k:ℝ)^d)) := by
  have lim := ((const_over_log (Real.log 100)).add (rate hN hb)).add (tendsto_const_nhds (x := d))
  rw [zero_add] at lim
  filter_upwards [lim.eventually_lt_const hl, eventually_gt_atTop (0 : ℕ),
    log_nat_top.eventually (eventually_gt_atTop 0), (level_top hb).eventually
      (eventually_gt_atTop 0)] with k hk kn hkpos hlev
  let t := level b k
  let c := (space (2*(N*(t+1)+2))).card
  have hc : (1:ℝ) ≤ c := by exact_mod_cast space_pos (2*(N*(t+1)+2))
  have hp : (0:ℝ) < t := by exact_mod_cast hlev
  have hn : (0:ℝ) < k := by exact_mod_cast kn
  have hc' : (0:ℝ) < c := by linarith
  have hr : 1 ≤ (k:ℝ)^d := Real.one_le_rpow (by exact_mod_cast kn) hd.le
  have bound : 100 * (34 * (t:ℝ) * c) * (k:ℝ)^d < k := by
    rw [← Real.log_lt_log_iff (by positivity) hn,Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hn,Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) hc'.ne',Real.log_mul (by norm_num) hp.ne']
    rw [← add_div,← lt_sub_iff_add_lt,div_lt_iff₀ hkpos] at hk
    rw [sub_mul,one_mul] at hk
    rw [← lt_sub_iff_add_lt]
    exact hk
  have ht : 0 < 5*t := by positivity
  have room : k ≤ 5*t * (groups k t + 4) := by
    have h₁ := Nat.mod_lt k ht
    have h₂ := Nat.mod_add_div k (5*t)
    have h₃ : k/(5*t)+1 ≤ groups k t+4 := by unfold groups;omega
    apply le_trans _ (Nat.mul_le_mul_left (5*t) h₃)
    rw [Nat.mul_add,mul_one]
    omega
  have hroom : (k:ℝ) ≤ 5*t * ((groups k t : ℝ)+4) := by exact_mod_cast room
  apply (exponential_lower_tail hN hlev k).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,neg_div,neg_le_neg_iff]
  change (k:ℝ)^d ≤ (groups k t : ℝ) / (24*c)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  have e := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hc hr) hp.le
  linarith


end MarbleWalk
