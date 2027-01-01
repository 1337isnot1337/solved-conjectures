import Conjectures.PartialCubeProfiles.Cnt
import Conjectures.PartialCubeProfiles.Max

/-! # The number of centres: the upper exponent -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

lemma scl_mono (hd : 3 ≤ d) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : scl d s ≤ scl d t := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.rpow_le_rpow hs h (by have : (0 : ℝ) < d - 2 := by linarith
                                   positivity)

/-- The scale of a horizon is at least the one of the preceding power of two. -/
lemma dy_le_rad (hd : 3 ≤ d) {n : ℕ} (hn : n ≠ 0) : dy d (Nat.log 2 n) ≤ rad d n := by
  have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn
  refine scl_mono hd (by have := Real.log_pos one_lt_two; positivity) ?_
  rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1

/-- Powers of the scale are short in comparison with every exponential. -/
lemma dy_small (hd : 3 ≤ d) (C : ℝ) {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ k : ℕ in atTop, C * dy d k ^ d ≤ Real.exp (γ * (k * Real.log 2)) := by
  filter_upwards [len_small hd zero_le_one |C| hγ, (dy_tendsto hd).eventually_ge_atTop 0] with k h1 h2
  refine le_trans ?_ h1
  have h3 := Nat.le_ceil (1 * dy d k ^ d)
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
  rw [len]; push_cast; linarith

lemma exp_rpow (k : ℕ) (x : ℝ) : ((2 : ℝ) ^ k) ^ x = Real.exp (x * (k * Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, mul_comm]

variable [NeZero d]

/-- A cube of a slightly larger radius at the dyadic scale still has a cost above `c`. -/
lemma enlarge (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ≥0∞} {c : ℝ} (h : ENNReal.ofReal c < Ip (d := d) p t) :
    ∃ s : ℝ, 1 < s ∧ ENNReal.ofReal c < Ip (d := d) (p / s ^ d) t := by
  have h1 : ContinuousAt (fun s : ℝ => p / s ^ d) 1 := (continuousAt_const).div (continuousAt_id.pow d) (by simp)
  have h2 : Tendsto (fun s : ℝ => (p / s ^ d, t)) (𝓝[>] 1) (𝓝[Ioo 0 1 ×ˢ univ] (p, t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
      rw [one_pow, div_one] at this
      exact this.prodMk_nhds tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (1 : ℝ) < s := hs
      refine ⟨⟨by positivity, ?_⟩, mem_univ _⟩
      exact (div_le_self hp.le (one_le_pow₀ hs'.le)).trans_lt hp1
  have h3 := ((Ip_cont hd (p, t) ⟨⟨hp, hp1⟩, mem_univ _⟩).tendsto.comp h2).eventually_const_lt h
  obtain ⟨s, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
  exact ⟨s, h5, h4⟩

/-- The expected number of times before `2^(k+1)` in a ball of radius of the order of `2^(β k)`. -/
lemma time_count (hd : 3 ≤ d) {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    ∑ i ∈ Finset.range (2 ^ (k + 1)), Pr {ω : Steps d | ‖emb (pos ω i)‖ ≤ K * Real.exp (β * (k * Real.log 2))} ≤
      C * Real.exp (min 1 (2 * β) * (k * Real.log 2)) := by
  obtain ⟨C, hC, hc⟩ := ball_count (d := d) hd
  have hρ : Tendsto (fun k : ℕ => K * Real.exp (β * (k * Real.log 2))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (s_tendsto.const_mul_atTop hβ)).const_mul_atTop hK
  refine ⟨C * K ^ 2 + 2, by positivity, ?_⟩
  filter_upwards [hρ.eventually hc] with k hk
  rcases min_choice 1 (2 * β) with h | h <;> rw [h]
  · refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => Pr_le_one _).trans ?_
    rw [one_mul, exp_scale]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; rw [pow_succ]
    have : 0 ≤ C * K ^ 2 * 2 ^ k := by positivity
    linarith
  · refine (hk _).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (β * (k * Real.log 2)) = 2 * β * (k * Real.log 2) by push_cast; ring]
    have := Real.exp_pos (2 * β * (k * Real.log 2))
    nlinarith

/-- **The upper bound for the number of centres.** -/
theorem cnt_upper (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {c : ℝ} (hc : 0 ≤ c)
    (h : ENNReal.ofReal c < Ca d p b a) : ∀ᵐ ω ∂(W d), ∀ᶠ n : ℕ in atTop,
      (Zn ω p b a β n : ℝ) ≤ (n : ℝ) ^ (min 1 (2 * β) - c) ∧ (min 1 (2 * β) ≤ c → Zn ω p b a β n = 0) := by
  have hd0 := d_pos (d := d)
  set τ := min 1 (2 * β)
  set t := b / ENNReal.ofReal (a ^ d)
  set q := c / a ^ (d - 2)
  have hq : 0 ≤ q := by positivity
  have h1 : ENNReal.ofReal q < Ip (d := d) p t := by
    have e : ENNReal.ofReal c = ENNReal.ofReal (a ^ (d - 2)) * ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [q]; field_simp
    rw [e, Ca] at h
    exact lt_of_mul_lt_mul_left' h
  obtain ⟨s, hs1, h2⟩ := enlarge hd hp hp1 h1
  have hs0 : 0 < s := by linarith
  obtain ⟨B, η, hη, ⟨q', hq', hB⟩, hcov⟩ := cov_event hd (p := p / s ^ d) (by positivity) hq h2
  have hsa : 0 < s * a := by positivity
  let r : ℕ → ℝ := fun k => s * a * dy d k
  have hdy := dy_tendsto hd
  have hr : Tendsto r atTop atTop := hdy.const_mul_atTop hsa
  -- the exponent of the exceptional probability
  set e₀ := q' * (s * a) ^ (d - 2)
  have he : c < e₀ := by
    have a1 : a ^ (d - 2) ≤ (s * a) ^ (d - 2) := pow_le_pow_left₀ ha.le (by nlinarith) _
    calc c = q * a ^ (d - 2) := by simp only [q]; field_simp
      _ < q' * a ^ (d - 2) := mul_lt_mul_of_pos_right hq' (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left a1 (hq.trans hq'.le)
  set γ := (e₀ - c) / 3 with hγdef
  have hγ : 0 < γ := by simp only [hγdef]; linarith
  set K := (2 : ℝ) ^ β + 1
  have hK : 0 < K := by positivity
  obtain ⟨C, hC, hcount⟩ := time_count (d := d) hd hβ hK
  -- pairs of a time and a position in the cube
  let P : ℕ → Finset (ℕ × Site d) := fun k => Finset.range (2 ^ (k + 1)) ×ˢ cube (0 : Site d) ⌊r k⌋₊
  let E : ℕ → ℕ × Site d → Set (Steps d) := fun k u => {ω | ‖emb (pos ω u.1)‖ ≤ K * Real.exp (β * (k * Real.log 2))} ∩ shift u.1 ⁻¹' B (r k) u.2
  let Y : ℕ → Steps d → ℝ := fun k ω => ∑ u ∈ P k, (E k u).indicator (fun _ => (1 : ℝ)) ω
  have hsum : Summable fun k : ℕ => Pr {ω | Real.exp ((τ - c) * (k * Real.log 2)) ≤ Y k ω} := by
    refine (summable_exp (show 0 < 2 * γ by positivity) C).of_norm_bounded_eventually_nat ?_
    filter_upwards [hcount, hr.eventually hB, hr.eventually_ge_atTop 1, dy_small hd ((3 * (s * a)) ^ d) hγ, s_tendsto.eventually_ge_atTop 0,
      hdy.eventually_gt_atTop 0] with k a1 a2 a3 a4 a5 a6
    rw [Real.norm_of_nonneg (Pr_nonneg _)]
    refine (count_markov (P k) (E k) (Real.exp_pos _) (Y k) fun ω => le_rfl).trans ?_
    rw [div_le_iff₀ (Real.exp_pos _)]
    set S := (k : ℝ) * Real.log 2
    have b1 : q' * r k ^ (d - 2) = e₀ * S := by
      simp only [r]; rw [mul_pow, show dy d k ^ (d - 2) = S from scl_pow hd a5]; ring
    have b2 : ((cube (0 : Site d) ⌊r k⌋₊).card : ℝ) ≤ Real.exp (γ * S) := by
      refine le_trans ?_ a4
      rw [cube_card, ← mul_pow]; push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have := Nat.floor_le (zero_le_one.trans a3)
      have e1 : 3 * (s * a) * dy d k = 3 * r k := by simp only [r]; ring
      rw [e1]; linarith
    calc ∑ u ∈ P k, Pr (E k u) ≤ ∑ u ∈ P k, Pr {ω : Steps d | ‖emb (pos ω u.1)‖ ≤ K * Real.exp (β * S)} * Real.exp (-(e₀ * S)) := by
          refine Finset.sum_le_sum fun u _ => (indep_le ((dep_pos le_rfl).comp fun y => ‖emb y‖ ≤ K * Real.exp (β * S)) _).trans ?_
          rw [← b1]; exact mul_le_mul_of_nonneg_left (a2 u.2) (Pr_nonneg _)
      _ = (∑ i ∈ Finset.range (2 ^ (k + 1)), Pr {ω : Steps d | ‖emb (pos ω i)‖ ≤ K * Real.exp (β * S)}) * ((cube (0 : Site d) ⌊r k⌋₊).card * Real.exp (-(e₀ * S))) := by
          simp only [P]
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (C * Real.exp (τ * S)) * (Real.exp (γ * S) * Real.exp (-(e₀ * S))) :=
          mul_le_mul a1 (mul_le_mul_of_nonneg_right b2 (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = C * Real.exp (-(2 * γ * S)) * Real.exp ((τ - c) * S) := by
          have : e₀ = c + 3 * γ := by simp only [hγdef]; ring
          rw [this, mul_assoc C, mul_assoc C, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hgrid : ∀ᶠ k in atTop, p / s ^ d * 2 ^ d - η ≤ p * (2 * a * dy d k - 1) ^ d / r k ^ d := by
    have e1 : Tendsto (fun k => p * (2 / s - 1 / r k) ^ d) atTop (𝓝 (p * (2 / s - 0) ^ d)) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hr)).pow d).const_mul p
    rw [sub_zero, div_pow] at e1
    filter_upwards [e1.eventually_const_le (show p / s ^ d * 2 ^ d - η < p * (2 ^ d / s ^ d) by
      have : p / s ^ d * 2 ^ d = p * (2 ^ d / s ^ d) := by ring
      linarith), hdy.eventually_gt_atTop 0] with k a1 a2
    refine a1.trans (le_of_eq ?_)
    rw [mul_div_assoc, ← div_pow]; congr 2; simp only [r]; field_simp
  have hlog := log2_tendsto
  filter_upwards [bc hsum] with ω hω
  filter_upwards [hlog.eventually hω, hlog.eventually hgrid, (rad_ratio hd).eventually_le_const hs1, hlog.eventually (hdy.eventually_gt_atTop 0),
    hlog.eventually (dy_small hd (d * (s * a)) hβ), hlog.eventually (hdy.eventually_ge_atTop 1), hlog.eventually (hdy.eventually_ge_atTop (1 / (2 * a))),
    eventually_gt_atTop 0] with n a1 a2 a3 a4 a5 a6 a6' a7
  set k := Nat.log 2 n
  set S := (k : ℝ) * Real.log 2
  have hS : 0 ≤ S := by have := Real.log_pos one_lt_two; positivity
  have hrk : 0 < r k := by simp only [r]; positivity
  have a1' : Y k ω < Real.exp ((τ - c) * S) := by
    by_contra hcon; exact a1 (not_lt.1 hcon)
  have b0 : dy d k ≤ rad d n := dy_le_rad hd a7.ne'
  have b1 : rad d n ≤ s * dy d k := (div_le_iff₀ a4).1 a3
  have hn2 : (n : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hn1 : (2 : ℝ) ^ k ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 a7.ne'
  -- every centre gives a pair
  have key : (Zn ω p b a β n : ℝ) ≤ Y k ω := by
    classical
    have hYc : Y k ω = (((P k).filter fun u => ω ∈ E k u).card : ℝ) := by
      simp only [Y, indicator_apply]; rw [Finset.sum_boole]
    rw [hYc]; refine Nat.cast_le.2 ?_
    have hsub : ctr ω p b a β n ⊆ ((((P k).filter fun u => ω ∈ E k u).image fun u => pos ω u.1 - u.2 : Finset (Site d)) : Set (Site d)) := by
      rintro z ⟨hz, i, j, hQ⟩
      obtain ⟨m, hQ', hm⟩ := first_visit hp hQ
      have hl : (⌊a * rad d n⌋₊ : ℝ) ≤ r k := by
        refine (Nat.floor_le (by have := a4.trans_le b0; positivity)).trans ?_
        simp only [r]; nlinarith
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(m, pos ω m - z), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, ?_⟩, ?_, ?_⟩, by simp⟩)
      · exact (hQ'.le.trans hQ'.le_n).trans_lt (Nat.lt_pow_succ_log_self one_lt_two n)
      · refine mem_cube.2 fun u => (mem_cube.1 hm u).trans ?_
        exact_mod_cast Nat.le_floor hl
      · change ‖emb (pos ω m)‖ ≤ K * Real.exp (β * S)
        have c1 : ‖emb (pos ω m - z)‖ ≤ Real.exp (β * S) := by
          refine (cube_norm hm).trans (le_trans ?_ a5)
          have : dy d k ≤ dy d k ^ d := le_self_pow₀ a6 (NeZero.ne d)
          calc (d : ℝ) * ⌊a * rad d n⌋₊ ≤ d * r k := mul_le_mul_of_nonneg_left hl hd0.le
            _ = d * (s * a) * dy d k := by simp only [r]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
        have c2 : (n : ℝ) ^ β ≤ 2 ^ β * Real.exp (β * S) := by
          refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hn2 hβ.le).trans (le_of_eq ?_)
          rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), exp_rpow, mul_comm]
        calc ‖emb (pos ω m)‖ = ‖emb (pos ω m - z) + emb z‖ := by rw [← emb_add, sub_add_cancel]
          _ ≤ Real.exp (β * S) + 2 ^ β * Real.exp (β * S) := (norm_add_le _ _).trans (add_le_add c1 (hz.trans c2))
          _ = _ := by simp only [K]; ring
      · refine hcov (r k) ω z m j ⌊a * rad d n⌋₊ hrk hQ'.one_le hQ'.le hl ?_ ?_
        · have d1 : ((j + 1 - m : ℕ) : ℝ≥0∞) ≤ t * ENNReal.ofReal (r k ^ d) := by
            have e1 : r k ^ d = a ^ d * (s * dy d k) ^ d := by simp only [r]; ring
            have e2 : ENNReal.ofReal (a ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
            rw [e1, ENNReal.ofReal_mul (by positivity), ← mul_assoc]
            simp only [t]
            rw [ENNReal.div_mul_cancel e2 ENNReal.ofReal_ne_top]
            refine hQ'.len.trans ?_
            gcongr
            exact (a4.trans_le b0).le
          exact (allowed hrk).2 d1
        · refine a2.trans ?_
          rw [div_le_div_iff_of_pos_right (by positivity)]
          refine le_trans ?_ hQ'.cov
          rw [cube_card]; push_cast
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ d) hp.le
          · rw [div_le_iff₀ (by positivity)] at a6'; linarith
          · have := Nat.lt_floor_add_one (a * rad d n)
            nlinarith
    rw [Zn]
    refine (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [ncard_coe_finset]; exact Finset.card_image_le
  have h0 : τ ≤ c → Zn ω p b a β n = 0 := fun hτ => by
    have : (Zn ω p b a β n : ℝ) < 1 := (key.trans_lt a1').trans_le (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hS))
    exact Nat.lt_one_iff.1 (by exact_mod_cast this)
  refine ⟨?_, h0⟩
  rcases le_total τ c with hτ | hτ
  · rw [h0 hτ, Nat.cast_zero]; positivity
  · refine (key.trans a1'.le).trans ?_
    rw [← exp_rpow]; exact Real.rpow_le_rpow (by positivity) hn1 (by linarith)

end PartialCubeProfiles
