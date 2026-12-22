import Conjectures.TutteGrowth.Seq.Interior
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The limit at weight one

The sum at weight `1` is compared with the sum at a weight slightly below `1`.  For negative `c` the
comparison uses a net of pins.  The limit is the value of `phi` at the least fixed point.
-/

namespace TutteGrowth

open Filter Topology

universe u

variable {w c z t r : ℝ} {d k : ℕ}

namespace GSeq

variable (G : GSeq.{u} d)

theorem exists_radius {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ R : ℕ, (2 * (R + 1 : ℕ) + 1 : ℕ) * a / 2 ^ (R + 1) < ε := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))).const_mul (3 * a)
  rw [mul_zero] at h
  obtain ⟨m, hm⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hε))
  refine ⟨m, lt_of_le_of_lt ?_ (hm (m + 1) (Nat.le_succ m))⟩
  rw [pow_one, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  nlinarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) m)]

/-- **Comparison of the weights `z` and `1`.** -/
theorem compare_one (hw : 0 < w) (hc : -1 - w < c) (hc0 : c ≠ 0) (hd : 3 ≤ d) {ε : ℝ}
    (hε : 0 < ε) : ∃ z₀ < 1, ∀ z, 0 < z → z₀ < z → z < 1 → ∀ᶠ n in atTop,
      |Real.log (Z w c ⊥ (G.E n) (pw z (G.P n))) / G.N n -
        Real.log (Z w c ⊥ (G.E n) (pw 1 (G.P n))) / G.N n| ≤ ε := by
  rcases lt_or_gt_of_ne hc0 with hc0 | hc0
  · -- negative `c`
    set C := pinCost w c with hCdef
    have hC : 1 ≤ C := one_le_pinCost hc hc0
    have hC0 : 0 < C := one_pos.trans_le hC
    have hl : 0 ≤ Real.log C := Real.log_nonneg hC
    obtain ⟨R, hR⟩ := exists_radius hl (show 0 < ε / 3 by positivity)
    set m := R + 1 with hm
    have hp : 0 < C ^ (2 * m) := pow_pos hC0 _
    refine ⟨1 - ε / 3 / C ^ (2 * m), sub_lt_self _ (by positivity), fun z hz0 hz hz1 => ?_⟩
    have hz' : (1 - z) * C ^ (2 * m) ≤ ε / 3 := by
      rw [← le_div_iff₀ hp]; linarith
    have hB := ((G.bad_tendsto ((R + 1) * (d + 2) + d)).const_mul
      (((2 * m + 1 : ℕ) : ℝ) * Real.log C)).eventually
        (gt_mem_nhds (by rw [mul_zero]; exact (show 0 < ε / 3 by positivity)))
    filter_upwards [hB, G.eventually_N_pos] with n hB hN
    set B := G.bad ((R + 1) * (d + 2) + d) n
    obtain ⟨Q, M, hPQ, hnet, hM, hZ⟩ := exists_net (R := m) (K := 2 ^ m) hw hc hc0 (G.pinned n)
      (B := B) fun v hv => G.ball_card hd R hv
    have p₁ := (box_pw zero_le_one le_rfl (G.pinned n)).Z_pos hw hc hc0.ne
    have p₂ := (box_pw zero_le_one le_rfl ((G.pinned n).mono hPQ)).Z_pos hw hc hc0.ne
    have p₃ := (box_pw hz0.le hz1.le (G.pinned n)).Z_pos hw hc hc0.ne
    have h1z : 0 ≤ (1 - z) * C ^ (2 * m) := mul_nonneg (by linarith) hp.le
    have h₁ := Real.log_le_log p₁ (Z_one_le_pw hw hc hc0 hz0.le hz1.le (G.pinned n))
    have h₂ := Real.log_le_log p₃ ((Z_pw_mono hw hc hc0 hz0.le hz1.le (G.pinned n) hPQ).trans
      (Z_pw_le_one hw hc hc0 hz0.le hz1.le ((G.pinned n).mono hPQ) hnet))
    rw [Real.log_mul (by positivity) p₂.ne', Real.log_pow] at h₂
    have h₃ := Real.log_le_log p₂ hZ
    rw [Real.log_mul (by positivity) p₁.ne', Real.log_pow, Real.log_pow] at h₃
    have h₄ : Real.log (1 + (1 - z) * C ^ (2 * m)) ≤ ε / 3 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h₅ : (M : ℝ) ≤ G.N n / 2 ^ m + B.card := by
      have : (2 : ℝ) ^ m * M ≤ G.N n + 2 ^ m * B.card := by rw [N]; exact_mod_cast hM
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      linarith
    have h₆ : (M : ℝ) * (((2 * m + 1 : ℕ) : ℝ) * Real.log C) ≤ 2 * (ε / 3) * G.N n := by
      have h₇ : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * Real.log C := mul_nonneg (Nat.cast_nonneg _) hl
      refine (mul_le_mul_of_nonneg_right h₅ h₇).trans ?_
      rw [add_mul]
      have h₈ : G.N n / 2 ^ m * (((2 * m + 1 : ℕ) : ℝ) * Real.log C) ≤ ε / 3 * G.N n := by
        rw [div_mul_eq_mul_div, mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right hR.le hN.le
      have h₉ : (B.card : ℝ) * (((2 * m + 1 : ℕ) : ℝ) * Real.log C) ≤ ε / 3 * G.N n := by
        rw [← mul_div_assoc, div_lt_iff₀ hN] at hB
        linarith
      linarith
    have h₁₀ := mul_le_mul_of_nonneg_left h₄ hN.le
    rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN, abs_of_nonneg (by linarith)]
    have : (Fintype.card (G.V n) : ℝ) = G.N n := rfl
    rw [this] at h₂
    linarith
  · -- positive `c`
    refine ⟨Real.exp (-ε), Real.exp_zero ▸ Real.exp_lt_exp.2 (by linarith), fun z hz0 hz hz1 => ?_⟩
    filter_upwards [G.eventually_N_pos] with n hN
    obtain ⟨h₁, h₂⟩ := Z_one_le hw hc0 hz0 hz1.le (G.pinned n)
    have p₁ := (box_pw zero_le_one le_rfl (G.pinned n)).Z_pos hw hc hc0.ne'
    have p₃ := (box_pw hz0.le hz1.le (G.pinned n)).Z_pos hw hc hc0.ne'
    have h₃ := Real.log_le_log (by positivity) h₁
    rw [Real.log_mul (by positivity) p₁.ne', Real.log_pow] at h₃
    have h₄ := Real.log_le_log p₃ h₂
    have h₅ : -ε ≤ Real.log z := ((Real.lt_log_iff_exp_lt hz0).2 hz).le
    have h₆ := mul_le_mul_of_nonneg_left h₅ hN.le
    have : (Fintype.card (G.V n) : ℝ) = G.N n := rfl
    rw [this] at h₃
    rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN, abs_of_nonpos (by linarith)]
    linarith

end GSeq

/-! ### The least fixed point -/

/-- `r` is the least fixed point of `ff ^ k` in the unit interval. -/
structure IsRoot (w c : ℝ) (k : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  le_one : r ≤ 1
  eq : ff w c r ^ k = r
  least : ∀ t, 0 ≤ t → t ≤ 1 → ff w c t ^ k = t → r ≤ t

theorem zf_eq_one_iff (hw : 0 < w) (hc : -1 - w < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    zf w c k t = 1 ↔ ff w c t ^ k = t := by
  rw [zf, div_eq_one_iff_eq (pow_pos (ff_pos hw hc h0 h1) k).ne', eq_comm]

theorem exists_isRoot (hw : 0 < w) (hc : -1 - w < c) (hk : 1 ≤ k) : ∃ r, IsRoot w c k r := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ∩ zf w c k ⁻¹' {1}) :=
    isCompact_Icc.of_isClosed_subset
      ((continuousOn_zf hw hc hk).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      Set.inter_subset_left
  obtain ⟨r, ⟨hr, hr1⟩, hmin⟩ := hK.exists_isLeast
    ⟨1, ⟨zero_le_one, le_rfl⟩, zf_one hc⟩
  have hr1 : zf w c k r = 1 := hr1
  refine ⟨r, hr.1.lt_of_ne ?_, hr.2, (zf_eq_one_iff hw hc hr.1 hr.2).1 hr1, fun t h0 h1 ht =>
    hmin ⟨⟨h0, h1⟩, (zf_eq_one_iff hw hc h0 h1).2 ht⟩⟩
  rintro rfl
  rw [zf_zero] at hr1
  exact zero_ne_one hr1

theorem IsRoot.zf_lt (h : IsRoot w c k r) (hw : 0 < w) (hc : -1 - w < c) (hk : 1 ≤ k)
    (h0 : 0 ≤ t) (h1 : t < r) : zf w c k t < 1 := by
  by_contra hz
  push Not at hz
  have ht1 : t ≤ 1 := h1.le.trans h.le_one
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc h0
    ((continuousOn_zf hw hc hk).mono (Set.Icc_subset_Icc_right ht1))
    (show (1 : ℝ) ∈ Set.Icc (zf w c k 0) (zf w c k t) from ⟨by rw [zf_zero]; exact zero_le_one, hz⟩)
  have hs1 : s ≤ 1 := hs.2.trans ht1
  exact absurd (h.least s hs.1 hs1 ((zf_eq_one_iff hw hc hs.1 hs1).1 he))
    (not_le.2 (hs.2.trans_lt h1))

theorem IsRoot.nhds_le (h : IsRoot w c k r) : 𝓝[<] r ≤ 𝓝[Set.Icc 0 1] r :=
  nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT h.pos)
    fun _ ht => ⟨ht.1.le, ht.2.le.trans h.le_one⟩)

theorem IsRoot.fQ_nonneg (h : IsRoot w c k r) (hw : 0 < w) (hc : -1 - w < c) (hc1 : c ≤ 1)
    (hk : 1 ≤ k) : 0 ≤ fQ w c k r := by
  have hcont : Tendsto (fQ w c k) (𝓝[<] r) (𝓝 (fQ w c k r)) := by
    have : Continuous (fQ w c k) := by unfold fQ fA fB; fun_prop
    exact this.continuousAt.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT h.pos] with t ht
  exact (fQ_pos hw hc hc1 hk ht.1.le (ht.2.trans_le h.le_one)
    (h.zf_lt hw hc hk ht.1.le ht.2)).le

theorem IsRoot.fJ_pos (h : IsRoot w c k r) (hw : 0 < w) (hc : -1 - w < c) (hc1 : c ≤ 1)
    (hk : 2 ≤ k) : 0 < fJ w c r := by
  have hQ := h.fQ_nonneg hw hc hc1 (by omega)
  rw [fJ_eq (k := k)]
  have h₂ : (0 : ℝ) < k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h₃ : 0 < w * (1 + w + c) := mul_pos hw (by linarith)
  have := mul_pos (mul_pos h₂ h₃) h.pos
  linarith

/-- **The limit at weight one.** -/
theorem GSeq.tendsto_log_Z_one (G : GSeq.{u} d) (hw : 0 < w) (hc : -1 - w < c) (hc0 : c ≠ 0)
    (hc1 : c ≤ 1) (hd : 3 ≤ d) (h : IsRoot w c (d - 1) r) :
    Tendsto (fun n => Real.log (Z w c ⊥ (G.E n) (pw 1 (G.P n))) / G.N n) atTop
      (𝓝 (phi w c (d - 1) r)) := by
  have hk : 1 ≤ d - 1 := by omega
  have hphi : Tendsto (phi w c (d - 1)) (𝓝[<] r) (𝓝 (phi w c (d - 1) r)) := by
    have hA := fA_pos hw hc h.pos.le h.le_one
    have hJ := h.fJ_pos hw hc hc1 (by omega)
    have cA : Continuous (fA w c) := by unfold fA; fun_prop
    have cJ : Continuous (fJ w c) := by unfold fJ fA fB; fun_prop
    exact ((continuousAt_const.mul (cA.continuousAt.log hA.ne')).sub
      (continuousAt_const.mul (cJ.continuousAt.log hJ.ne'))).mono_left nhdsWithin_le_nhds
  have hzf : Tendsto (zf w c (d - 1)) (𝓝[<] r) (𝓝 1) := by
    have := (continuousOn_zf hw hc hk r ⟨h.pos.le, h.le_one⟩).mono_left h.nhds_le
    rwa [(zf_eq_one_iff hw hc h.pos.le h.le_one).2 h.eq] at this
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z₀, hz₀, hcmp⟩ := G.compare_one hw hc hc0 hd (show 0 < ε / 4 by positivity)
  obtain ⟨T, ⟨h₁, h₂⟩, hT⟩ := (((Metric.tendsto_nhds.1 hphi) (ε / 4) (by positivity)).and
    (hzf.eventually (lt_mem_nhds hz₀))).and (Ioo_mem_nhdsLT h.pos) |>.exists
  have hT1 : T < 1 := hT.2.trans_le h.le_one
  have hz1 := h.zf_lt hw hc hk hT.1.le hT.2
  have h₃ := G.tendsto_log_Z hw hc hc0 hc1 hd hT.1.le hT1 hz1
  filter_upwards [(Metric.tendsto_nhds.1 h₃) (ε / 4) (by positivity),
    hcmp _ (GSeq.zf_pos hw hc hT.1 hT1.le) h₂ hz1] with n h₄ h₅
  rw [Real.dist_eq] at h₁ h₄ ⊢
  rw [abs_lt] at h₁ h₄ ⊢
  rw [abs_le] at h₅
  constructor <;> linarith

end TutteGrowth
