import Conjectures.PlanarShortWindows.CoverRange

/-! # The limiting upper bound for covering the range -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι}

lemma al_lim' {x L : ι → ℝ} {a : ℝ} (hL : Tendsto L l atTop)
    (h : Tendsto (fun i => Real.log (x i) / L i) l (𝓝 a)) (C : ℝ) :
    Tendsto (fun i => (al (x i) + C) / L i) l (𝓝 (κ * a)) := by
  have h1 := (h.const_mul κ).add (hL.inv_tendsto_atTop.const_mul (c₀ + C))
  rw [mul_zero, add_zero] at h1
  refine h1.congr fun i => ?_
  unfold al; simp only [Pi.inv_apply]; ring

lemma log_mul_lim {x L : ι → ℝ} {a c : ℝ} (hL : Tendsto L l atTop) (hc : 0 < c) (hx : ∀ᶠ i in l, 0 < x i)
    (h : Tendsto (fun i => Real.log (x i) / L i) l (𝓝 a)) :
    Tendsto (fun i => Real.log (c * x i) / L i) l (𝓝 a) := by
  have h1 := h.add (hL.inv_tendsto_atTop.const_mul (Real.log c))
  rw [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hx] with i hi
  rw [Real.log_mul hc.ne' hi.ne']; simp only [Pi.inv_apply]; ring

lemma log_floor_lim {m : ι → ℕ} (hm : Tendsto m l atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => Real.log (⌊(m i : ℝ) ^ a⌋₊ : ℕ) / Real.log (m i)) l (𝓝 a) := by
  have hL : Tendsto (fun i => Real.log (m i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  have h1 : Tendsto (fun i => a - Real.log 2 * (Real.log (m i))⁻¹) l (𝓝 a) := by
    have := (hL.inv_tendsto_atTop.const_mul (Real.log 2)).const_sub a; simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [hL.eventually_gt_atTop 0, (nat_rpow_top hm ha).eventually_ge_atTop 1, hm.eventually_gt_atTop 0]
      with i h2 h3 h4
    have h0 : (0 : ℝ) < m i := by exact_mod_cast h4
    have h5 : (1 : ℝ) ≤ (⌊(m i : ℝ) ^ a⌋₊ : ℕ) := by exact_mod_cast Nat.floor_pos.2 h3
  · rw [le_div_iff₀ h2, sub_mul, mul_assoc, inv_mul_cancel₀ h2.ne', mul_one]
    have h6 := Nat.lt_floor_add_one ((m i : ℝ) ^ a)
    have h7 : (m i : ℝ) ^ a ≤ 2 * (⌊(m i : ℝ) ^ a⌋₊ : ℕ) := by linarith
    have h8 := Real.log_le_log (by linarith) h7
    rw [Real.log_rpow h0, Real.log_mul two_ne_zero (by linarith)] at h8; linarith
  · rw [div_le_iff₀ h2, ← Real.log_rpow h0]
    exact Real.log_le_log (by linarith) (Nat.floor_le (by linarith))

lemma sq_ratio {x L T : ι → ℝ} {a s : ℝ} (ha : 0 < a) (hL : Tendsto L l atTop)
    (h : Tendsto (fun i => x i / L i) l (𝓝 a)) (hT : Tendsto (fun i => T i / L i ^ 2) l (𝓝 s)) :
    Tendsto (fun i => T i / x i ^ 2) l (𝓝 (s / a ^ 2)) := by
  refine (hT.div (h.pow 2) (by positivity)).congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with i hi
  simp only [Pi.div_apply]
  rw [div_pow, div_div_div_cancel_right₀ (by positivity)]

/-- **Equation (6), upper bound.** -/
lemma cover_up (hD : DPRZ) {m t : ι → ℕ} (hm : Tendsto m l atTop) {s : ℝ} (hs : 0 < s)
    (ht : Tendsto (fun i => Real.log (t i) / Real.log (m i) ^ 2) l (𝓝 s)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, PP {p | unv (rng (m i) p.1) (t i) p.2 = ∅} ≤ Real.exp (-1 / s) + ε := by
  have hκ := κ_pos
  have hL : Tendsto (fun i => Real.log (m i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  -- the exponent
  obtain ⟨α, hα, hα2, hαε⟩ : ∃ α : ℝ, 0 < α ∧ α < 1 / 2 ∧ Real.exp (-4 * α ^ 2 / s) < Real.exp (-1 / s) + ε / 4 := by
    have h1 : Tendsto (fun α : ℝ => Real.exp (-4 * α ^ 2 / s)) (𝓝[<] (1 / 2)) (𝓝 (Real.exp (-1 / s))) := by
      have : Continuous fun α : ℝ => Real.exp (-4 * α ^ 2 / s) := by fun_prop
      have h2 := (this.tendsto (1 / 2)).mono_left (nhdsWithin_le_nhds (s := Iio (1 / 2)))
      rwa [show -4 * (1 / 2 : ℝ) ^ 2 / s = -1 / s by ring] at h2
    obtain ⟨α, h3, h4, h5⟩ := ((h1.eventually_lt_const (show _ < Real.exp (-1 / s) + ε / 4 by linarith)).and
      (((eventually_gt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    exact ⟨α, h4, h5, h3⟩
  set β := (1 / 2 - α) / 2 with hβd
  have hβ : 0 < β := by rw [hβd]; linarith
  have hαβ : α + β < 1 / 2 := by rw [hβd]; linarith
  obtain ⟨M, hM1, hMε⟩ : ∃ M : ℕ, 1 ≤ M ∧ α / (α + M * β) < ε / 4 := by
    have h1 : Tendsto (fun M : ℕ => α / (α + M * β)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hβ))
    obtain ⟨M, h2, h3⟩ := ((h1.eventually_lt_const (show 0 < ε / 4 by linarith)).and (eventually_ge_atTop 1)).exists
    exact ⟨M, h3, h2⟩
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hden : 0 < α + M * β := by positivity
  let w : ι → ℕ := fun i => ⌊(m i : ℝ) ^ α⌋₊
  let U : ι → ℝ := fun i => (m i : ℝ) ^ (α + β)
  have hw : Tendsto w l atTop := tendsto_nat_floor_atTop.comp (nat_rpow_top hm hα)
  have hw0 : ∀ᶠ i in l, (0 : ℝ) < w i := by
    filter_upwards [hw.eventually_gt_atTop 0] with i hi using by exact_mod_cast hi
  have hlw : Tendsto (fun i => Real.log (w i) / Real.log (m i)) l (𝓝 α) := log_floor_lim hm hα
  have hlB := log_mul_lim hL (show (0 : ℝ) < 4 * M + 1 by positivity) hw0 hlw
  have hlU : Tendsto (fun i => Real.log (U i / 2) / Real.log (m i)) l (𝓝 (α + β)) := by
    have h1 : Tendsto (fun i => Real.log (U i) / Real.log (m i)) l (𝓝 (α + β)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hm.eventually_gt_atTop 0, hL.eventually_gt_atTop 0] with i hi h2
      rw [Real.log_rpow (by exact_mod_cast hi)]; field_simp
    refine (log_mul_lim hL (show (0 : ℝ) < 1 / 2 by norm_num) ?_ h1).congr fun i => by
      rw [show (1 / 2 : ℝ) * U i = U i / 2 by ring]
    filter_upwards [hm.eventually_gt_atTop 0] with i hi using Real.rpow_pos_of_pos (by exact_mod_cast hi) _
  -- the meeting probability
  have hmeet : Tendsto (fun i => meet M (w i) (m i) (U i)) l (𝓝 (M * β / (α + M * β))) := by
    have a1 := (al_lim' hL hlU (-C₀)).const_mul (M : ℝ)
    have a2 := (al_lim' hL hlB C₀).const_mul (M : ℝ)
    have a3 := (al_lim' hL hlw (-C₀)).const_mul ((M : ℝ) - 1)
    have h1 := ((a1.sub a2).div (a1.sub a3) (by
      have : (M : ℝ) * (κ * (α + β)) - (M - 1) * (κ * α) = κ * (α + M * β) := by ring
      rw [this]; positivity)).sub (stay_small hm (by positivity : 0 < α + β) hαβ)
    rw [sub_zero, show ((M : ℝ) * (κ * (α + β)) - M * (κ * α)) / (M * (κ * (α + β)) - (M - 1) * (κ * α)) =
      M * β / (α + M * β) by
        rw [show (M : ℝ) * (κ * (α + β)) - M * (κ * α) = κ * (M * β) by ring,
          show (M : ℝ) * (κ * (α + β)) - (M - 1) * (κ * α) = κ * (α + M * β) by ring, mul_div_mul_left _ _ hκ.ne']] at h1
    refine h1.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with i hi
    simp only [Pi.div_apply]
    rw [meet, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← sub_div,
      div_div_div_cancel_right₀ hi.ne']
    simp only [← sub_eq_add_neg, U]
  -- coverage of disks
  have hv : 0 < s / α ^ 2 := by positivity
  have hexp : Real.exp (-4 / (s / α ^ 2)) = Real.exp (-4 * α ^ 2 / s) := by congr 1; field_simp
  have hwB : Tendsto (fun i => (4 * M + 1) * w i) l atTop := hw.const_mul_atTop' (by omega)
  have hbig := cov_lim hD hwB hv (by
    have := sq_ratio hα hL hlB ht
    refine this.congr fun i => by push_cast; rfl)
  have hT0 : Tendsto (fun i => Real.log (t i)) l atTop := by
    have h1 := ht.pos_mul_atTop hs ((tendsto_pow_atTop two_ne_zero).comp hL)
    refine h1.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with i hi
    simp only [Function.comp]; field_simp
  have htt : Tendsto t l atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hT0.eventually_gt_atTop (Real.log a), hT0.eventually_gt_atTop 0] with i h1 h2
    by_contra h3
    have h4 : (t i : ℝ) ≤ a := by exact_mod_cast (not_le.1 h3).le
    rcases Nat.eq_zero_or_pos (t i) with h5 | h5
    · rw [h5] at h2; simp at h2
    · linarith [Real.log_le_log (by exact_mod_cast h5) h4]
  have ht2 : Tendsto (fun i => Real.log ((2 * t i : ℕ) : ℝ) / Real.log (m i) ^ 2) l (𝓝 s) := by
    have h1 := log_mul_lim ((tendsto_pow_atTop two_ne_zero).comp hL) (show (0 : ℝ) < 2 by norm_num)
      (by filter_upwards [htt.eventually_gt_atTop 0] with i hi using (by exact_mod_cast hi : (0 : ℝ) < t i)) ht
    refine h1.congr fun i => by push_cast; rfl
  have hsmall := cov_lim hD hw hv (sq_ratio hα hL hlw ht2)
  rw [hexp] at hbig hsmall
  -- the centres are hit
  set δ := min (1 / 2) (ε / (8 * M)) with hδd
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hδM : M * δ ≤ ε / 8 := by
    have h1 : δ ≤ ε / (8 * M) := min_le_right _ _
    calc M * δ ≤ M * (ε / (8 * M)) := by gcongr
      _ = ε / 8 := by field_simp
  have hhit := hit_one_lim htt (s := fun i => 4 * M * (w i : ℝ))
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hw).const_mul_atTop (by positivity)) (by
      have h1 := (log_mul_lim hL (show (0 : ℝ) < 4 * M by positivity) hw0 hlw).div_atTop
        (ht.pos_mul_atTop hs hL)
      refine h1.congr' ?_
      filter_upwards [hL.eventually_gt_atTop 0] with i hi
      field_simp) hδ
  have hsum : Tendsto (fun i => (M : ℝ) * (Pr (Cov (w i) 0 (2 * t i)) - Pr (Cov ((4 * M + 1) * w i) 0 (t i)))) l (𝓝 0) := by
    have := (hsmall.sub hbig).const_mul (M : ℝ); simpa using this
  have hUw : ∀ᶠ i in l, 2 * ((4 * M + 1) * (w i : ℝ)) ≤ U i := by
    have h1 : Tendsto (fun i => (m i : ℝ) ^ β) l atTop := nat_rpow_top hm hβ
    filter_upwards [h1.eventually_ge_atTop (2 * (4 * M + 1)), hm.eventually_gt_atTop 0] with i h2 h3
    have h0 : (0 : ℝ) < m i := by exact_mod_cast h3
    have h4 : (w i : ℝ) ≤ (m i : ℝ) ^ α := Nat.floor_le (by positivity)
    calc 2 * ((4 * M + 1) * (w i : ℝ)) = (w i : ℝ) * (2 * (4 * M + 1)) := by ring
      _ ≤ (m i : ℝ) ^ α * (m i : ℝ) ^ β := by gcongr
      _ = U i := (Real.rpow_add h0 _ _).symm
  have hlast : 1 - M * β / (α + M * β) < ε / 4 := by
    have : 1 - M * β / (α + M * β) = α / (α + M * β) := by field_simp; ring
    rw [this]; exact hMε
  have hmp : ∀ᶠ i in l, (M - 1 : ℝ) * (al (w i) - C₀) < M * (al (U i / 2) - C₀) := by
    have h1 := ((al_lim' hL hlU (-C₀)).const_mul (M : ℝ)).sub ((al_lim' hL hlw (-C₀)).const_mul ((M : ℝ) - 1))
    have h2 : 0 < (M : ℝ) * (κ * (α + β)) - (M - 1) * (κ * α) := by
      rw [show (M : ℝ) * (κ * (α + β)) - (M - 1) * (κ * α) = κ * (α + M * β) by ring]; positivity
    filter_upwards [h1.eventually_const_lt h2, hL.eventually_gt_atTop 0] with i h3 h4
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, lt_div_iff₀ h4, zero_mul, sub_pos] at h3
    simpa only [← sub_eq_add_neg] using h3
  filter_upwards [hUw, hmp, hw.eventually_ge_atTop 1, hm.eventually_gt_atTop 0, hhit,
    hmeet.eventually_const_lt (show 1 - ε / 4 < M * β / (α + M * β) by linarith),
    hbig.eventually_lt_const hαε, hsum.eventually_lt_const (show 0 < ε / 8 by linarith)] with i h1 h2 h3 h4 h5 h6 h7 h8
  refine (cover_split (M := M) (w := w i) (t := t i) fun y hy => meet_le hM1 h3 h4 h1 h2 hy).trans ?_
  have h9 : ∀ a : Fin M, Pr (Cov (w i) (ctr (w i) a) (t i)) ≤ Pr (Cov (w i) 0 (2 * t i)) + δ := by
    intro a
    have h10 := h5 (-(ctr (w i) a)) (by
      rw [nm_neg, nm_ctr]
      have h3 : ((a : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast a.2
      calc 4 * (w i : ℝ) * ((a : ℕ) + 1) ≤ 4 * (w i : ℝ) * M := by gcongr
        _ = _ := by ring)
    have h11 := cov_shift (w i) (ctr (w i) a) (t i)
    have h12 := Pr_nonneg (Cov (w i) (ctr (w i) a) (t i))
    have h13 := Pr_le_one (Cov (w i) (ctr (w i) a) (t i))
    nlinarith
  have h14 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin M))) =>
    sub_le_sub_right (h9 a) (Pr (Cov ((4 * M + 1) * w i) 0 (t i)))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h14
  have h15 : (M : ℝ) * (Pr (Cov (w i) 0 (2 * t i)) + δ - Pr (Cov ((4 * M + 1) * w i) 0 (t i))) =
      M * (Pr (Cov (w i) 0 (2 * t i)) - Pr (Cov ((4 * M + 1) * w i) 0 (t i))) + M * δ := by ring
  rw [h15] at h14
  linarith

end PlanarShortWindows
