import Conjectures.PlanarShortWindows.Core

/-! # The relative estimate for the tail

Equation (10) of the written proof, first at the exit from a disk and then at a fixed time. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

lemma Pr_not_Cnt (r G : ℝ) (k : ℕ) : Pr {ω | ¬ k ≤ Cnt r G ω} = 1 - Pr {ω | k ≤ Cnt r G ω} :=
  Pr_compl (show MeasurableSet {ω | k ≤ Cnt r G ω} from measurable_Cnt _ _ (MeasurableSet.of_discrete (s := Ici k)))

lemma nm_pos_le (ω : Steps) (j : ℕ) : nm (pos ω j) ≤ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pos_succ]; push_cast; exact (nm_step_le _ _).trans (by linarith)

/-- Real arithmetic for the lower bound. -/
lemma low_arith {P i₀ J p x δ ε B u : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hx : 0 ≤ x) (hi : 0 ≤ i₀)
    (hi2 : i₀ ≤ 1) (hi1 : i₀ ≤ ε / 4) (hδε : 2 * δ ≤ ε / 4) (hp : 0 ≤ p) (hpε : p ≤ ε / 20)
    (hJ : 1 - Real.exp (-((1 - δ) * u)) ≤ J) (hu : (1 - δ) * x ≤ u) (hB : B ≤ 4 * x)
    (h : (1 - i₀) * J ≤ P + min 1 B * p) : (1 - ε) * (1 - Real.exp (-x)) ≤ P := by
  set D := 1 - Real.exp (-x) with hD
  have hD0 : 0 ≤ D := by rw [hD, sub_nonneg, Real.exp_le_one_iff]; linarith
  have h1 : (1 - δ) * ((1 - δ) * D) ≤ J := by
    have h2 := exp_scale_down (a := (1 - δ) * (1 - δ)) (by nlinarith) (by nlinarith) x
    have h3 : Real.exp (-((1 - δ) * u)) ≤ Real.exp (-((1 - δ) * (1 - δ) * x)) :=
      Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1 - δ by linarith); linarith)
    linarith
  have h4 : min 1 B ≤ 5 * D := (min_le_min_left 1 hB).trans ((min_le_exp (by norm_num) hx).trans (by linarith))
  have h5 : min 1 B * p ≤ 5 * D * p := mul_le_mul_of_nonneg_right h4 hp
  have h6 : D * p ≤ D * (ε / 20) := mul_le_mul_of_nonneg_left hpε hD0
  have hDJ : (1 - 2 * δ) * D ≤ J := by
    have : 0 ≤ δ * δ * D := by positivity
    linarith
  have h9 := mul_le_mul_of_nonneg_left hDJ (show 0 ≤ 1 - i₀ by linarith)
  have h10 : i₀ * D ≤ ε / 4 * D := mul_le_mul_of_nonneg_right hi1 hD0
  have h11 : δ * D ≤ ε / 8 * D := mul_le_mul_of_nonneg_right (by linarith) hD0
  have h12 : 0 ≤ i₀ * (δ * D) := by positivity
  have h13 : 0 ≤ ε * D := mul_nonneg (by linarith) hD0
  linarith

/-- Real arithmetic for the upper bound. -/
lemma up_arith {P i₀ J p x δ ε B C X u : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hi : 0 ≤ i₀)
    (hδ1 : δ < 1) (hδε : 5 * δ ≤ ε / 4) (hpε : p ≤ ε / 16) (hC : 0 ≤ C) (hiC : (C + 1) * i₀ ≤ ε / 8)
    (hJ : J ≤ 1 - Real.exp (-((1 + δ) * u))) (hu : u ≤ (1 + 2 * δ) * x) (hB : B ≤ ε / 16 * x) (hX : X ≤ C * x)
    (h : P ≤ J + min p B + min 1 X * i₀) : P ≤ (1 + ε) * (1 - Real.exp (-x)) := by
  set D := 1 - Real.exp (-x) with hD
  have hD0 : 0 ≤ D := by rw [hD, sub_nonneg, Real.exp_le_one_iff]; linarith
  have hε : 0 < ε := by linarith
  have h1 : J ≤ (1 + ε / 4) * D := by
    have h2 := exp_scale_up (a := (1 + δ) * (1 + 2 * δ)) (by nlinarith) x
    have h3 : Real.exp (-((1 + δ) * (1 + 2 * δ) * x)) ≤ Real.exp (-((1 + δ) * u)) :=
      Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1 + δ by linarith); linarith)
    have h4 : (1 + δ) * (1 + 2 * δ) * D ≤ (1 + ε / 4) * D := mul_le_mul_of_nonneg_right (by nlinarith) hD0
    linarith
  have h5 : min p B ≤ ε / 8 * D := by
    have h6 : min p B ≤ ε / 16 * min 1 (1 * x) := by
      rw [mul_min_of_nonneg _ _ (by positivity), mul_one, one_mul]; exact min_le_min hpε hB
    have h7 := mul_le_mul_of_nonneg_left (min_le_exp zero_le_one hx) (show 0 ≤ ε / 16 by positivity)
    linarith
  have h8 : min 1 X * i₀ ≤ ε / 8 * D := by
    have h9 : min 1 X ≤ (C + 1) * D := (min_le_min_left 1 hX).trans (min_le_exp hC hx)
    have h10 := mul_le_mul_of_nonneg_right h9 hi
    have h11 := mul_le_mul_of_nonneg_right hiC hD0
    linarith
  have : 0 ≤ ε * D := by positivity
  linarith

variable {ι : Type*} {l : Filter ι} {n m : ι → ℕ} {t : ι → ℝ}

/-- The argument of the exponential in (10), with `log n` replaced by `H`. -/
noncomputable def xx (m : ℕ) (H t : ℝ) : ℝ := min t (Real.log m) * Real.log m / H

lemma two_log_pow (k : ℕ) (hk : 0 < k) (a : ℝ) : 2 * Real.log ((k : ℝ) ^ (a / 2)) = a * Real.log k := by
  rw [Real.log_rpow (by exact_mod_cast hk)]; ring

/-- The relative estimate at the exit from a disk, when the relative position converges. -/
lemma tail_exit' [l.NeBot] (hD : DPRZ) (h : Win l n m) {a : ℝ} (ha : 0 < a) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht : ∀ i, t₀ ≤ t i) {α : ℝ}
    (hα : Tendsto (fun i => min (t i) (Real.log (m i)) / Real.log (m i)) l (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (1 - ε) * (1 - Real.exp (-xx (m i) (a * Real.log (n i)) (t i))) ≤
        PP {p | Big (t i) (rng (m i) p.1) (unvG ((n i : ℝ) ^ (a / 2)) (rng (m i) p.1) p.2)} ∧
      PP {p | Big (t i) (rng (m i) p.1) (unvG ((n i : ℝ) ^ (a / 2)) (rng (m i) p.1) p.2)} ≤
        (1 + ε) * (1 - Real.exp (-xx (m i) (a * Real.log (n i)) (t i))) := by
  have hc := cc_pos
  obtain ⟨b, r, hM, hsharp⟩ := sharp hD h.m_top ht₀ ht hα
  have hL := h.L_top
  set δ := min (ε / 20) (1 / 2) with hδd
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδε : 5 * δ ≤ ε / 4 := by have := min_le_left (ε / 20) (1 / 2); linarith
  obtain ⟨hlow, hup⟩ := hsharp δ hδ hδ1
  have hW := (h.far hM).wide ha
  have hW2 : Wide l (fun i => 2 * (m i : ℝ)) fun i => (n i : ℝ) ^ (a / 2) := by
    refine Far.wide (r := fun i => 2 * (m i : ℝ)) ⟨h.n_top, ?_, ?_⟩ ha
    · exact (tendsto_natCast_atTop_atTop.comp h.m_top).const_mul_atTop two_pos
    · refine log_mul_lim h.H_top two_pos ?_ h.small
      filter_upwards [h.m_top.eventually_gt_atTop 0] with i hi; exact_mod_cast hi
  set C := 64 * (2 / t₀ + 1) with hC
  have hC0 : 0 < C := by positivity
  -- the length of the initial segment in the sum
  obtain ⟨A, hA1, hA⟩ : ∃ A : ℝ, 1 ≤ A ∧ 2 * cc / t₀ * (24 / cc * Real.exp (-(A * cc / 2))) < ε / 32 := by
    have h1 : Tendsto (fun A : ℝ => 2 * cc / t₀ * (24 / cc * Real.exp (-(A * cc / 2)))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun A : ℝ => A * cc / 2) atTop atTop := (tendsto_id.atTop_mul_const hc).atTop_div_const two_pos
      have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (24 / cc)).const_mul (2 * cc / t₀)
      simpa using this
    obtain ⟨A, h2, h3⟩ := ((h1.eventually_lt_const (show 0 < ε / 32 by positivity)).and (eventually_ge_atTop 1)).exists
    exact ⟨A, h3, h2⟩
  have hup' : Tendsto (fun i => 2 * cc / t₀ * (2 * A * PP {p | Inside (r i) (rng (m i) p.1) ∧ Big (t i) (rng (m i) p.1)
        (mis (r i) (rng (m i) p.1) (kk (m i) (min (t i) (Real.log (m i))) δ) p.2)})) l (𝓝 0) := by
    have := (hup.const_mul (2 * A)).const_mul (2 * cc / t₀); simpa using this
  filter_upwards [hW.ev, cnt_bounds hW hδ, ev_le_of_lim hW.lamL_lim (show cc < 2 * cc by linarith),
    hlow.eventually_lt_const (show 0 < ε / 20 by positivity), hup.eventually_lt_const (show 0 < ε / 16 by positivity),
    hup'.eventually_lt_const (show 0 < ε / 32 by positivity),
    (inside_lim hM).eventually_lt_const (show 0 < min (ε / 4) (ε / 8 / (C + 1)) by positivity),
    hL.eventually_ge_atTop (max (max 1 t₀) (cc / (δ * t₀))), hL.eventually_ge_atTop cc,
    big_markov hM (show 0 < δ / 4 by positivity), cond_tail h.m_top hW2, h.n_top.eventually_gt_atTop 0,
    h.H_top.eventually_gt_atTop 0, h.m_top.eventually_ge_atTop 1]
    with i ⟨e1, e2, e3, e4, e5, e6, e7⟩ h1 h2 h3 h4 h5 h6 h7 hLc h8 h9 h10 h11 h12
  have hr : 2 ≤ r i := by linarith
  have hlog := two_log_pow (n i) h10 a
  set G := (n i : ℝ) ^ (a / 2) with hG
  rw [hlog] at h1 h2 h9
  have hL1 : 1 ≤ Real.log (m i) := (le_max_left _ _).trans ((le_max_left _ _).trans h7)
  have hLt : t₀ ≤ Real.log (m i) := (le_max_right _ _).trans ((le_max_left _ _).trans h7)
  have hLδ : cc / (δ * t₀) ≤ Real.log (m i) := (le_max_right _ _).trans h7
  set s := min (t i) (Real.log (m i)) with hsd
  set L := Real.log (m i) with hLd
  set H := a * Real.log (n i) with hHd
  have hH0 : 0 < H := by positivity
  have hs0 : t₀ ≤ s := le_min (ht i) hLt
  have hsp : 0 < s := ht₀.trans_le hs0
  have hL0 : 0 < L := by linarith
  have hlU : 0 ≤ lamU (r i) G := e7.trans (by
    unfold lamL lamU
    have := eps_nonneg (r := r i) (by linarith)
    gcongr; linarith)
  have hlamL : 1 - lamL (r i) G ≤ 2 * cc / H := by rw [le_div_iff₀ hH0]; linarith
  have hlam0 : 0 ≤ 1 - lamL (r i) G := lam_le (by linarith) e3
  have hx : xx (m i) H (t i) = s * L / H := rfl
  have hx0 : 0 ≤ s * L / H := by positivity
  have hccsL : cc ≤ δ * (s * L) := by
    rw [div_le_iff₀ (by positivity)] at hLδ
    have : δ * (t₀ * L) ≤ δ * (s * L) := by gcongr
    linarith
  rw [hx]
  have hi0 := Pr_nonneg {η | ¬ Inside (r i) (rng (m i) η)}
  constructor
  · have hst := step_low (t := t i) hr e2 e4 e3 h3.le
    have hk1 := kk_ge (m i) s (-δ)
    have hk2 := kk_le (m := m i) (s := s) (δ := -δ) (mul_nonneg (by linarith) (by positivity))
    refine low_arith (u := kk (m i) s (-δ) * (cc / H)) hδ hδ1 hx0 hi0 (Pr_le_one _) (h6.le.trans (min_le_left _ _)) (by linarith)
      (by positivity) le_rfl ?_ ?_ ?_ hst
    · rw [Pr_not_Cnt]
      have := (h1 (kk (m i) s (-δ))).2
      rw [show (1 - δ) * ((kk (m i) s (-δ) : ℝ) * (cc / H)) = (1 - δ) * kk (m i) s (-δ) * (cc / H) by ring]
      linarith
    · calc (1 - δ) * (s * L / H) = (1 + -δ) * (s * L / cc) * (cc / H) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hk1 (by positivity)
    · have h13 : (kk (m i) s (-δ) : ℝ) ≤ 2 * (s * L / cc) := by
        have h14 : 1 ≤ s * L / cc := by
          rw [le_div_iff₀ hc, one_mul]
          exact hccsL.trans (mul_le_of_le_one_left (by positivity) hδ1.le)
        have h15 : (1 + -δ) * (s * L / cc) ≤ 1 * (s * L / cc) := by gcongr; linarith
        linarith
      calc (1 - lamL (r i) G) * kk (m i) s (-δ) ≤ 2 * cc / H * (2 * (s * L / cc)) := by gcongr
        _ = 4 * (s * L / H) := by field_simp; norm_num
  · have hk1 := kk_ge (m i) s δ
    have hk2 := kk_le (m := m i) (s := s) (δ := δ) (mul_nonneg (by linarith) (by positivity))
    have hσ := fun N => sum_above (N := N) hr h12 hLd hL1 hLc hsd hsp.le hδ hδ1 hA1 hk1 le_rfl h8
    have hX : ∀ η, Pr {ω | Big (t i) (rng (m i) η) (unvG G (rng (m i) η) ω)} ≤ 64 * (2 + s) * (L / H) := fun η => by
      have h13 := h9 (rng (m i) η) (card_rng_pos _ _) (fun y hy => by
        obtain ⟨j, hj, rfl⟩ := mem_rng.1 hy
        exact (nm_pos_le η j).trans (by exact_mod_cast hj)) (s + 1) (by linarith)
      refine (Pr_mono fun ω hω => ?_).trans (h13.trans (le_of_eq (by ring)))
      exact Big.cap h12 (card_rng_pos _ _) (card_rng_le _ _) hω
    have hst := step_up (t := t i) hr e2 e4 e3 e6 hlU le_rfl hσ hX
    refine up_arith (u := kk (m i) s δ * (cc / H)) (C := C) hδ hx0 hi0 hδ1 hδε h4.le hC0.le ?_ ?_ ?_ ?_ ?_ hst
    · have := h6.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    · rw [Pr_not_Cnt]
      have := (h1 (kk (m i) s δ)).1
      rw [show (1 + δ) * ((kk (m i) s δ : ℝ) * (cc / H)) = (1 + δ) * kk (m i) s δ * (cc / H) by ring]
      linarith
    · have h13 : (kk (m i) s δ : ℝ) ≤ (1 + 2 * δ) * (s * L / cc) := by
        have h14 : 1 ≤ δ * (s * L / cc) := by rw [mul_div_assoc', le_div_iff₀ hc]; linarith
        linarith
      calc (kk (m i) s δ : ℝ) * (cc / H) ≤ (1 + 2 * δ) * (s * L / cc) * (cc / H) := by gcongr
        _ = _ := by field_simp
    · have h13 : L / H ≤ 1 / t₀ * (s * L / H) := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hH0 (by positivity)]
        have := mul_le_mul_of_nonneg_right hs0 (by positivity : 0 ≤ L * H); linarith
      set τ := 2 * A * PP {p | Inside (r i) (rng (m i) p.1) ∧ Big (t i) (rng (m i) p.1)
        (mis (r i) (rng (m i) p.1) (kk (m i) s δ) p.2)} + 24 / cc * Real.exp (-(A * cc / 2)) with hτ
      have hτ0 : 0 ≤ τ := by
        have := PP_nonneg {p | Inside (r i) (rng (m i) p.1) ∧ Big (t i) (rng (m i) p.1)
          (mis (r i) (rng (m i) p.1) (kk (m i) s δ) p.2)}
        positivity
      have h14 : 2 * cc / t₀ * τ ≤ ε / 16 := by rw [hτ, mul_add]; linarith
      calc (1 - lamL (r i) G) * (L * τ) ≤ 2 * cc / H * (L * τ) := by gcongr
        _ = 2 * cc * τ * (L / H) := by ring
        _ ≤ 2 * cc * τ * (1 / t₀ * (s * L / H)) := by gcongr
        _ = 2 * cc / t₀ * τ * (s * L / H) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h14 hx0
    · rw [hC]
      have h13 : 2 + s ≤ (2 / t₀ + 1) * s := by
        have : 2 ≤ 2 / t₀ * s := by rw [div_mul_eq_mul_div, le_div_iff₀ ht₀]; linarith
        linarith
      calc 64 * (2 + s) * (L / H) ≤ 64 * ((2 / t₀ + 1) * s) * (L / H) := by gcongr
        _ = _ := by ring

end PlanarShortWindows
