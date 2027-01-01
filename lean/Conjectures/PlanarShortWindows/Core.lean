import Conjectures.PlanarShortWindows.Tail

/-! # The tail of the fraction of new sites, at the exit from a large disk

The relative estimate (10) of the written proof with the time `n` replaced by the exit time from a disk. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

lemma mis_anti_all {r : ℝ} (hr : 2 ≤ r) (V : Finset Site) :
    ∀ᵐ ω ∂W, ∀ E E', E ≤ E' → mis r V E' ω ⊆ mis r V E ω :=
  ae_all_iff.2 fun E => ae_all_iff.2 fun E' => by
    by_cases h : E ≤ E'
    · filter_upwards [mis_anti hr V h] with ω hω _ using hω
    · exact ae_of_all _ fun ω h' => (h h').elim

lemma ae_rng {m : ℕ} {Q : Finset Site → Steps → Prop} (h : ∀ V, ∀ᵐ ω ∂W, Q V ω) :
    ∀ᵐ p ∂W2, Q (rng m p.1) p.2 := by
  have h1 : ∀ᵐ ω ∂W, ∀ V, Q V ω := ae_all_iff.2 h
  filter_upwards [PP_ae_snd h1] with p hp using hp _

lemma meas_big_unvG (t G : ℝ) (V : Finset Site) : MeasurableSet {ω | Big t V (unvG G V ω)} :=
  measurable_unvG G V fun T => Big t V T

/-- The lower bound at one index. -/
lemma step_low {r G t : ℝ} {m k : ℕ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G)
    (hd : 2 * eps r ≤ al G - al (2 * r)) (hp : 0 < al G - al r) {p : ℝ}
    (h1 : PP {p | ¬ Big t (rng m p.1) (mis r (rng m p.1) k p.2)} ≤ p) :
    (1 - Pr {η | ¬ Inside r (rng m η)}) * Pr {ω | ¬ k + 1 ≤ Cnt r G ω} ≤
      PP {p | Big t (rng m p.1) (unvG G (rng m p.1) p.2)} + min 1 ((1 - lamL r G) * k) * p := by
  have hlam : 0 ≤ 1 - lamL r G := lam_le (by linarith) hp
  have hp0 : 0 ≤ p := (PP_nonneg _).trans h1
  have hC : MeasurableSet {ω | ¬ k + 1 ≤ Cnt r G ω} :=
    (measurable_Cnt r G (MeasurableSet.of_discrete (s := Ici (k + 1)))).compl
  have h2 : Pr {ω | ¬ k + 1 ≤ Cnt r G ω} = PP {p | p.2 ∈ {ω | ¬ k + 1 ≤ Cnt r G ω}} := (PP_snd hC).symm
  have h3 : PP {p | 1 ≤ Cnt r G p.2 ∧ Cnt r G p.2 < k + 1 ∧
      ¬ Big t (rng m p.1) (mis r (rng m p.1) (Cnt r G p.2) p.2)} ≤ min 1 ((1 - lamL r G) * k) * p := by
    have h4 := ae_rng (m := m) (Q := fun V ω => ∀ E E', E ≤ E' → mis r V E' ω ⊆ mis r V E ω) (mis_anti_all hr)
    rw [min_mul_of_nonneg _ _ hp0, one_mul]
    refine le_min ((PP_mono_ae ?_).trans h1) ?_
    · filter_upwards [h4] with q hq h5 h6
      exact h5.2.2 (h6.mono (hq _ _ (Nat.lt_succ_iff.1 h5.2.1)))
    · refine (escape_sum_joint hr hrG hd m le_rfl fun _ V T => ¬ Big t V T).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hlam
      refine (Finset.sum_le_sum fun E hE => (PP_mono_ae ?_).trans h1).trans (le_of_eq ?_)
      · filter_upwards [h4] with q hq h5 h6
        exact h5 (h6.mono (hq _ _ (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hE).2)))
      · rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
  have h5 : PP {p | p.2 ∈ {ω | ¬ k + 1 ≤ Cnt r G ω}} ≤
      PP {p | Big t (rng m p.1) (unvG G (rng m p.1) p.2)} +
      (min 1 ((1 - lamL r G) * k) * p + Pr {η | ¬ Inside r (rng m η)} * Pr {ω | ¬ k + 1 ≤ Cnt r G ω}) := by
    refine (PP_mono_ae ?_).trans ((PP_union _ _).trans (add_le_add_right ((PP_union _ _).trans
      (add_le_add h3 (PP_prod {η | ¬ Inside r (rng m η)} {ω | ¬ k + 1 ≤ Cnt r G ω}).le)) _))
    filter_upwards [PP_ae_snd (unvG_ae hr hrG)] with q hq h6
    by_cases h7 : Inside r (rng m q.1)
    · obtain ⟨h8, h9⟩ := hq _ h7
      by_cases h10 : Big t (rng m q.1) (mis r (rng m q.1) (Cnt r G q.2) q.2)
      · left; change Big t _ _; rw [h9]; exact h10
      · exact Or.inr (Or.inl ⟨h8, not_le.1 h6, h10⟩)
    · exact Or.inr (Or.inr ⟨h7, h6⟩)
  rw [← h2] at h5
  linarith

/-- The upper bound at one index. -/
lemma step_up {r G t : ℝ} {m k : ℕ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G)
    (hd : 2 * eps r ≤ al G - al (2 * r)) (hp : 0 < al G - al r) (hU : lamU r G < 1) (hU0 : 0 ≤ lamU r G)
    {p σ x : ℝ} (h1 : PP {p | Inside r (rng m p.1) ∧ Big t (rng m p.1) (mis r (rng m p.1) k p.2)} ≤ p)
    (h2 : ∀ N, ∑ E ∈ Finset.Ico (k + 1) N,
      PP {p | Inside r (rng m p.1) ∧ Big t (rng m p.1) (mis r (rng m p.1) E p.2)} ≤ σ)
    (h3 : ∀ η, Pr {ω | Big t (rng m η) (unvG G (rng m η) ω)} ≤ x) :
    PP {p | Big t (rng m p.1) (unvG G (rng m p.1) p.2)} ≤ Pr {ω | ¬ k + 1 ≤ Cnt r G ω} +
      min p ((1 - lamL r G) * σ) + min 1 x * Pr {η | ¬ Inside r (rng m η)} := by
  have hlam : 0 ≤ 1 - lamL r G := lam_le (by linarith) hp
  have h4 := ae_rng (m := m) (Q := fun V ω => ∀ E E', E ≤ E' → mis r V E' ω ⊆ mis r V E ω) (mis_anti_all hr)
  have h5 : ∀ N, PP {p | k + 1 ≤ Cnt r G p.2 ∧ Cnt r G p.2 < N ∧ (Inside r (rng m p.1) ∧
      Big t (rng m p.1) (mis r (rng m p.1) (Cnt r G p.2) p.2))} ≤ min p ((1 - lamL r G) * σ) := fun N => by
    refine le_min ((PP_mono_ae ?_).trans h1) ?_
    · filter_upwards [h4] with q hq h6
      exact ⟨h6.2.2.1, h6.2.2.2.mono (hq _ _ ((Nat.le_succ k).trans h6.1))⟩
    · exact (escape_sum_joint hr hrG hd m (Nat.le_add_left 1 k) fun _ V T => Inside r V ∧ Big t V T).trans
        (mul_le_mul_of_nonneg_left (h2 N) hlam)
  have h6 : PP {p | ¬ Inside r (rng m p.1) ∧ Big t (rng m p.1) (unvG G (rng m p.1) p.2)} ≤
      min 1 x * Pr {η | ¬ Inside r (rng m η)} :=
    PP_rng_and_le m (P := fun V => ¬ Inside r V) (fun V => meas_big_unvG t G V)
      fun η _ => le_min (Pr_le_one _) (h3 η)
  have h7 : ∀ N, PP {p | Big t (rng m p.1) (unvG G (rng m p.1) p.2)} ≤
      (Pr {ω | ¬ k + 1 ≤ Cnt r G ω} + min p ((1 - lamL r G) * σ) +
        min 1 x * Pr {η | ¬ Inside r (rng m η)}) + Pr {ω | N ≤ Cnt r G ω} := fun N => by
    refine (PP_mono_ae ?_).trans ((PP_union _ _).trans (add_le_add ((PP_union _ _).trans
      (add_le_add ((PP_union _ _).trans (add_le_add (PP_snd_le {ω | ¬ k + 1 ≤ Cnt r G ω}) (h5 N))) h6))
      (PP_snd_le {ω | N ≤ Cnt r G ω})))
    filter_upwards [PP_ae_snd (unvG_ae hr hrG)] with q hq h8
    by_cases h9 : Inside r (rng m q.1)
    · obtain ⟨_, h10⟩ := hq _ h9
      by_cases h11 : k + 1 ≤ Cnt r G q.2
      · by_cases h12 : Cnt r G q.2 < N
        · refine Or.inl (Or.inl (Or.inr ⟨h11, h12, h9, ?_⟩)); rw [← h10]; exact h8
        · exact Or.inr (not_lt.1 h12)
      · exact Or.inl (Or.inl (Or.inl h11))
    · exact Or.inl (Or.inr ⟨h9, h8⟩)
  have h8 := (cnt_tail hr hrG hd hU hU0).const_add (Pr {ω | ¬ k + 1 ≤ Cnt r G ω} +
    min p ((1 - lamL r G) * σ) + min 1 x * Pr {η | ¬ Inside r (rng m η)})
  rw [add_zero] at h8
  exact ge_of_tendsto' h8 h7

/-- The sum of (17). -/
lemma sum_above {r : ℝ} {m k : ℕ} {t s δ A L : ℝ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hL : L = Real.log m) (hL1 : 1 ≤ L)
    (hLc : cc ≤ L) (hs : s = min t L) (hs0 : 0 ≤ s) (hδ : 0 < δ) (hδ1 : δ < 1) (hA : 1 ≤ A) (hk : (1 + δ) * (s * L / cc) ≤ k)
    {p : ℝ} (hp : PP {p | Inside r (rng m p.1) ∧ Big t (rng m p.1) (mis r (rng m p.1) k p.2)} ≤ p)
    (h1 : ∀ E : ℕ, 1 ≤ E → ∀ t : ℝ,
      PP {p | Inside r (rng m p.1) ∧ Big t (rng m p.1) (mis r (rng m p.1) E p.2)} ≤
        2 * Real.exp (t - ((E - 1 : ℕ) : ℝ) * ((1 - δ / 4) * cc / L))) (N : ℕ) :
    ∑ E ∈ Finset.Ico (k + 1) N,
      PP {p | Inside r (rng m p.1) ∧ Big t (rng m p.1) (mis r (rng m p.1) E p.2)} ≤
      L * (2 * A * p + 24 / cc * Real.exp (-(A * cc / 2))) := by
  have hc := cc_pos
  have hp0 := (PP_nonneg _).trans hp
  set q := (1 - δ / 4) * cc / L with hq
  have hq0 : 0 < q := div_pos (mul_pos (by linarith) hc) (by linarith)
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by linarith)]
    exact (mul_le_of_le_one_left hc.le (by linarith)).trans hLc
  have hqc : cc / 2 ≤ q * L := by
    rw [hq, div_mul_cancel₀ _ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - δ / 4 by linarith) hc.le; linarith
  have hkq : s ≤ k * q := by
    have h2 : (1 + δ) * (s * L / cc) * q = (1 + δ) * (1 - δ / 4) * s := by
      rw [hq]; have : L ≠ 0 := by linarith
      field_simp
    have h3 : 1 * s ≤ (1 + δ) * (1 - δ / 4) * s := by
      refine mul_le_mul_of_nonneg_right ?_ hs0
      have := mul_le_mul_of_nonneg_left hδ1.le hδ.le; linarith
    have h4 := mul_le_mul_of_nonneg_right hk hq0.le
    linarith
  rw [Finset.sum_Ico_eq_sum_range]
  have h4 := ae_rng (m := m) (Q := fun V ω => ∀ E E', E ≤ E' → mis r V E' ω ⊆ mis r V E ω) (mis_anti_all hr)
  set M := ⌈A * L⌉₊ with hM
  refine (split_sum hp0 (C := 6 * Real.exp (-(M * q))) (by positivity) hq0 hq1 (N - (k + 1)) M (fun j => ?_)
    fun j hj => ?_).trans ?_
  · refine (PP_mono_ae ?_).trans hp
    filter_upwards [h4] with w hw h6
    exact ⟨h6.1, h6.2.mono (hw _ _ (by omega))⟩
  · have h5 := h1 (k + 1 + j) (by omega) (s + 1)
    refine (PP_mono ?_).trans (h5.trans ?_)
    · rintro w ⟨h6, h7⟩
      exact ⟨h6, by rw [hs, hL]; exact h7.cap hm (card_rng_pos _ _) (card_rng_le _ _)⟩
    · rw [show k + 1 + j - 1 = k + j by omega, mul_assoc, ← Real.exp_add]
      have h6 : Real.exp (s + 1 - ((k + j : ℕ) : ℝ) * q) ≤ Real.exp 1 * Real.exp (-(M * q) + -(((j - M : ℕ) : ℝ) * q)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [Nat.cast_sub hj, Nat.cast_add]; linarith
      have h7 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h8 := mul_le_mul_of_nonneg_right h7.le (Real.exp_pos (-(M * q) + -(((j - M : ℕ) : ℝ) * q))).le
      linarith
  · have hAL : 1 ≤ A * L := one_le_mul_of_one_le_of_one_le hA hL1
    have h6 : (M : ℝ) ≤ 2 * (A * L) := by
      have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ A * L)).le; simp only [M]; linarith
    have h7 : A * cc / 2 ≤ M * q := by
      calc A * cc / 2 ≤ A * (q * L) := by
            have := mul_le_mul_of_nonneg_left hqc (by linarith : 0 ≤ A); linarith
        _ = A * L * q := by ring
        _ ≤ M * q := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hq0.le
    have h8 : 2 / q ≤ 4 * L / cc := by
      rw [div_le_div_iff₀ hq0 hc]; linarith
    calc (M : ℝ) * p + 6 * Real.exp (-(M * q)) * (2 / q) ≤
          2 * (A * L) * p + 6 * Real.exp (-(A * cc / 2)) * (4 * L / cc) := by gcongr
      _ = _ := by ring

end PlanarShortWindows
