import Conjectures.PlanarShortWindows.Sharp

/-! # Sums over the escape index

Bounds for the number of sites missed at the exit from the large disk, obtained by summing over the
crossing index at which the walk escapes; in particular equation (16) of the written proof. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-! ### Elementary estimates -/

lemma exp_frac {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h3 : x / (1 + x) = 1 - 1 / (1 + x) := by field_simp; ring
  linarith

lemma min_le_exp {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) : min 1 (C * x) ≤ (C + 1) * (1 - Real.exp (-x)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_frac hx) (by linarith))
  rw [mul_div_assoc', le_div_iff₀ (by linarith)]
  rcases le_total (C * x) 1 with h | h
  · rw [min_eq_right h]
    have := mul_le_mul_of_nonneg_right h hx; linarith
  · rw [min_eq_left h]; linarith

lemma exp_scale_up {a : ℝ} (ha : 1 ≤ a) (z : ℝ) : 1 - Real.exp (-(a * z)) ≤ a * (1 - Real.exp (-z)) := by
  have h1 := one_add_mul_self_le_rpow_one_add (s := Real.exp (-z) - 1)
    (by linarith [Real.exp_pos (-z)]) ha
  rw [add_sub_cancel, ← Real.exp_mul, show -z * a = -(a * z) by ring] at h1
  linarith

lemma exp_scale_down {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (z : ℝ) :
    a * (1 - Real.exp (-z)) ≤ 1 - Real.exp (-(a * z)) := by
  have h1 := exp_scale_up ((one_le_inv₀ ha).2 ha1) (a * z)
  rw [inv_mul_cancel_left₀ ha.ne'] at h1
  calc a * (1 - Real.exp (-z)) ≤ a * (a⁻¹ * (1 - Real.exp (-(a * z)))) := mul_le_mul_of_nonneg_left h1 ha.le
    _ = _ := mul_inv_cancel_left₀ ha.ne' _

lemma geom_le {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, Real.exp (-(j * q)) ≤ 2 / q := by
  have h1 : ∀ j : ℕ, Real.exp (-(j * q)) = Real.exp (-q) ^ j := fun j => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [h1]
  have h2 := exp_frac hq.le
  have h3 : q / 2 ≤ q / (1 + q) := by gcongr; linarith
  have h4 : 0 < 1 - Real.exp (-q) := by linarith [half_pos hq]
  have h5 := mul_neg_geom_sum (Real.exp (-q)) N
  have h6 : 0 ≤ Real.exp (-q) ^ N := by positivity
  have h7 : 0 ≤ ∑ j ∈ Finset.range N, Real.exp (-q) ^ j := by positivity
  have h8 := mul_le_mul_of_nonneg_right (h3.trans h2) h7
  rw [le_div_iff₀ hq]; linarith

/-- A sum of probabilities with a geometric tail after `M` terms. -/
lemma split_sum {p C q : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (hq : 0 < q) (hq1 : q ≤ 1) {f : ℕ → ℝ} (N M : ℕ)
    (h1 : ∀ j, f j ≤ p) (h2 : ∀ j, M ≤ j → f j ≤ C * Real.exp (-((j - M : ℕ) * q))) :
    ∑ j ∈ Finset.range N, f j ≤ M * p + C * (2 / q) := by
  have h3 : ∀ j, f j ≤ (if j < M then p else 0) +
      if M ≤ j then C * Real.exp (-((j - M : ℕ) * q)) else 0 := fun j => by
    by_cases hj : j < M
    · simp only [hj, not_le.2 hj, ite_true, ite_false, add_zero]; exact h1 j
    · simp only [hj, not_lt.1 hj, ite_true, ite_false, zero_add]; exact h2 j (not_lt.1 hj)
  refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hp
    have : ((Finset.range N).filter fun j => j < M).card ≤ (Finset.range M).card :=
      Finset.card_le_card fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    rw [Finset.card_range] at this; exact_mod_cast this
  · rw [← Finset.sum_filter]
    have h4 : (Finset.range N).filter (fun j => M ≤ j) ⊆ (Finset.range N).image fun j => M + j := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_image.2 ⟨j - M, Finset.mem_range.2 (by omega), by omega⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg h4 fun _ _ _ => by positivity).trans ?_
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_le hq hq1 N) hC

/-! ### The conditional tail bound -/

lemma unvG_escape {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : 2 * eps r ≤ al G - al (2 * r))
    {V : Finset Site} (hV : Inside r V) (t : ℝ) (N : ℕ) :
    Pr {ω | Big t V (unvG G V ω)} ≤
      (1 - lamL r G) * ∑ E ∈ Finset.Ico 1 N, Pr {ω | Big t V (mis r V E ω)} + Pr {ω | N ≤ Cnt r G ω} := by
  refine le_trans ?_ (add_le_add_left (escape_sum hr hrG hd le_rfl V fun _ T => Big t V T) _)
  refine (Pr_mono_ae ?_).trans (Pr_union _ _)
  filter_upwards [unvG_ae hr hrG] with ω hω h1
  obtain ⟨h2, h3⟩ := hω V hV
  by_cases h4 : Cnt r G ω < N
  · exact Or.inl ⟨h2, h4, by rw [← h3]; exact h1⟩
  · exact Or.inr (not_lt.1 h4)

/-- No walk makes infinitely many crossings before leaving the large disk. -/
lemma cnt_tail {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : 2 * eps r ≤ al G - al (2 * r))
    (h1 : lamU r G < 1) (h0 : 0 ≤ lamU r G) : Tendsto (fun N => Pr {ω | N ≤ Cnt r G ω}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => Pr_nonneg _) ?_
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_sub_atTop_nat 1))
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact Pr_Cnt_le hr hrG hd hN

variable {ι : Type*} {l : Filter ι} {m : ι → ℕ}

/-- **Equation (16)**: the tail bound holds for every future range. -/
lemma cond_tail (hm : Tendsto m l atTop) {G : ι → ℝ} (hW : Wide l (fun i => 2 * (m i : ℝ)) G) :
    ∀ᶠ i in l, ∀ V : Finset Site, 0 < V.card → (∀ y ∈ V, nm y ≤ m i) → ∀ t : ℝ, 0 ≤ t →
      Pr {ω | Big t V (unvG (G i) V ω)} ≤ 64 * (1 + t) * (Real.log (m i) / (2 * Real.log (G i))) := by
  have hL : Tendsto (fun i => Real.log (m i)) l atTop := log_cast_top.comp hm
  have hr := hW.r_top
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  -- the rate per crossing
  have hrate : Tendsto (fun i => (dd - 2 * eps (2 * (m i : ℝ))) / (al (2 * (m i : ℝ)) + C₃) * Real.log (m i)) l
      (𝓝 (dd / κ)) := by
    have h1 : Tendsto (fun i => Real.log (2 * (m i : ℝ)) / Real.log (m i)) l (𝓝 1) := by
      refine log_mul_lim hL two_pos ?_ ?_
      · filter_upwards [hm.eventually_gt_atTop 0] with i hi; exact_mod_cast hi
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hL.eventually_gt_atTop 0] with i hi using (div_self hi.ne').symm
    have h2 := al_lim' hL h1 C₃
    rw [mul_one] at h2
    have h3 := ((eps_tendsto hr).const_mul 2).const_sub dd
    rw [mul_zero, sub_zero] at h3
    exact (h3.div h2 κ_pos.ne').congr fun i => by
      simp only [Pi.div_apply]; rw [div_div_eq_mul_div, mul_div_right_comm]
  have hdk : dd / κ = Real.log 2 := by unfold dd; rw [mul_div_cancel_left₀ _ κ_pos.ne']
  rw [hdk] at hrate
  have hc : cc = 2 * Real.log 2 := rfl
  filter_upwards [miss_one_le hr, hW.ev, ev_ge_of_lim hrate (half_lt_self hlog2), hL.eventually_ge_atTop 1,
    ev_le_of_lim hW.lamL_lim (show cc < 2 * cc by linarith [cc_pos]), hW.H_top.eventually_gt_atTop 0]
    with i h1 ⟨e1, e2, e3, e4, e5, e6, e7⟩ h2 h3 h4 h5 V hV hVm t ht
  set L := Real.log (m i) with hLd
  set q := Real.log 2 / 2 / L with hq
  have hL0 : 0 < L := by linarith
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one hL0]
    have := Real.log_two_lt_d9; linarith
  have hqr : q ≤ (dd - 2 * eps (2 * (m i : ℝ))) / (al (2 * (m i : ℝ)) + C₃) := by
    rw [hq, div_le_iff₀ hL0]; exact h2
  have hVr : Inside (2 * (m i : ℝ)) V := fun y hy => by have := hVm y hy; linarith
  have hr2 : (2 : ℝ) ≤ 2 * (m i : ℝ) := by linarith
  have hV0 : (0 : ℝ) < V.card := by exact_mod_cast hV
  have hlam : 0 ≤ 1 - lamL (2 * (m i : ℝ)) (G i) := lam_le (by linarith) e3
  have hlU : 0 ≤ lamU (2 * (m i : ℝ)) (G i) := e7.trans (by
    unfold lamL lamU
    have := eps_nonneg (r := 2 * (m i : ℝ)) (by linarith)
    gcongr; linarith)
  -- the bound for one index
  have hone : ∀ j : ℕ, Pr {ω | Big t V (mis (2 * (m i : ℝ)) V (1 + j) ω)} ≤ 2 * Real.exp (t - j * q) := fun j => by
    refine (mis_markov V (1 + j) (mul_pos (Real.exp_pos _) hV0)
      (fun y hy => (h1 y (hVr y hy) (1 + j) (by omega)).1)).trans ?_
    rw [Nat.add_sub_cancel_left, sub_eq_add_neg t, Real.exp_add, Real.exp_neg t, ]
    have h6 : Real.exp (-(j * ((dd - 2 * eps (2 * (m i : ℝ))) / (al (2 * (m i : ℝ)) + C₃)))) ≤ Real.exp (-(j * q)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hqr (Nat.cast_nonneg _)))
    calc _ ≤ V.card * (2 * Real.exp (-(j * q))) / ((Real.exp t)⁻¹ * V.card) := by gcongr
      _ = _ := by field_simp
  set M := ⌈t / q⌉₊ with hM
  have hsum : ∀ N : ℕ, ∑ E ∈ Finset.Ico 1 N, Pr {ω | Big t V (mis (2 * (m i : ℝ)) V E ω)} ≤ (t + 5) / q := fun N => by
    rw [Finset.sum_Ico_eq_sum_range]
    refine (split_sum zero_le_one two_pos.le hq0 hq1 (N - 1) M (fun j => Pr_le_one _) fun j hj => ?_).trans ?_
    · refine (hone j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le)
      rw [Nat.cast_sub hj]
      have h6 : t ≤ M * q := by rw [← div_le_iff₀ hq0]; exact Nat.le_ceil _
      linarith
    · have h6 : (M : ℝ) ≤ t / q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h7 : 1 ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
      have h8 : (t + 5) / q = t / q + 1 / q + 2 * (2 / q) := by ring
      linarith
  have hlim := (cnt_tail hr2 e2 e4 e6 hlU).const_add ((1 - lamL (2 * (m i : ℝ)) (G i)) * ((t + 5) / q))
  rw [add_zero] at hlim
  refine (ge_of_tendsto' hlim fun N => (unvG_escape hr2 e2 e4 hVr t N).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hsum N) hlam) _)).trans ?_
  have h6 : 1 - lamL (2 * (m i : ℝ)) (G i) ≤ 2 * cc / (2 * Real.log (G i)) := by rw [le_div_iff₀ h5]; linarith
  refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans ?_
  rw [hc, hq]
  have h9 : 2 * (2 * Real.log 2) / (2 * Real.log (G i)) * ((t + 5) / (Real.log 2 / 2 / L)) =
      8 * (t + 5) * (L / (2 * Real.log (G i))) := by field_simp; norm_num
  rw [h9]
  refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end PlanarShortWindows
