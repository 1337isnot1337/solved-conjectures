import Conjectures.PlanarShortWindows.Relative
import Conjectures.PlanarShortWindows.Walk

/-! # The tail of the fraction of new sites at a fixed time

Equations (10), (11) and (16) of the written proof. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι} {n m : ι → ℕ} {t : ι → ℝ}

/-- The relative estimate at the exit from a disk. -/
lemma tail_exit (hD : DPRZ) (h : Win l n m) {a : ℝ} (ha : 0 < a) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht : ∀ i, t₀ ≤ t i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (1 - ε) * (1 - Real.exp (-xx (m i) (a * Real.log (n i)) (t i))) ≤
        PP {p | Big (t i) (rng (m i) p.1) (unvG ((n i : ℝ) ^ (a / 2)) (rng (m i) p.1) p.2)} ∧
      PP {p | Big (t i) (rng (m i) p.1) (unvG ((n i : ℝ) ^ (a / 2)) (rng (m i) p.1) p.2)} ≤
        (1 + ε) * (1 - Real.exp (-xx (m i) (a * Real.log (n i)) (t i))) := by
  refine mem_iff_ultrafilter.2 fun g hg => ?_
  have hw : Win (g : Filter ι) n m := ⟨h.n_top.mono_left hg, h.m_top.mono_left hg, h.small.mono_left hg⟩
  have hin : ∀ᶠ i in (g : Filter ι), min (t i) (Real.log (m i)) / Real.log (m i) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hw.L_top.eventually_gt_atTop 0] with i hi
    exact ⟨div_nonneg (le_min (ht₀.le.trans (ht i)) hi.le) hi.le, (div_le_one hi).2 (min_le_right _ _)⟩
  obtain ⟨α, _, hα⟩ := isCompact_Icc.ultrafilter_le_nhds
    (g.map fun i => min (t i) (Real.log (m i)) / Real.log (m i)) (le_principal_iff.2 hin)
  exact tail_exit' hD hw ha ht₀ ht hα hε

lemma early_num {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε1 : ε < 1) :
    ((k : ℝ) ^ ((1 - ε) / 2) + 1) ^ 2 / k ≤ 4 * Real.exp (-(ε * Real.log k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ (k : ℝ) ^ ((1 - ε) / 2) := Real.one_le_rpow hk1 (by linarith)
  have h2 : ((k : ℝ) ^ ((1 - ε) / 2)) ^ 2 = Real.exp ((1 - ε) * Real.log k) := by
    rw [Real.rpow_def_of_pos hk0, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc ((k : ℝ) ^ ((1 - ε) / 2) + 1) ^ 2 / k ≤ (2 * (k : ℝ) ^ ((1 - ε) / 2)) ^ 2 / k := by gcongr; linarith
    _ = 4 * (Real.exp ((1 - ε) * Real.log k) / Real.exp (Real.log k)) := by
      rw [mul_pow, h2, Real.exp_log hk0]; ring
    _ = _ := by rw [← Real.exp_sub]; congr 2; ring

lemma late_num {k : ℕ} (hk : 0 < k) {ε : ℝ} :
    (k : ℝ) / ((k : ℝ) ^ ((1 + ε) / 2)) ^ 2 = Real.exp (-(ε * Real.log k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : ((k : ℝ) ^ ((1 + ε) / 2)) ^ 2 = Real.exp ((1 + ε) * Real.log k) := by
    rw [Real.rpow_def_of_pos hk0, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2]
  nth_rewrite 1 [← Real.exp_log hk0]
  rw [← Real.exp_sub]; congr 1; ring

/-- Polynomially small errors are negligible. -/
lemma poly_small (hH : Tendsto (fun i => Real.log (n i)) l atTop) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    Tendsto (fun i => Real.exp (-(ε * Real.log (n i))) * (Real.log (n i) + c)) l (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (hH.const_mul_atTop hε)
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hH.const_mul_atTop hε)
  have h3 := (h1.const_mul ε⁻¹).add (h2.mul_const c)
  rw [mul_zero, zero_mul, add_zero] at h3
  refine h3.congr fun i => ?_
  simp only [Function.comp_apply, pow_one]; field_simp

/-- The count at time `n` is at most that at an earlier exit. -/
lemma unv_le_exit {P : Finset Site → Finset Site → Prop} (hP : ∀ V T T', T ⊆ T' → P V T → P V T')
    (G : ℝ) (n m : ℕ) :
    PP {p | P (rng m p.1) (unv (rng m p.1) n p.2)} ≤
      PP {p | P (rng m p.1) (unvG G (rng m p.1) p.2)} + Pr {ω | ¬ tau G ω ≤ n} :=
  PP_two (B := {p | P (rng m p.1) (unvG G (rng m p.1) p.2)}) fun p hp => by
    by_cases h : tau G p.2 ≤ n
    · exact Or.inl (hP _ _ _ (unv_anti _ h _) hp)
    · exact Or.inr h

lemma exit_le_unv {P : Finset Site → Finset Site → Prop} (hP : ∀ V T T', T ⊆ T' → P V T → P V T')
    (G : ℝ) (n m : ℕ) :
    PP {p | P (rng m p.1) (unvG G (rng m p.1) p.2)} ≤
      PP {p | P (rng m p.1) (unv (rng m p.1) n p.2)} + Pr {ω | ¬ n ≤ tau G ω} :=
  PP_two (B := {p | P (rng m p.1) (unv (rng m p.1) n p.2)}) fun p hp => by
    by_cases h : n ≤ tau G p.2
    · exact Or.inl (hP _ _ _ (unv_anti _ h _) hp)
    · exact Or.inr h

/-- The relative estimate at time `n`, along a family of thresholds. -/
lemma tail_time (hD : DPRZ) (h : Win l n m) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht : ∀ i, t₀ ≤ t i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (1 - ε) * (1 - Real.exp (-xx (m i) (Real.log (n i)) (t i))) ≤
        PP {p | Big (t i) (rng (m i) p.1) (unv (rng (m i) p.1) (n i) p.2)} ∧
      PP {p | Big (t i) (rng (m i) p.1) (unv (rng (m i) p.1) (n i) p.2)} ≤
        (1 + ε) * (1 - Real.exp (-xx (m i) (Real.log (n i)) (t i))) := by
  set δ := min (ε / 8) (1 / 2) with hδd
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : 8 * δ ≤ ε := by have := min_le_left (ε / 8) (1 / 2); linarith
  have hH := h.H_top
  filter_upwards [tail_exit hD h (show 0 < 1 - δ by linarith) ht₀ ht hδ,
    tail_exit hD h (show 0 < 1 + δ by linarith) ht₀ ht hδ, h.n_top.eventually_gt_atTop 0,
    hH.eventually_gt_atTop 0, h.L_top.eventually_ge_atTop (max 1 t₀),
    (poly_small hH hδ t₀).eventually_lt_const (show 0 < δ * t₀ / 4 by positivity)] with i h1 h2 h3 h4 h5 h6
  have hL1 : 1 ≤ Real.log (m i) := (le_max_left _ _).trans h5
  have hLt : t₀ ≤ Real.log (m i) := (le_max_right _ _).trans h5
  set H := Real.log (n i) with hHd
  set x := xx (m i) H (t i) with hx
  have hs0 : t₀ ≤ min (t i) (Real.log (m i)) := le_min (ht i) hLt
  have hxt : t₀ / H ≤ x := by
    rw [hx, xx]; gcongr
    exact hs0.trans (le_mul_of_one_le_right (ht₀.le.trans hs0) hL1)
  have hx0 : 0 ≤ x := (by positivity : 0 ≤ t₀ / H).trans hxt
  set D := 1 - Real.exp (-x) with hDd
  have hD0 : t₀ / (H + t₀) ≤ D := by
    have h7 := exp_frac (show 0 ≤ t₀ / H by positivity)
    have h8 : t₀ / H / (1 + t₀ / H) = t₀ / (H + t₀) := by field_simp
    have h9 : Real.exp (-x) ≤ Real.exp (-(t₀ / H)) := Real.exp_le_exp.2 (neg_le_neg hxt)
    rw [h8] at h7; linarith
  have hDp : 0 < D := (by positivity : 0 < t₀ / (H + t₀)).trans_le hD0
  have herr : 4 * Real.exp (-(δ * H)) ≤ δ * D := by
    have h7 : 4 * Real.exp (-(δ * H)) ≤ δ * (t₀ / (H + t₀)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
    exact h7.trans (mul_le_mul_of_nonneg_left hD0 hδ.le)
  have hP : ∀ V T T' : Finset Site, T ⊆ T' → Big (t i) V T → Big (t i) V T' := fun V T T' => Big.mono
  have hxa : ∀ a : ℝ, xx (m i) (a * H) (t i) = a⁻¹ * x := fun a => by rw [hx, xx, xx, mul_comm a, ← div_div]; ring
  rw [hxa] at h1 h2
  have hδi : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hδ1 hδ.le; linarith
  have hδj : 1 - δ ≤ (1 + δ)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) (by linarith), inv_eq_one_div, le_div_iff₀ (by linarith)]
    have := sq_nonneg δ; linarith
  have hδD : δ * D ≤ 1 / 2 * D := mul_le_mul_of_nonneg_right hδ1 hDp.le
  have hδδ : δ * (δ * D) ≤ 1 / 2 * (δ * D) := mul_le_mul_of_nonneg_right hδ1 (by positivity)
  have hεD : 8 * (δ * D) ≤ ε * D := by
    have := mul_le_mul_of_nonneg_right hδε hDp.le; linarith
  constructor
  · have h7 := exit_le_unv hP ((n i : ℝ) ^ ((1 + δ) / 2)) (n i) (m i)
    have h8 := early_le (G := (n i : ℝ) ^ ((1 + δ) / 2)) (Real.rpow_pos_of_pos (by exact_mod_cast h3) _) (n i)
    rw [late_num h3, ← hHd] at h8
    have h9 := exp_scale_down (a := (1 + δ)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (by linarith)) x
    have h10 : (1 - δ) * ((1 - δ) * D) ≤ (1 - δ) * (1 - Real.exp (-((1 + δ)⁻¹ * x))) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hδj hDp.le).trans h9) (by linarith)
    have h11 := Real.exp_pos (-(δ * H))
    have h12 : 0 ≤ δ * (δ * D) := by positivity
    linarith [h2.1]
  · have h7 := unv_le_exit hP ((n i : ℝ) ^ ((1 - δ) / 2)) (n i) (m i)
    have h8 := (late_le (G := (n i : ℝ) ^ ((1 - δ) / 2)) (Real.rpow_nonneg (Nat.cast_nonneg _) _) h3).trans
      (early_num h3 (by linarith))
    rw [← hHd] at h8
    have h9 := exp_scale_up (a := (1 - δ)⁻¹) ((one_le_inv₀ (by linarith)).2 (by linarith)) x
    have h10 : (1 + δ) * (1 - Real.exp (-((1 - δ)⁻¹ * x))) ≤ (1 + δ) * ((1 + 2 * δ) * D) :=
      mul_le_mul_of_nonneg_left (h9.trans (mul_le_mul_of_nonneg_right hδi hDp.le)) (by linarith)
    have h11 : 0 ≤ δ * D := by positivity
    linarith [h1.2]

/-- **Equation (16)** at time `n`, for every future range. -/
lemma cond_tail_time (h : Win l n m) :
    ∀ᶠ i in l, ∀ V : Finset Site, 0 < V.card → (∀ y ∈ V, nm y ≤ m i) → ∀ t : ℝ, 0 ≤ t →
      Pr {ω | Big t V (unv V (n i) ω)} ≤ 129 * (1 + t) * (Real.log (m i) / Real.log (n i)) := by
  have hW2 : Wide l (fun i => 2 * (m i : ℝ)) fun i => (n i : ℝ) ^ ((1 / 2 : ℝ) / 2) := by
    refine Far.wide (r := fun i => 2 * (m i : ℝ)) ⟨h.n_top, ?_, ?_⟩ (by norm_num)
    · exact (tendsto_natCast_atTop_atTop.comp h.m_top).const_mul_atTop two_pos
    · refine log_mul_lim h.H_top two_pos ?_ h.small
      filter_upwards [h.m_top.eventually_gt_atTop 0] with i hi; exact_mod_cast hi
  filter_upwards [cond_tail h.m_top hW2, h.n_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0,
    h.L_top.eventually_ge_atTop 1, (poly_small h.H_top (show (0 : ℝ) < 1 / 2 by norm_num) 0).eventually_lt_const
      (show (0 : ℝ) < 1 / 4 by norm_num)] with i h1 h2 h3 h4 h5 V hV hVm t ht
  have h6 := h1 V hV hVm t ht
  rw [two_log_pow (n i) h2] at h6
  have h7 := (late_le (G := (n i : ℝ) ^ ((1 / 2 : ℝ) / 2)) (Real.rpow_nonneg (Nat.cast_nonneg _) _) h2).trans
      (le_of_eq_of_le (by norm_num) (early_num h2 (ε := 1 / 2) (by norm_num)))
  have h8 : Pr {ω | Big t V (unv V (n i) ω)} ≤ Pr {ω | Big t V (unvG ((n i : ℝ) ^ ((1 / 2 : ℝ) / 2)) V ω)} +
      Pr {ω | ¬ tau ((n i : ℝ) ^ ((1 / 2 : ℝ) / 2)) ω ≤ n i} := by
    refine (Pr_mono fun ω hω => ?_).trans (Pr_union _ _)
    by_cases h : tau ((n i : ℝ) ^ ((1 / 2 : ℝ) / 2)) ω ≤ n i
    · exact Or.inl (Big.mono (unv_anti _ h _) hω)
    · exact Or.inr h
  have h9 : 4 * Real.exp (-(1 / 2 * Real.log (n i))) ≤ (1 + t) * (Real.log (m i) / Real.log (n i)) := by
    rw [mul_div_assoc', le_div_iff₀ h3]
    have : 1 * 1 ≤ (1 + t) * Real.log (m i) := mul_le_mul (by linarith) h4 zero_le_one (by linarith)
    linarith
  have h10 : 64 * (1 + t) * (Real.log (m i) / (1 / 2 * Real.log (n i))) =
      128 * ((1 + t) * (Real.log (m i) / Real.log (n i))) := by field_simp; norm_num
  linarith

/-! ### The statements for a single walk -/

lemma Big_iff {t : ℝ} {ρ f : ℕ} (hρ : 0 < ρ) : Real.exp (-t) ≤ (f : ℝ) / ρ ↔ Real.exp (-t) * ρ ≤ f :=
  le_div_iff₀ (by exact_mod_cast hρ)

lemma R_pos (n m : ℕ) (ω : Steps) : 0 < R n m ω := by rw [R_eq]; exact card_rng_pos _ _

lemma R_le (n m : ℕ) (ω : Steps) : R n m ω ≤ m + 1 := by rw [R_eq]; exact card_rng_le _ _

lemma walk_big (n m : ℕ) (t : ℝ) : Pr {ω | Real.exp (-t) ≤ (F n m ω : ℝ) / R n m ω} =
    PP {p | Big t (rng m p.1) (unv (rng m p.1) n p.2)} := by
  have h1 := one_walk n m fun ρ f _ => Real.exp (-t) * ρ ≤ f
  refine Eq.trans (congrArg Pr (Set.ext fun ω => ?_)) h1
  exact Big_iff (R_pos n m ω)

/-- **Theorem 2**, equation (10), uniformly in `t ≥ t₀`. -/
theorem tail_law (hD : DPRZ) (h : Win l n m) {t₀ : ℝ} (ht₀ : 0 < t₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t : ℝ, t₀ ≤ t →
      |Pr {ω | Real.exp (-t) ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω} /
        (1 - Real.exp (-(min t (Real.log (m i)) * Real.log (m i) / Real.log (n i)))) - 1| ≤ ε := by
  classical
  by_contra hcon
  have hcon' : ∃ᶠ i in l, ∃ t : ℝ, t₀ ≤ t ∧ ¬ |Pr {ω | Real.exp (-t) ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω} /
        (1 - Real.exp (-(min t (Real.log (m i)) * Real.log (m i) / Real.log (n i)))) - 1| ≤ ε := by
    refine Filter.Frequently.mono (not_eventually.1 hcon) fun i hi => ?_
    push Not at hi ⊢; exact hi
  let t : ι → ℝ := fun i => if hi : ∃ t : ℝ, t₀ ≤ t ∧
      ¬ |Pr {ω | Real.exp (-t) ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω} /
        (1 - Real.exp (-(min t (Real.log (m i)) * Real.log (m i) / Real.log (n i)))) - 1| ≤ ε
    then hi.choose else t₀
  have ht : ∀ i, t₀ ≤ t i := fun i => by
    by_cases hi : ∃ t : ℝ, t₀ ≤ t ∧
      ¬ |Pr {ω | Real.exp (-t) ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω} /
        (1 - Real.exp (-(min t (Real.log (m i)) * Real.log (m i) / Real.log (n i)))) - 1| ≤ ε
    · simp only [t, dite_eq_left hi]; exact hi.choose_spec.1
    · simp only [t, dite_eq_right hi]; exact le_rfl
  obtain ⟨i, hi, h1, h2, h3⟩ := (hcon'.and_eventually ((tail_time hD h ht₀ ht hε).and
    ((h.L_top.eventually_gt_atTop 0).and (h.H_top.eventually_gt_atTop 0)))).exists
  have h4 : t i = hi.choose := by simp only [t, dite_eq_left hi]
  refine hi.choose_spec.2 ?_
  rw [← h4, walk_big]
  have h5 : 0 < 1 - Real.exp (-xx (m i) (Real.log (n i)) (t i)) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero, xx]
    have := lt_min (ht₀.trans_le (ht i)) h2
    positivity
  change |_ / (1 - Real.exp (-xx (m i) (Real.log (n i)) (t i))) - 1| ≤ ε
  rw [div_sub_one h5.ne', abs_div, abs_of_pos h5, div_le_iff₀ h5, abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-- **Theorem 2**, equation (11). -/
theorem positive_law (hD : DPRZ) (h : Win l n m) :
    Tendsto (fun i => Pr {ω | 0 < F (n i) (m i) ω} /
      (1 - Real.exp (-(Real.log (m i) ^ 2 / Real.log (n i))))) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tail_law hD h one_pos (half_pos hε), h.L_top.eventually_ge_atTop 1,
    h.m_top.eventually_ge_atTop 1] with i h1 h2 h3
  have hm : (1 : ℝ) ≤ m i := by exact_mod_cast h3
  have h4 : Real.log (m i) ≤ Real.log (m i + 1) := Real.log_le_log (by linarith) (by linarith)
  have h5 := h1 (Real.log (m i + 1)) (h2.trans h4)
  rw [min_eq_right h4, ← pow_two] at h5
  have h6 : {ω | Real.exp (-Real.log (m i + 1)) ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω} =
      {ω | 0 < F (n i) (m i) ω} := by
    ext ω
    have hR : (0 : ℝ) < R (n i) (m i) ω := by exact_mod_cast R_pos _ _ _
    have hR' : (R (n i) (m i) ω : ℝ) ≤ m i + 1 := by exact_mod_cast R_le _ _ _
    simp only [mem_ofPred_eq]
    rw [Real.exp_neg, Real.exp_log (by linarith), le_div_iff₀ hR]
    constructor
    · intro h7
      have h8 : (0 : ℝ) < F (n i) (m i) ω := lt_of_lt_of_le (by positivity) h7
      exact_mod_cast h8
    · intro h7
      have h8 : (1 : ℝ) ≤ F (n i) (m i) ω := by exact_mod_cast h7
      refine le_trans ?_ h8
      rw [inv_mul_le_iff₀ (by linarith), mul_one]; exact hR'
  rw [h6] at h5
  rw [Real.dist_eq]; linarith

end PlanarShortWindows
