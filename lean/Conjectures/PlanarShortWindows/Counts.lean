import Conjectures.PlanarShortWindows.Concentration
import Conjectures.PlanarShortWindows.Escape
import Conjectures.PlanarShortWindows.LocalTime

/-! # The count at time `n` as the number of missed sites at a random crossing index -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι} {n m : ι → ℕ} {b r : ι → ℝ}

/-- The windows considered: `n, m → ∞` with `log m = o(log n)`. -/
structure Win (l : Filter ι) (n m : ι → ℕ) : Prop where
  n_top : Tendsto n l atTop
  m_top : Tendsto m l atTop
  small : Tendsto (fun i => Real.log (m i) / Real.log (n i)) l (𝓝 0)

namespace Win

lemma H_top (h : Win l n m) : Tendsto (fun i => Real.log (n i)) l atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.n_top)

lemma L_top (h : Win l n m) : Tendsto (fun i => Real.log (m i)) l atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.m_top)

lemma far (h : Win l n m) (hM : Mid l m b r) : Far l n r where
  n_top := h.n_top
  r_top := hM.r_top
  small := by
    have h1 := ((hM.small.const_add (1 / 2)).mul h.small)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hM.log_r, h.L_top.eventually_gt_atTop 0] with i hi hl
    rw [hi]; field_simp

end Win

/-- The radius of the exit that replaces the time `n`. -/
noncomputable def sq (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2)

lemma unvG_ae {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) : ∀ᵐ ω ∂W, ∀ V, Inside r V →
    1 ≤ Cnt r G ω ∧ unvG G V ω = mis r V (Cnt r G ω) ω := by
  filter_upwards [leave_as (G := G) (by linarith)] with ω hω V hV
  exact unvG_eq (by linarith) hrG hV hω

/-- With probability tending to one the unvisited sites at time `n` are those missed at the
index `J`. -/
lemma count_lim (h : Win l n m) (hM : Mid l m b r) :
    Tendsto (fun i => PP {p | ¬ (1 ≤ Cnt (r i) (sq (n i)) p.2 ∧ unv (rng (m i) p.1) (n i) p.2 =
      mis (r i) (rng (m i) p.1) (Cnt (r i) (sq (n i)) p.2) p.2)}) l (𝓝 0) := by
  have h1 := (h.far hM).same_lim.add (inside_lim hM)
  rw [add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => PP_nonneg _) ?_ h1
  filter_upwards [((h.far hM).wide one_pos).ev] with i ⟨e1, e2, _⟩
  refine (PP_mono_ae (D' := {p | p.2 ∈ {ω | ¬ Same (r i) (sq (n i)) (n i) ω}} ∪
    {p | p.1 ∈ {η | ¬ Inside (r i) (rng (m i) η)}}) ?_).trans
    ((PP_union _ _).trans (add_le_add (PP_snd_le _) (PP_fst_le _)))
  filter_upwards [PP_ae_snd (unvG_ae (by linarith) e2)] with p hp hq
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
  obtain ⟨h2, h3⟩ := hp _ hc.2
  exact hq ⟨h2, (hc.1.2 _ fun y hy => (hc.2 y hy).trans (by linarith)).trans h3⟩

/-- **Events at the time `n`** follow from the same events at deterministic crossing indices. -/
lemma at_time (h : Win l n m) (hM : Mid l m b r) {Q : ι → ℕ → Finset Site → Finset Site → Prop}
    (hQ : ∀ A : ℝ, 0 < A → ∀ k : ι → ℕ, (∀ i, 1 ≤ k i) → (∀ᶠ i in l, (k i : ℝ) ≤ A * Real.log (n i)) →
      Tendsto (fun i => PP {p | Q i (k i) (rng (m i) p.1) (mis (r i) (rng (m i) p.1) (k i) p.2)}) l (𝓝 0)) :
    Tendsto (fun i => PP {p | Q i (Cnt (r i) (sq (n i)) p.2) (rng (m i) p.1)
      (unv (rng (m i) p.1) (n i) p.2)}) l (𝓝 0) := by
  have h1 := random_index ((h.far hM).wide one_pos) m (Q := Q) fun A hA k hk hk2 => hQ A hA k hk (by
    filter_upwards [hk2, (h.far hM).n_pos] with i hi hn
    rwa [two_log_half _ hn] at hi)
  have h2 := h1.add (count_lim h hM)
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => PP_nonneg _) (fun i => (PP_mono ?_).trans (PP_union _ _)) h2
  intro p hp
  by_cases hc : 1 ≤ Cnt (r i) (sq (n i)) p.2 ∧ unv (rng (m i) p.1) (n i) p.2 =
      mis (r i) (rng (m i) p.1) (Cnt (r i) (sq (n i)) p.2) p.2
  · left
    refine ⟨hc.1, ?_⟩
    have hp' : Q i (Cnt (r i) (sq (n i)) p.2) (rng (m i) p.1) (unv (rng (m i) p.1) (n i) p.2) := hp
    rw [hc.2] at hp'; exact hp'
  · exact Or.inr hc

lemma abs_log_le {x : ℝ} (h : |x - 1| ≤ 1 / 2) : |Real.log x| ≤ 2 * |x - 1| := by
  have h1 := abs_le.1 h
  have hx : 0 < x := by linarith
  have h2 := Real.log_le_sub_one_of_pos hx
  have h3 := Real.one_sub_inv_le_log_of_pos hx
  have h4 : 1 - x⁻¹ = (x - 1) * x⁻¹ := by field_simp
  have h5 : x⁻¹ ≤ 2 := by rw [inv_le_comm₀ hx two_pos]; linarith
  rw [h4] at h3
  have h6 : |(x - 1) * x⁻¹| ≤ 2 * |x - 1| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hx), mul_comm]
    exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  refine abs_le.2 ⟨by linarith [(abs_le.1 h6).1], ?_⟩
  linarith [le_abs_self (x - 1), abs_nonneg (x - 1)]

/-- The logarithmic ratio `log (R / (F ∨ 1))`. -/
noncomputable def lr (V T : Finset Site) : ℝ := Real.log ((V.card : ℝ) / max (T.card : ℝ) 1)

/-- Concentration on the logarithmic scale. -/
lemma lr_conc {m k : ι → ℕ} (hM : Mid l m b r) (hk1 : ∀ i, 1 ≤ k i)
    (hk : Tendsto (fun i => k i * (1 + b i) / Real.log (m i) ^ 2) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => PP {p | ε ≤ |lr (rng (m i) p.1) (mis (r i) (rng (m i) p.1) (k i) p.2) -
      cc * k i / Real.log (m i)|}) l (𝓝 0) := by
  have hδ : 0 < min (1 / 2) (ε / 2) := by positivity
  refine squeeze_zero (fun _ => PP_nonneg _) (fun i => PP_mono ?_) (concentration hM hk1 hk hδ)
  intro p hp
  by_contra hc
  simp only [mem_ofPred_eq, not_le] at hc
  set R : ℝ := ((rng (m i) p.1).card : ℝ) with hR
  set Z := (mis (r i) (rng (m i) p.1) (k i) p.2).card with hZ
  have hR0 : 0 < R := by rw [hR]; exact_mod_cast card_rng_pos _ _
  have hq := pm_pos (m i) (k i)
  set q := pm (m i) (k i) with hqd
  have hqR : 0 < q * R := by positivity
  have h1 : |(Z : ℝ) / (q * R) - 1| < min (1 / 2) (ε / 2) := by
    rw [div_sub_one hqR.ne', abs_div, abs_of_pos hqR, div_lt_iff₀ hqR]; exact hc
  have h2 := abs_log_le (h1.le.trans (min_le_left _ _))
  have hZ0 : 0 < (Z : ℝ) := by
    have := (abs_lt.1 (h1.trans_le (min_le_left _ _))).1
    have h3 : 0 < (Z : ℝ) / (q * R) := by linarith
    by_contra h4
    have : (Z : ℝ) = 0 := le_antisymm (not_lt.1 h4) (Nat.cast_nonneg _)
    rw [this, zero_div] at h3; exact lt_irrefl _ h3
  have hZ1 : (1 : ℝ) ≤ Z := by exact_mod_cast (by exact_mod_cast hZ0 : 0 < Z)
  have h3 : lr (rng (m i) p.1) (mis (r i) (rng (m i) p.1) (k i) p.2) - cc * k i / Real.log (m i) =
      -Real.log ((Z : ℝ) / (q * R)) := by
    rw [lr, ← hZ, ← hR, max_eq_left hZ1, Real.log_div hR0.ne' hZ0.ne', Real.log_div hZ0.ne' hqR.ne',
      Real.log_mul hq.ne' hR0.ne', hqd, pm, Real.log_exp]; ring
  have hp' : ε ≤ |lr (rng (m i) p.1) (mis (r i) (rng (m i) p.1) (k i) p.2) - cc * k i / Real.log (m i)| := hp
  rw [h3, abs_neg] at hp'
  have := h1.trans_le (min_le_right _ _)
  linarith

/-- The auxiliary radius `√m e^b` with `b = log m / √(log n)`. -/
lemma mid_big (h : Win l n m) (hL : Tendsto (fun i => Real.log (n i) / Real.log (m i) ^ 2) l (𝓝 0)) :
    Mid l m (fun i => Real.log (m i) / √(Real.log (n i)))
      (fun i => √(m i) * Real.exp (Real.log (m i) / √(Real.log (n i)))) where
  m_top := h.m_top
  b_top := by
    have h1 : Tendsto (fun i => √(Real.log (m i) ^ 2 / Real.log (n i))) l atTop := by
      refine Real.tendsto_sqrt_atTop.comp ?_
      have := (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨hL, by
        filter_upwards [h.H_top.eventually_gt_atTop 0, h.L_top.eventually_gt_atTop 0] with i h1 h2
        exact div_pos h1 (pow_pos h2 2)⟩))
      refine this.congr fun i => ?_
      simp only [Pi.inv_apply, inv_div]
    refine h1.congr' ?_
    filter_upwards [h.L_top.eventually_gt_atTop 0] with i h2
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h2.le]
  small := by
    have h1 := (Real.tendsto_sqrt_atTop.comp h.H_top).inv_tendsto_atTop
    refine h1.congr' ?_
    filter_upwards [h.L_top.eventually_gt_atTop 0] with i h2
    simp only [Pi.inv_apply, Function.comp]; field_simp
  r_eq _ := rfl

/-- **Equation (19)**: for `log n = o(log² m)` the logarithmic ratio is `c J / log m + o(1)`. -/
lemma lr_time (h : Win l n m) (hL : Tendsto (fun i => Real.log (n i) / Real.log (m i) ^ 2) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => PP {p | ε ≤ |lr (rng (m i) p.1) (unv (rng (m i) p.1) (n i) p.2) -
      cc * Cnt (√(m i) * Real.exp (Real.log (m i) / √(Real.log (n i)))) (sq (n i)) p.2 / Real.log (m i)|})
      l (𝓝 0) := by
  have hM := mid_big h hL
  refine at_time h hM (Q := fun i k V T => ε ≤ |lr V T - cc * k / Real.log (m i)|)
    fun A hA k hk1 hk2 => lr_conc hM hk1 ?_ hε
  have h1 : Tendsto (fun i => A * (Real.log (n i) / Real.log (m i) ^ 2 +
      √(Real.log (n i) / Real.log (m i) ^ 2))) l (𝓝 0) := by
    have h2 := (Real.continuous_sqrt.tendsto 0).comp hL
    rw [Real.sqrt_zero] at h2
    have := (hL.add h2).const_mul A; simpa using this
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [h.L_top.eventually_gt_atTop 0] with i hi
    positivity
  · filter_upwards [hk2, h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0] with i h2 h3 h4
    have h5 : 0 < √(Real.log (n i)) := Real.sqrt_pos.2 h4
    have h6 : √(Real.log (n i)) ^ 2 = Real.log (n i) := Real.sq_sqrt h4.le
    calc _ ≤ A * Real.log (n i) * (1 + Real.log (m i) / √(Real.log (n i))) / Real.log (m i) ^ 2 := by gcongr
      _ = A * (Real.log (n i) / Real.log (m i) ^ 2 + √(Real.log (n i)) / Real.log (m i)) := by
        have key : ∀ H s L : ℝ, 0 < s → 0 < L → s ^ 2 = H →
            A * H * (1 + L / s) / L ^ 2 = A * (H / L ^ 2 + s / L) := by
          rintro H s L hs hL rfl; field_simp
        exact key _ _ _ h5 h3 h6
      _ = _ := by rw [Real.sqrt_div h4.le, Real.sqrt_sq h3.le]

end PlanarShortWindows
