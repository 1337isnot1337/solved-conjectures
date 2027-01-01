import Conjectures.PlanarShortWindows.Threshold

/-! # The logarithmic size of the missed part of the range

Equation (8) of the written proof, uniformly over all crossing indices. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- A small set of survivors is covered by further crossings. -/
lemma few_left {r : ℝ} (hr : 2 ≤ r) {E E' : ℕ} (hE : 1 ≤ E) (hEE : E ≤ E') (V : Finset Site) {x q : ℝ}
    (hq0 : 0 ≤ q) (hq : ∀ y ∈ V, ∀ s, Exit r s → s.c = E → Pr (Miss r {y} E' s) ≤ q) (hx : 0 ≤ x) :
    Pr {ω | ((mis r V E ω).card : ℝ) ≤ x ∧ mis r V E' ω ≠ ∅} ≤ x * q := by
  classical
  refine (exit_le hr hE V (P := fun T => (T.card : ℝ) ≤ x)
    (Q := fun T s => ⋃ y ∈ T, Miss r {y} E' s) (ε := x * q)
    (fun T s => Finset.measurableSet_biUnion _ fun y _ => meas_miss r {y} E' s) ?_ ?_).trans
    (mul_le_of_le_one_right (by positivity) (Pr_le_one _))
  · intro T hT hP s hs hc
    refine (Pr_biUnion _ _).trans ((Finset.sum_le_sum fun y hy => hq y (hT hy) s hs hc).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hP hq0
  · rintro k ω hf ⟨h1, h2⟩
    rw [mis_eq hf] at h1
    refine ⟨h1, ?_⟩
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 h2
    rw [mis, Finset.mem_filter] at hy
    obtain ⟨hyV, J, ⟨hp, hxy⟩, hl⟩ := hy
    have hcJ : E' ≤ (run (nx r) J st₀ ω).c := hp.resolve_left hxy
    have hkJ : k ≤ J := by
      by_contra h3
      exact hf.2 J (not_le.1 h3) (hEE.trans hcJ)
    have hne : ∀ j ≤ k, pos ω j ≠ y := by
      intro j hj h3
      rcases lt_or_eq_of_le (hj.trans hkJ) with h4 | h4
      · exact hl j h4 (Or.inl (by rw [run_x₀, h3]; simp))
      · rw [run_x₀, ← h4, h3] at hxy; simp at hxy
    refine mem_biUnion (x := y) (Finset.mem_filter.2 ⟨hyV, hne⟩) ?_
    refine ⟨J - k, ?_, fun i hi => ?_⟩
    · rw [← run_add, Nat.add_sub_cancel' hkJ]; exact ⟨hp, hxy⟩
    · rw [← run_add]; exact hl (k + i) (by omega)

variable {ι : Type*} {l : Filter ι} {m : ι → ℕ} {b r : ι → ℝ}

/-- A standard choice of the crossing radius. -/
lemma mid_of (hm : Tendsto m l atTop) : Mid l m (fun i => √(Real.log (m i)))
    fun i => √(m i) * Real.exp √(Real.log (m i)) where
  m_top := hm
  b_top := Real.tendsto_sqrt_atTop.comp (log_cast_top.comp hm)
  small := by
    have h1 := (Real.tendsto_sqrt_atTop.comp (log_cast_top.comp hm)).inv_tendsto_atTop
    refine h1.congr' ?_
    filter_upwards [(log_cast_top.comp hm).eventually_gt_atTop 0] with i hi
    have hi' : 0 < Real.log (m i) := hi
    simp only [Pi.inv_apply, Function.comp_apply]
    rw [Real.sqrt_div_self']; simp
  r_eq _ := rfl

/-- Upper bound for the number of survivors. -/
lemma level_up (hM : Mid l m b r) {η : ℝ} (hη : 0 < η) : ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j → ∀ y : ℝ,
    PP {p | Inside (r i) (rng (m i) p.1) ∧ Real.exp y ≤ ((mis (r i) (rng (m i) p.1) j p.2).card : ℝ)} ≤
      4 * Real.exp (Real.log (m i) - y - ((j - 1 : ℕ) : ℝ) * ((1 - η) * cc / Real.log (m i))) := by
  filter_upwards [mis_markov_joint hM hη, hM.ev] with i hi h2 j hj y
  refine (hi j hj _ (Real.exp_pos y)).trans ?_
  have hm1 : (1 : ℝ) ≤ m i := by exact_mod_cast (by omega : 1 ≤ m i)
  rw [show ∀ u v w : ℝ, u - v - w = u + (-v + -w) by intros; ring, Real.exp_add, Real.exp_log (by linarith),
    Real.exp_add, Real.exp_neg y]
  calc _ ≤ (2 * (m i : ℝ)) * (2 * Real.exp (-(((j - 1 : ℕ) : ℝ) * ((1 - η) * cc / Real.log (m i))))) / Real.exp y := by
        gcongr; linarith
    _ = _ := by ring

/-- Lower bound for the number of survivors, uniformly below the threshold. -/
lemma level_low (hD : DPRZ) (hM : Mid l m b r) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j → cc * j / Real.log (m i) ^ 2 ≤ 1 - ε →
      PP {p | ((mis (r i) (rng (m i) p.1) j p.2).card : ℝ) ≤
        Real.exp (Real.log (m i) * (1 - cc * j / Real.log (m i) ^ 2 - ε))} ≤ a := by
  have hc := cc_pos
  have hL := hM.L_top
  have hL2 : Tendsto (fun i => Real.log (m i) ^ 2) l atTop := (tendsto_pow_atTop two_ne_zero).comp hL
  let K : ι → ℕ := fun i => ⌊(1 - ε / 2) * Real.log (m i) ^ 2 / cc⌋₊
  have hunc := uncovered hD hM (k := fun i => max 1 (K i)) (fun i => le_max_left _ _)
    (show 1 - ε / 4 < 1 by linarith) (by
      filter_upwards [hL2.eventually_ge_atTop (4 * cc), hL.eventually_gt_atTop 0] with i h1 h2
      rw [div_le_iff₀ (by positivity)]
      have h3 : ((max 1 (K i) : ℕ) : ℝ) ≤ (1 - ε / 4) * Real.log (m i) ^ 2 / cc := by
        rw [Nat.cast_max]
        refine max_le ?_ ?_
        · rw [Nat.cast_one, le_div_iff₀ hc]; nlinarith
        · refine (Nat.floor_le (by
            have : 0 ≤ 1 - ε / 2 := by linarith
            positivity)).trans ?_
          gcongr; linarith
      rw [le_div_iff₀ hc] at h3; linarith)
  have hsm : Tendsto (fun i => 2 * Real.exp (-(ε / 4 * Real.log (m i)) + cc * (Real.log (m i))⁻¹)) l (𝓝 0) := by
    have h1 : Tendsto (fun i => -(ε / 4 * Real.log (m i)) + cc * (Real.log (m i))⁻¹) l atBot :=
      (tendsto_neg_atTop_atBot.comp (hL.const_mul_atTop (show 0 < ε / 4 by positivity))).atBot_add
        (hL.inv_tendsto_atTop.const_mul cc)
    have := (Real.tendsto_exp_atBot.comp h1).const_mul 2
    simpa using this
  filter_upwards [miss_first hM (show 0 < ε / 4 by positivity), hM.ev, hunc.eventually_lt_const (show 0 < a / 3 by positivity),
    hsm.eventually_lt_const (show 0 < a / 3 by positivity),
    (inside_lim hM).eventually_lt_const (show 0 < a / 3 by positivity),
    hM.r_top.eventually_ge_atTop 2, hL2.eventually_ge_atTop (2 * cc / ε)] with i h1 h2 h3 h4 h5 hr h6 j hj hj2
  set L := Real.log (m i) with hLd
  have hL0 : 0 < L := by linarith [h2.2.1]
  set u := cc * j / L ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hjL : (j : ℝ) = u * L ^ 2 / cc := by rw [hu]; field_simp
  have hKlo : (1 - ε / 2) * L ^ 2 / cc - 1 ≤ K i := by
    have := Nat.lt_floor_add_one ((1 - ε / 2) * L ^ 2 / cc); simp only [K]; linarith
  have h7 : 1 ≤ ε / 2 * L ^ 2 / cc := by
    rw [le_div_iff₀ hc]
    rw [div_le_iff₀ hε] at h6; linarith
  have hjK : j ≤ K i := by
    have : (j : ℝ) ≤ K i := by
      have h8 : (j : ℝ) ≤ (1 - ε) * L ^ 2 / cc := by rw [hjL]; gcongr
      have h9 : (1 - ε / 2) * L ^ 2 / cc = (1 - ε) * L ^ 2 / cc + ε / 2 * L ^ 2 / cc := by ring
      linarith
    exact_mod_cast this
  have hK1 : max 1 (K i) = K i := max_eq_right (hj.trans hjK)
  rw [hK1] at h3
  set x := Real.exp (L * (1 - u - ε)) with hx
  set q := 2 * Real.exp (-(((K i - j : ℕ) : ℝ) * ((1 - ε / 4) * cc / L))) with hq
  have h8 := PP_rng_and_le (m i) (P := Inside (r i))
    (Q := fun V ω => ((mis (r i) V j ω).card : ℝ) ≤ x ∧ mis (r i) V (K i) ω ≠ ∅)
    (fun V => (meas_mis (r i) V j fun T => (T.card : ℝ) ≤ x).inter (meas_mis (r i) V (K i) fun T => T ≠ ∅))
    (c := x * q) fun ζ hζ => few_left hr hj hjK _ (by positivity) (fun y hy s hs hc => by
      have := (h1 y (hζ y hy) (K i) (hj.trans hjK)).2 s hs
      rwa [hc] at this) (Real.exp_pos _).le
  have h9 : x * q ≤ 2 * Real.exp (-(ε / 4 * L) + cc * L⁻¹) := by
    rw [hx, hq, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
    have h10 : ((1 - ε / 2 - u) * L ^ 2 / cc - 1) * ((1 - ε / 4) * cc / L) ≤
        ((K i - j : ℕ) : ℝ) * ((1 - ε / 4) * cc / L) := by
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (mul_nonneg (by linarith) hc.le) hL0.le)
      rw [Nat.cast_sub hjK, hjL]
      have : (1 - ε / 2 - u) * L ^ 2 / cc = (1 - ε / 2) * L ^ 2 / cc - u * L ^ 2 / cc := by ring
      linarith
    have h11 : ((1 - ε / 2 - u) * L ^ 2 / cc - 1) * ((1 - ε / 4) * cc / L) =
        (1 - ε / 4) * (1 - ε / 2 - u) * L - (1 - ε / 4) * (cc * L⁻¹) := by field_simp
    have h12 : 0 ≤ cc * L⁻¹ := by positivity
    have h13 : 0 ≤ ε * (cc * L⁻¹) := by positivity
    have h14 : (1 - u - ε) * L - (1 - ε / 4) * (1 - ε / 2 - u) * L = -(ε / 4 * L) - ε / 4 * (ε / 2 + u) * L := by ring
    have h15 : 0 ≤ ε / 4 * (ε / 2 + u) * L := by positivity
    linarith
  have h10 : PP {p | ((mis (r i) (rng (m i) p.1) j p.2).card : ℝ) ≤ x} ≤
      (x * q + Pr {η | ¬ Inside (r i) (rng (m i) η)}) + PP {p | mis (r i) (rng (m i) p.1) (K i) p.2 = ∅} := by
    refine (PP_mono ?_).trans ((PP_union _ _).trans (add_le_add_left ((PP_union _ _).trans
      (add_le_add (h8.trans (mul_le_of_le_one_right (by positivity) (Pr_le_one _)))
        (PP_fst_le {η | ¬ Inside (r i) (rng (m i) η)}))) _))
    intro p hp
    by_cases h11 : mis (r i) (rng (m i) p.1) (K i) p.2 = ∅
    · exact Or.inr h11
    · by_cases h12 : Inside (r i) (rng (m i) p.1)
      · exact Or.inl (Or.inl ⟨h12, hp, h11⟩)
      · exact Or.inl (Or.inr h12)
  linarith

end PlanarShortWindows
