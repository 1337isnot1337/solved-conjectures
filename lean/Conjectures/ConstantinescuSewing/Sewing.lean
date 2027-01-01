import Conjectures.ConstantinescuSewing.Model

/-!
# The sewing function of a zigzag
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

open Data

local notation "π" => Real.pi

variable {c a : ℝ} {d : Data}

/-- Points of the cut strip far away are close to the outer end. -/
lemma Dm_far (hc : 0 ≤ c) {s : ℝ} (hs : c * s < 1) : ∃ R, ∀ w ∈ Dm c d univ, R < ‖w‖ →
    s < w.re := by
  have h1 : 0 < 1 - c * s := by linarith
  refine ⟨2 * (|s| / (1 - c * s)) + 2 * π, fun w hw hR => ?_⟩
  by_contra hn
  rw [not_lt] at hn
  have h2 : tt c w ≤ |s| / (1 - c * s) := by
    rw [tt]
    have h3 := hw.1.1
    exact div_le_div₀ (abs_nonneg s) (hn.trans (le_abs_self s)) h1 (by nlinarith)
  have h4 : w.re ≤ tt c w := by
    rw [tt, le_div_iff₀ (by linarith [hw.1.2])]
    have := mul_nonneg hc (mul_self_nonneg w.re)
    nlinarith
  have h5 := Dom_im hw
  have h6 := norm_le_abs_re_add_abs_im w
  rw [abs_of_pos hw.1.1, abs_of_pos h5.1] at h6
  linarith [h5.2.1]

theorem exists_weld (hc : 0 ≤ c) (hd : d.Zig) (ha : 0 ≤ a) :
    ∃ Φ F g T β, HMap (Dm c d univ) (sg c d univ) (Ex d.p d.p') (z₀ c) Φ F (bX c d univ) ∧
      Norm (Dm c d univ) (sg c d univ) (bX c d univ) a g T ∧ Weld c a g β := by
  have hcd := cutDomain (J := univ) hc hd.exh_p hd.exh_q hd.exh_p' hd.exh_q'
  obtain ⟨Φ, F, X, hX'⟩ := hcd.exists_hMap (z₀_mem hc)
  have hX : HMap (Dm c d univ) (sg c d univ) (Ex d.p d.p') (z₀ c) Φ F (bX c d univ) := by
    rw [← Data.bX_unique hc hd countable_Ex hX']; exact hX'
  have hσ : Continuous (sg c d univ) := sig_cont hc hd.exh_p hd.exh_q hd.exh_p' hd.exh_q'
  have hσi : Function.Injective (sg c d univ) :=
    sig_inj hc hd.exh_p hd.exh_q hd.exh_p' hd.exh_q'
  obtain ⟨g, T, h⟩ := hX.exists_norm hσ a
  have T1 := h.T_one hX.X_mono
  have T2 := h.T_neg hX.X_mono
  have pos : ∀ x, 0 < x → 0 < T (Real.cosh (π * x)) := fun x hx => by
    rw [← T1]; refine h.T_mono ?_
    have := cosh_lt le_rfl hx
    simpa using this
  have neg : ∀ y, a < y → T (-Real.cosh (π * y)) < -1 := fun y hy => by
    rw [← T2]; exact h.T_mono (neg_lt_neg (cosh_lt ha hy))
  -- the half-strip with its lower side is mapped onto the fundamental domain
  have fd : ∀ z ∈ Hl, g z ∈ Data.Fd c d := by
    rintro z (hz | ⟨h1, h2⟩)
    · exact Or.inl (h.maps hz)
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [h1])
      rw [e, h.lower _ h2]; exact Or.inr ⟨_, pos _ h2, rfl⟩
  have fd' : ∀ w ∈ Data.Fd c d, ∃ z ∈ Hl, g z = w := by
    rintro w (hw | ⟨s, hs, rfl⟩)
    · obtain ⟨z, hz, e⟩ := h.onto hw
      exact ⟨z, Or.inl hz, e⟩
    · obtain ⟨r, rfl⟩ := h.T_surj s
      have hr : 1 < r := h.T_mono.lt_iff_lt.1 (by rw [T1]; exact hs)
      obtain ⟨x, hx, e⟩ := exists_cosh (a := 0) (by simpa using hr)
      exact ⟨x, lower_mem hx, by rw [h.lower x hx, e]⟩
  have gi : ∀ z ∈ Hl, ∀ z' ∈ Hl, g z = g z' → z = z' := by
    have key : ∀ z ∈ Hs, ∀ s, g z ≠ sg c d univ s := fun z hz s e =>
      sig_notMem hc hd.exh_p hd.exh_q hd.exh_p' hd.exh_q' s (e ▸ h.maps hz)
    have real : ∀ {z : ℂ}, z.im = 0 → z = (z.re : ℂ) := fun h1 => Complex.ext rfl (by simp [h1])
    rintro z (hz | ⟨h1, h2⟩) z' (hz' | ⟨h1', h2'⟩) e
    · exact h.inj hz hz' e
    · rw [real h1', h.lower _ h2'] at e; exact absurd e (key z hz _)
    · rw [real h1, h.lower _ h2] at e; exact absurd e.symm (key z' hz' _)
    · rw [real h1, real h1', h.lower _ h2, h.lower _ h2'] at e
      have e1 := h.T_mono.injective (hσi e)
      have e2 := Real.cosh_strictMonoOn.injOn (mem_Ici.2 (by positivity)) (mem_Ici.2
        (by positivity)) e1
      have e3 := mul_left_cancel₀ Real.pi_ne_zero e2
      rw [real h1, real h1', e3]
  -- the sewing function
  have ex : ∀ x : ℝ, ∃ y : ℝ, 0 < x → a < y ∧ g (y + I) = g x + 2 * π * I := by
    intro x
    by_cases hx : 0 < x
    · obtain ⟨t, ht, e⟩ := Data.exists_upper hc hd (pos x hx)
      obtain ⟨r, hr⟩ := h.T_surj (-1 - t)
      have hr' : r < -Real.cosh (π * a) := h.T_mono.lt_iff_lt.1 (by rw [T2, hr]; linarith)
      obtain ⟨y, hy, e1⟩ := exists_cosh (a := a) (r := -r) (by linarith)
      refine ⟨y, fun _ => ⟨hy, ?_⟩⟩
      rw [h.upper ha y hy, e1, neg_neg, hr, e, h.lower x hx]
    · exact ⟨0, fun h => absurd h hx⟩
  choose β hβ using ex
  refine ⟨Φ, F, g, T, β, hX, h, ?_⟩
  have inj : ∀ z ∈ Hl, ∀ z' ∈ Hl, exp (g z) = exp (g z') → z = z' := fun z hz z' hz' e =>
    gi z hz z' hz' (Data.exp_inj hc hd (fd z hz) (fd z' hz') e)
  have up : ∀ y y' : ℝ, a < y → a < y' → g (y + I) = g (y' + I) → y = y' := by
    intro y y' hy hy' e
    rw [h.upper ha y hy, h.upper ha y' hy'] at e
    have e1 := neg_injective (h.T_mono.injective (hσi e))
    have e2 := Real.cosh_strictMonoOn.injOn
      (mem_Ici.2 (mul_nonneg Real.pi_pos.le (ha.trans hy.le)))
      (mem_Ici.2 (mul_nonneg Real.pi_pos.le (ha.trans hy'.le))) e1
    exact mul_left_cancel₀ Real.pi_ne_zero e2
  refine ⟨ha, h.cont, h.diff, ?_, ?_, ?_, fun x hx => (hβ x hx).1, ?_, fun x hx => (hβ x hx).2,
    inj, ?_⟩
  · rintro z (hz | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact (h.maps hz).1
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [h1])
      rw [e, h.lower _ h2]; exact (lower_coord hc hd.exh_p' hd.exh_q' (pos _ h2)).1
    · have e : z = z.re + I := Complex.ext (by simp) (by simp [h1])
      rw [e, h.upper ha _ h2]; exact (upper_coord hc hd.exh_p hd.exh_q (neg _ h2)).1
  · intro z hz hn
    have hn' : z ∉ Hs := fun h => hn (Or.inl h)
    rw [h.bdry z hz hn']
    have hC : 1 ≤ Real.cosh (π * a) := Real.one_le_cosh _
    have key : -Real.cosh (π * a) ≤ (ch z).re ∧ (ch z).re ≤ 1 := by
      rcases hz.1.eq_or_lt with h1 | h1
      · have := ch_left h1.symm
        exact ⟨by linarith [this.1], this.2⟩
      rcases hz.2.1.eq_or_lt with h2 | h2
      · exact absurd (Or.inr (Or.inl ⟨h2.symm, h1⟩)) hn
      rcases hz.2.2.eq_or_lt with h3 | h3
      · rw [ch_upper h3]
        have h4 : z.re ≤ a := not_lt.1 fun h4 => hn (Or.inr (Or.inr ⟨h3, h4⟩))
        have h5 : Real.cosh (π * z.re) ≤ Real.cosh (π * a) := by
          rcases h4.eq_or_lt with h4 | h4
          · rw [h4]
          · exact (cosh_lt h1.le h4).le
        exact ⟨neg_le_neg h5, by linarith [Real.one_le_cosh (π * z.re)]⟩
      · exact absurd ⟨h1, h2, h3⟩ hn'
    exact edge_re hd.exh_p' (by rw [← T2]; exact h.T_mono.monotone key.1)
      (by rw [← T1]; exact h.T_mono.monotone key.2)
  · intro s hs
    obtain ⟨s', hs', hs1⟩ : ∃ s', s < s' ∧ c * s' < 1 := by
      have h1 : ∀ᶠ s' in 𝓝 s, c * s' < 1 :=
        (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const hs
      have h1' : ∀ᶠ s' in 𝓝[>] s, c * s' < 1 := nhdsWithin_le_nhds h1
      obtain ⟨s', h2, h3⟩ := (h1'.and self_mem_nhdsWithin).exists
      exact ⟨s', h3, h2⟩
    obtain ⟨R, hR⟩ := Dm_far (d := d) hc hs1
    have h1 : Tendsto (fun z => ‖g z‖) (cocompact ℂ ⊓ 𝓟 Hs) atTop := by
      have := h.inf
      rw [← Metric.cobounded_eq_cocompact (α := ℂ)] at this
      rw [← Metric.cobounded_eq_cocompact (α := ℂ)]
      exact tendsto_norm_atTop_iff_cobounded.2 this
    have h2 := eventually_inf_principal.1 (h1.eventually_gt_atTop R)
    rw [← Metric.cobounded_eq_cocompact (α := ℂ)] at h2
    obtain ⟨R', -, hR'⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h2
    have h3 : ∀ z ∈ Hs, R' < z.re → s' < (g z).re := fun z hz h4 => by
      refine hR _ (h.maps hz) (hR' ?_ hz)
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
      exact h4.trans_le ((le_abs_self _).trans (abs_re_le_norm z))
    refine ⟨R', fun z hz h4 => hs'.trans_le ?_⟩
    have h5 : Tendsto (fun w => (g w).re) (𝓝[Hs] z) (𝓝 (g z).re) :=
      (continuous_re.tendsto _).comp ((h.cont z hz).mono Hs_sub)
    have : (𝓝[Hs] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (Hc_sub_closure hz)
    refine ge_of_tendsto h5 ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((isOpen_lt continuous_const continuous_re).mem_nhds h4)] with w hw h6 using (h3 w hw h6).le
  · intro y hy
    obtain ⟨s, hs, e⟩ := Data.exists_lower hc hd (t := -1 - T (-Real.cosh (π * y)))
      (by linarith [neg y hy])
    obtain ⟨r, rfl⟩ := h.T_surj s
    have hr : 1 < r := h.T_mono.lt_iff_lt.1 (by rw [T1]; exact hs)
    obtain ⟨x, hx, e1⟩ := exists_cosh (a := 0) (by simpa using hr)
    refine ⟨x, hx, up _ _ (hβ x hx).1 hy ?_⟩
    rw [(hβ x hx).2, h.lower x hx, e1, h.upper ha y hy, ← e]; congr 1; ring
  · intro w hw hw'
    obtain ⟨v, hv, e⟩ := Data.exp_surj hd hw hw'
    obtain ⟨z, hz, rfl⟩ := fd' v hv
    exact ⟨z, hz, e⟩

end ConstantinescuSewing
