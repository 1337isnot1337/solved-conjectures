import Definitions.Def_Prove2MeSteinerbergerDelayPeriods


open Prove2MeSteinerbergerDelayPeriods

open scoped BigOperators

open Real Set MeasureTheory

namespace SteinSol

lemma E_strictMonoOn : StrictMonoOn expNegInvGlue (Ioi 0) := by
  intro s hs t ht hst
  have hs' : ¬ s ≤ 0 := not_le.mpr hs
  have ht' : ¬ t ≤ 0 := not_le.mpr ht
  simp only [expNegInvGlue, hs', ht', if_false]
  apply Real.exp_lt_exp.mpr
  have := (inv_lt_inv₀ ht hs).mpr hst
  linarith

lemma E_le {s t : ℝ} (hst : s ≤ t) : expNegInvGlue s ≤ expNegInvGlue t := by
  rcases le_or_gt s 0 with hs | hs
  · rw [expNegInvGlue.zero_of_nonpos hs]; exact expNegInvGlue.nonneg t
  · exact E_strictMonoOn.monotoneOn hs (lt_of_lt_of_le hs hst) hst

lemma E_hasDerivAt {u : ℝ} (hu : 0 < u) :
    ∃ e' : ℝ, 0 < e' ∧ HasDerivAt expNegInvGlue e' u := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t⁻¹)) (Real.exp (-u⁻¹) * -(-(u ^ 2)⁻¹)) u :=
    ((hasDerivAt_inv hu.ne').neg).exp
  refine ⟨Real.exp (-u⁻¹) * -(-(u ^ 2)⁻¹), ?_, ?_⟩
  · have : 0 < (u ^ 2)⁻¹ := by positivity
    have := Real.exp_pos (-u⁻¹)
    simp only [neg_neg]; positivity
  · apply h1.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hu] with t ht
    have ht' : ¬ t ≤ 0 := not_le.mpr ht
    simp [expNegInvGlue, ht']

lemma cos_sep {c0 α γ : ℝ} (hc0 : 0 ≤ c0) (h1 : c0 < cos α) (h2 : c0 ≤ cos γ) :
    2 * c0 ^ 2 - 1 ≤ cos (γ - α) := by
  rw [cos_sub]
  have ha := sin_sq_add_cos_sq α
  have hg := sin_sq_add_cos_sq γ
  nlinarith [sq_nonneg (sin α + sin γ), mul_nonneg hc0 hc0,
    mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h2),
    mul_nonneg (sub_nonneg.mpr h1.le) hc0, mul_nonneg (sub_nonneg.mpr h2) hc0]

theorem main (T : ℝ) (hT : 0 < T) (hNR : ¬ Resonant T) :
    ∃ f : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k f) ∧
      IsLeast {s | 0 < s ∧ Function.Periodic f s} T ∧
      (∃ x, f x < 0) ∧ (∃ x, 0 < f x) ∧ (∫ x in (0 : ℝ)..T, f x)=0 ∧
      OneSided f ∧ ¬ Sinusoid f ∧
      Set.ncard {x | x ∈ Set.Ico 0 T ∧ f x=0}=2 ∧
      ∀ x, f x=0 → deriv f x ≠ 0 := by
  have hπ := Real.pi_pos
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * π / T := ⟨_, rfl⟩
  have hβpos : 0 < β := by rw [hβ]; positivity
  have hβT : β * T = 2 * π := by rw [hβ]; field_simp
  have hcosβ : cos β < 1 := by
    rcases lt_or_eq_of_le (cos_le_one β) with h | h
    · exact h
    · exfalso; apply hNR
      obtain ⟨n, hn⟩ := (cos_eq_one_iff β).mp h
      refine ⟨n, ?_⟩
      have h2 : ((n : ℝ) * T - 1) * (2 * π) = 0 := by
        have : (n : ℝ) * (2 * π) * T = 2 * π := by rw [hn, hβT]
        linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exfalso; linarith
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 1 - (1 - cos β) / 4 := ⟨_, rfl⟩
  have hc0lo : 1 / 2 ≤ c0 := by rw [hc0]; linarith [neg_one_le_cos β]
  have hc0hi : c0 < 1 := by rw [hc0]; linarith
  have hc0sep : cos β < 2 * c0 ^ 2 - 1 := by
    rw [hc0]; nlinarith [sq_pos_of_pos (sub_pos.mpr hcosβ)]
  have hc0nn : (0 : ℝ) ≤ c0 := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = expNegInvGlue (1 - c0) := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM]; exact expNegInvGlue.pos_of_pos (by linarith)
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => expNegInvGlue (cos (β * x) - c0) := ⟨_, rfl⟩
  have hgcont : Continuous g := by
    rw [hg]
    exact (expNegInvGlue.contDiff (n := 0)).continuous.comp
      ((continuous_cos.comp (continuous_const.mul continuous_id)).sub continuous_const)
  have hgle : ∀ x, g x ≤ M := by
    intro x; rw [hg, hM]; exact E_le (by linarith [cos_le_one (β * x)])
  have hg0 : g 0 = M := by rw [hg, hM]; simp
  have hβhalf : β * (T / 2) = π := by linarith
  have hghalf : g (T / 2) = 0 := by
    rw [hg]; simp only [hβhalf, cos_pi]
    exact expNegInvGlue.zero_of_nonpos (by linarith)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x in (0 : ℝ)..T, g x := ⟨_, rfl⟩
  have hIpos : 0 < I := by
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
      (f := fun _ => (0 : ℝ)) (g := g) continuousOn_const hgcont.continuousOn
      (fun x _ => by rw [hg]; exact expNegInvGlue.nonneg _)
      ⟨0, ⟨le_refl _, hT.le⟩, by rw [hg0]; exact hMpos⟩
    simpa [hI] using this
  have hIlt : I < M * T := by
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
      (f := g) (g := fun _ => M) hgcont.continuousOn continuousOn_const
      (fun x _ => hgle x)
      ⟨T / 2, ⟨by linarith, by linarith⟩, by rw [hghalf]; exact hMpos⟩
    rw [intervalIntegral.integral_const] at this
    rw [hI]; simpa [mul_comm] using this
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = I / T := ⟨_, rfl⟩
  have hppos : 0 < p := by rw [hp]; positivity
  have hpM : p < M := by rw [hp, div_lt_iff₀ hT]; exact hIlt
  have hpT : p * T = I := by rw [hp]; field_simp
  -- the level u0
  obtain ⟨u0, ⟨hu0pos, hu0lt⟩, hu0⟩ : ∃ u0 ∈ Ioo (0 : ℝ) (1 - c0), expNegInvGlue u0 = p := by
    have := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 - c0 by linarith)
      (expNegInvGlue.contDiff (n := 0)).continuous.continuousOn
    have hmem : p ∈ Ioo (expNegInvGlue 0) (expNegInvGlue (1 - c0)) := by
      rw [expNegInvGlue.zero, ← hM]; exact ⟨hppos, hpM⟩
    exact this hmem
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = c0 + u0 := ⟨_, rfl⟩
  have hc1lo : c0 < c1 := by linarith
  have hc1hi : c1 < 1 := by linarith
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun x => p - expNegInvGlue (cos (β * x) - c0) := ⟨_, rfl⟩
  have hfx : ∀ x, f x = p - expNegInvGlue (cos (β * x) - c0) := by intro x; rw [hf]
  have hfg : ∀ x, f x = p - g x := by intro x; rw [hf, hg]
  -- zeros
  have zero_iff : ∀ x, f x = 0 ↔ cos (β * x) = c1 := by
    intro x
    constructor
    · intro h
      have hE : expNegInvGlue (cos (β * x) - c0) = expNegInvGlue u0 := by
        rw [hu0]; linarith [hfx x]
      have hpos : 0 < cos (β * x) - c0 := by
        by_contra hneg
        rw [expNegInvGlue.zero_of_nonpos (not_lt.mp hneg), hu0] at hE
        linarith
      have := E_strictMonoOn.injOn hpos hu0pos hE
      linarith
    · intro h
      rw [hfx, h, hc1]
      have : c0 + u0 - c0 = u0 := by ring
      rw [this, hu0]; ring
  have neg_imp : ∀ x, f x < 0 → c0 < cos (β * x) := by
    intro x h
    by_contra hneg
    rw [hfx, expNegInvGlue.zero_of_nonpos (by linarith)] at h
    linarith
  have plateau : ∀ y, cos (β * y) < c0 → f =ᶠ[nhds y] fun _ => p := by
    intro y hy
    have hopen : IsOpen {z : ℝ | cos (β * z) < c0} :=
      isOpen_lt (continuous_cos.comp (continuous_const.mul continuous_id)) continuous_const
    filter_upwards [hopen.mem_nhds hy] with z hz
    rw [hfx, expNegInvGlue.zero_of_nonpos (by linarith [show cos (β * z) < c0 from hz])]
    ring
  have hf0 : f 0 = p - M := by rw [hfg, hg0]
  have hfhalf : f (T / 2) = p := by rw [hfg, hghalf]; ring
  refine ⟨f, ?_, ⟨⟨hT, ?_⟩, ?_⟩, ⟨0, ?_⟩, ⟨T / 2, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- smooth
    intro k
    rw [hf]
    exact contDiff_const.sub (expNegInvGlue.contDiff.comp
      ((contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const))
  · -- periodic
    intro x
    rw [hfx, hfx]
    have : β * (x + T) = β * x + 2 * π := by rw [mul_add, hβT]
    rw [this, cos_add_two_pi]
  · -- least
    rintro s ⟨hs, hper⟩
    have h1 := hper 0
    rw [zero_add, hfg, hfg, hg0] at h1
    have h2 : g s = M := by linarith
    rw [hg, hM] at h2
    have hpos : 0 < cos (β * s) - c0 := by
      by_contra hneg
      have h3 : expNegInvGlue (cos (β * s) - c0) = 0 := expNegInvGlue.zero_of_nonpos (not_lt.mp hneg)
      have h4 : expNegInvGlue (cos (β * s) - c0) = expNegInvGlue (1 - c0) := h2
      rw [h3, ← hM] at h4
      linarith
    have h3 := E_strictMonoOn.injOn hpos (show (0 : ℝ) < 1 - c0 by linarith) h2
    have h4 : cos (β * s) = 1 := by linarith
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp h4
    have hsn : s = n * T := by
      have : β * s = β * (n * T) := by rw [← hn]; rw [mul_comm β, mul_assoc, mul_comm T, hβT]
      exact mul_left_cancel₀ hβpos.ne' this
    have hnpos : 0 < n := by
      by_contra hneg
      have : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hneg
      nlinarith
    have : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    show T ≤ s
    nlinarith
  · rw [hf0]; linarith
  · rw [hfhalf]; exact hppos
  · -- integral
    have h1 : (∫ x in (0 : ℝ)..T, f x) = ∫ x in (0 : ℝ)..T, (p - g x) := by
      congr 1; ext x; exact hfg x
    rw [h1, intervalIntegral.integral_sub intervalIntegrable_const
      (hgcont.intervalIntegrable _ _), intervalIntegral.integral_const, ← hI]
    simp only [sub_zero, smul_eq_mul]
    linarith
  · -- one-sided
    intro x hx
    have hcx := neg_imp x hx
    have hplus : cos (β * (x + 1)) < c0 := by
      by_contra hneg
      have := cos_sep hc0nn hcx (not_lt.mp hneg)
      have h2 : β * (x + 1) - β * x = β := by ring
      rw [h2] at this
      linarith
    have hminus : cos (β * (x - 1)) < c0 := by
      by_contra hneg
      have := cos_sep hc0nn hcx (not_lt.mp hneg)
      have h2 : β * (x - 1) - β * x = -β := by ring
      rw [h2, cos_neg] at this
      linarith
    have e1 := plateau _ hplus
    have e2 := plateau _ hminus
    rw [e1.deriv_eq, e2.deriv_eq, e1.eq_of_nhds, e2.eq_of_nhds]
    simp
  · -- not sinusoid
    rintro ⟨c, a, b, ω, h⟩
    have han : AnalyticOnNhd ℝ
        (fun x : ℝ => c + a * Real.cos (ω * x) + b * Real.sin (ω * x) - p) univ := by
      intro x _
      fun_prop
    have hhalf : cos (β * (T / 2)) < c0 := by rw [hβhalf, cos_pi]; linarith
    have hev : (fun x : ℝ => c + a * Real.cos (ω * x) + b * Real.sin (ω * x) - p)
        =ᶠ[nhds (T / 2)] 0 := by
      filter_upwards [plateau _ hhalf] with z hz
      simp only [Pi.zero_apply]
      rw [← h z, hz]; ring
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ (T / 2)) hev (mem_univ (0 : ℝ))
    simp only [Pi.zero_apply] at this
    rw [← h 0, hf0] at this
    linarith
  · -- exactly two zeros
    have hc1m : -1 < c1 := by linarith
    have hapos : 0 < arccos c1 := Real.arccos_pos.mpr hc1hi
    have halt : arccos c1 < π := Real.arccos_lt_pi.mpr hc1m
    have hcosa : cos (arccos c1) = c1 := Real.cos_arccos hc1m.le hc1hi.le
    obtain ⟨x1, hx1⟩ : ∃ x1 : ℝ, x1 = arccos c1 / β := ⟨_, rfl⟩
    have hβx1 : β * x1 = arccos c1 := by rw [hx1]; field_simp
    have hx1pos : 0 < x1 := by rw [hx1]; positivity
    have hx1lt : x1 < T / 2 := by
      have : β * x1 < β * (T / 2) := by rw [hβx1, hβhalf]; exact halt
      exact lt_of_mul_lt_mul_left this hβpos.le
    have hset : {x | x ∈ Set.Ico 0 T ∧ f x = 0} = {x1, T - x1} := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_Ico]
      constructor
      · rintro ⟨⟨h0, hxT⟩, hz⟩
        have hcx := (zero_iff x).mp hz
        have hθ0 : 0 ≤ β * x := by positivity
        have hθ2 : β * x < 2 * π := by rw [← hβT]; exact mul_lt_mul_of_pos_left hxT hβpos
        rcases le_or_gt (β * x) π with hle | hgt
        · left
          have : arccos c1 = β * x := by rw [← hcx]; exact Real.arccos_cos hθ0 hle
          have : β * x = β * x1 := by rw [hβx1, this]
          exact mul_left_cancel₀ hβpos.ne' this
        · right
          have h1 : cos (2 * π - β * x) = c1 := by rw [Real.cos_two_pi_sub, hcx]
          have : arccos c1 = 2 * π - β * x := by
            rw [← h1]; exact Real.arccos_cos (by linarith) (by linarith)
          have : β * x = β * (T - x1) := by rw [mul_sub, hβT, hβx1, this]; ring
          exact mul_left_cancel₀ hβpos.ne' this
      · rintro (h | h)
        · subst h
          refine ⟨⟨hx1pos.le, by linarith⟩, (zero_iff _).mpr ?_⟩
          rw [hβx1, hcosa]
        · subst h
          refine ⟨⟨by linarith, by linarith⟩, (zero_iff _).mpr ?_⟩
          rw [mul_sub, hβT, hβx1, Real.cos_two_pi_sub, hcosa]
    rw [hset]
    exact Set.ncard_pair (by linarith)
  · -- simple zeros
    intro x hz
    have hcx := (zero_iff x).mp hz
    have hupos : 0 < cos (β * x) - c0 := by rw [hcx]; linarith
    obtain ⟨e', he'pos, he'⟩ := E_hasDerivAt hupos
    have hin : HasDerivAt (fun y : ℝ => cos (β * y) - c0) (-sin (β * x) * β) x := by
      simpa using (((hasDerivAt_id x).const_mul β).cos).sub_const c0
    have hc := (he'.comp x hin).const_sub p
    have hd : deriv f x = -(e' * (-sin (β * x) * β)) := by
      rw [hf]; exact hc.deriv
    rw [hd]
    have hsin : sin (β * x) ≠ 0 := by
      intro h0
      have := sin_sq_add_cos_sq (β * x)
      rw [h0, hcx] at this
      nlinarith
    have : e' * (-sin (β * x) * β) ≠ 0 :=
      mul_ne_zero he'pos.ne' (mul_ne_zero (neg_ne_zero.mpr hsin) hβpos.ne')
    exact neg_ne_zero.mpr this

end SteinSol

theorem solution (T : ℝ) (hT : 0 < T) (hNR : ¬ Resonant T) :
    ∃ f : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k f) ∧
      IsLeast {s | 0 < s ∧ Function.Periodic f s} T ∧
      (∃ x, f x < 0) ∧ (∃ x, 0 < f x) ∧ (∫ x in (0 : ℝ)..T, f x)=0 ∧
      OneSided f ∧ ¬ Sinusoid f ∧
      Set.ncard {x | x ∈ Set.Ico 0 T ∧ f x=0}=2 ∧
      ∀ x, f x=0 → deriv f x ≠ 0 :=
  SteinSol.main T hT hNR
