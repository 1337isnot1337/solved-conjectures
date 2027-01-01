import Conjectures.PartialCubeProfiles.Tail

/-! # The unrestricted profile is not constant in the cube -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- The unrestricted minimiser is not constant in the cube. -/
theorem Mini.not_flat (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {I : ℝ} {h : Eu d → ℝ} (H : Mini p ∞ I h) (c : ℝ) : ¬ ∀ᵐ x, x ∈ Qb d 1 → h x = c := by
  intro hc
  obtain ⟨C, hC, hE, -, -, hpos, -⟩ := mini_potential hd hp H
  have hcp : 0 < c := by
    have hv : volume (Qb d 1) ≠ 0 := by rw [Qb_vol zero_le_one]; simp
    have h1 : ∃ x, (x ∈ Qb d 1 → h x = c) ∧ 0 < h x ∧ x ∈ Qb d 1 := by
      by_contra hcon
      push Not at hcon
      refine hv (measure_mono_null (t := {x | ¬ ((x ∈ Qb d 1 → h x = c) ∧ 0 < h x)}) (fun x hx => fun h' => hcon x h'.1 h'.2 hx) (ae_iff.1 (hc.and hpos)))
    obtain ⟨x, h1, h2, h3⟩ := h1
    rwa [h1 h3] at h2
  set η := ker d 0
  have hη : Smooth η := ker_smooth 0
  have hηc : HasCompactSupport η := ker_supp 0
  have hsub : tsupport η ⊆ Qb d 1 := by
    refine closure_minimal (fun x hx => ?_) (Qb_closed 1)
    have h1 : ‖x‖ < 1 := by by_contra hcon; exact hx (ker_zero_one 0 (not_lt.1 hcon))
    exact fun i => (PiLp.norm_apply_le x i).trans h1.le
  have hl : ∀ x, x ∉ Qb d 1 → lap η x = 0 := fun x hx => by
    have h0 : η =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsub h)
    have h2 : ∀ i : Fin d, pd i (fun _ : Eu d => (0 : ℝ)) = fun _ => 0 := fun i => by funext y; simp [pd]
    rw [lap_congr h0]; simp [lap, h2]
  have h0 : ∫ x, lap η x = 0 := by
    simp only [lap]
    have hi : ∀ i : Fin d, Integrable fun x => pd i (pd i η) x := fun i => by
      simpa using int_cs (pd_smooth (pd_smooth hη i) i).continuous (pd_supp (pd_supp hηc i) i) (continuous_const (y := (1 : ℝ)))
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := ibp (pd_smooth hη i) (pd_supp hηc i) (f := fun _ => 1) contDiff_const i
    simpa [pd] using this
  have h1 := hE η hη hηc
  have e1 : ∫ x, h x * -lap η x = ∫ x, -c * lap η x := by
    refine integral_congr_ae (hc.mono fun x hx => ?_)
    by_cases hq : x ∈ Qb d 1
    · beta_reduce; rw [hx hq]; ring
    · beta_reduce; rw [hl x hq]; ring
  have e2 : ∫ x in Qb d 1, src h x * η x = c * Real.exp (-(ks d * c ^ 2)) := by
    have a1 : ∫ x in Qb d 1, src h x * η x = ∫ x in Qb d 1, c * Real.exp (-(ks d * c ^ 2)) * η x := by
      refine setIntegral_congr_ae (Qb_closed 1).measurableSet (hc.mono fun x hx hq => ?_)
      rw [src, hx hq]
    rw [a1, integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hsub h), ker_int, mul_one]
  rw [e1, integral_const_mul, h0, mul_zero, e2] at h1
  have : 0 < C * (c * Real.exp (-(ks d * c ^ 2))) := by positivity
  linarith

/-- The dilated optimal profile is the unrestricted minimiser. -/
lemma Hpb_mini (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Mini p ∞ ((rho d p ∞ ^ (d - 2))⁻¹) fun x => Hpb d p ∞ (rho d p ∞ • x) := by
  have hρ := (rho_spec hd hp hp1 ENNReal.zero_lt_top).1
  have et : (∞ : ℝ≥0∞) / ENNReal.ofReal (rho d p ∞ ^ d) = ∞ := ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
  have h1 := (Hpb_spec hd hp hp1 ENNReal.zero_lt_top).cvr hd hρ
  rw [et, mul_one] at h1
  refine ⟨h1, fun a h' hc => ?_⟩
  have h2 := rho_energy hd hp hp1 ENNReal.zero_lt_top (Cvr.fsb hd hρ (b := ∞) (by rw [et]; exact hc))
  rw [inv_le_iff_one_le_mul₀' (pow_pos hρ _)]; exact h2

/-- **The unrestricted profile is not constant in its cube.** -/
theorem Hpb_not_flat (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (c : ℝ) : ¬ ∀ᵐ x, x ∈ Qb d (rho d p ∞) → Hpb d p ∞ x = c := fun h => by
  have hρ := (rho_spec hd hp hp1 ENNReal.zero_lt_top).1
  refine (Hpb_mini hd hp hp1).not_flat hd hp c ((ae_dil hρ h).mono fun x hx hq => hx fun i => ?_)
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ]
  exact mul_le_of_le_one_right hρ.le (hq i)

end PartialCubeProfiles
