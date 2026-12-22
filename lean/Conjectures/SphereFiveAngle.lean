import Conjectures.SphereFiveNear
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Two steps on the sphere depend on one angle

The average of an invariant function over one step after another is an average over circles.
Its density depends continuously on the forbidden distance.
-/

open MeasureTheory Set Topology Filter
open scoped Quaternion Real

namespace SphereFive

/-- Invariance of a function under nonzero complex factors on the right. -/
def InvF (c : ℍ[ℝ] → ℝ) : Prop := ∀ (g : ℍ[ℝ]) (z : ℂ), z ≠ 0 → c (g*z) = c g

theorem InvF.neg {c : ℍ[ℝ] → ℝ} (hc : InvF c) (g : ℍ[ℝ]) : c (-g) = c g := by
  have h := hc g (-1) (by norm_num)
  rw [← h]; congr 1; ext <;> simp

/-- The standard point at a given height. -/
noncomputable def Pt (y : ℝ) : ℍ[ℝ] := ⟨√(1-y), 0, √y, 0⟩

theorem R_pi (x : ℝ) : ((R (x+π) : ℂ) : ℍ[ℝ]) = -(R x : ℍ[ℝ]) := by
  ext <;> simp [R, Real.cos_add_pi, Real.sin_add_pi]

theorem continuous_R : Continuous fun x : ℝ => ((R x : ℂ) : ℍ[ℝ]) := by
  have h : Continuous R := by
    have : R = fun x : ℝ => Complex.exp (x*Complex.I) := funext R_eq
    rw [this]; fun_prop
  exact continuous_coeC.comp h

theorem polar (w : ℍ[ℝ]) (hw : w ≠ 0) :
    ∃ (β : ℝ) (z : ℂ), z ≠ 0 ∧ w = R β*Pt (N₂ w/(N₁ w+N₂ w))*z := by
  have hn : 0 < N₁ w+N₂ w := by rw [N_add]; exact pow_pos (norm_pos_iff.mpr hw) 2
  have n1 : 0 ≤ N₁ w := by unfold N₁; positivity
  have n2 : 0 ≤ N₂ w := by unfold N₂; positivity
  let a : ℂ := ⟨w.re, w.imI⟩
  let b : ℂ := ⟨w.imJ, w.imK⟩
  let r := √(N₁ w+N₂ w)
  have hr : 0 < r := Real.sqrt_pos.mpr hn
  have ha : ‖a‖ = r*√(1-N₂ w/(N₁ w+N₂ w)) := by
    rw [← Real.sqrt_mul hn.le, show (N₁ w+N₂ w)*(1-N₂ w/(N₁ w+N₂ w)) = N₁ w by field_simp; ring,
      Complex.norm_def, Complex.normSq_apply]
    congr 1; simp only [N₁, a]; ring
  have hb : ‖b‖ = r*√(N₂ w/(N₁ w+N₂ w)) := by
    rw [← Real.sqrt_mul hn.le, show (N₁ w+N₂ w)*(N₂ w/(N₁ w+N₂ w)) = N₂ w by field_simp,
      Complex.norm_def, Complex.normSq_apply]
    congr 1; simp only [N₂, b]; ring
  refine ⟨(a.arg+b.arg)/2, r*R ((a.arg-b.arg)/2),
    mul_ne_zero (by exact_mod_cast hr.ne') (R_ne _), ?_⟩
  have e1 : a.arg = (a.arg+b.arg)/2+(a.arg-b.arg)/2 := by ring
  have e2 : b.arg = (a.arg+b.arg)/2-(a.arg-b.arg)/2 := by ring
  have h1 : w.re = ‖a‖*Real.cos a.arg := (Complex.norm_mul_cos_arg a).symm
  have h2 : w.imI = ‖a‖*Real.sin a.arg := (Complex.norm_mul_sin_arg a).symm
  have h3 : w.imJ = ‖b‖*Real.cos b.arg := (Complex.norm_mul_cos_arg b).symm
  have h4 : w.imK = ‖b‖*Real.sin b.arg := (Complex.norm_mul_sin_arg b).symm
  rw [ha] at h1 h2
  rw [hb] at h3 h4
  rw [e1] at h1 h2
  rw [e2] at h3 h4
  rw [Real.cos_add] at h1
  rw [Real.sin_add] at h2
  rw [Real.cos_sub] at h3
  rw [Real.sin_sub] at h4
  ext
  · rw [h1]; simp [R, Pt]; ring
  · rw [h2]; simp [R, Pt]; ring
  · rw [h3]; simp [R, Pt]; ring
  · rw [h4]; simp [R, Pt]; ring

theorem avg_shift {c : ℍ[ℝ] → ℝ} (hc : InvF c) (h : ℍ[ℝ]) {w : ℍ[ℝ]} (hw : w ≠ 0) :
    ∫ α in (0:ℝ)..π, c (h*R α*w) = ∫ α in (0:ℝ)..π, c (h*R α*Pt (N₂ w/(N₁ w+N₂ w))) := by
  obtain ⟨β, z, hz, e⟩ := polar w hw
  set P := Pt (N₂ w/(N₁ w+N₂ w))
  have hp : Function.Periodic (fun α => c (h*R α*P)) π := by
    intro α
    simp only
    rw [R_pi, mul_neg, neg_mul, hc.neg]
  have h1 := hp.intervalIntegral_add_eq β 0
  rw [zero_add, add_comm β π, ← zero_add β, ← add_assoc, add_zero] at h1
  rw [← h1]
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := π)
    (fun α => c (h*R α*P)) β
  rw [show (0:ℝ)+β = β by ring] at h2
  rw [show (0:ℝ)+β = β by ring, ← h2]
  refine intervalIntegral.integral_congr fun α _ => ?_
  rw [e, R_add, Quaternion.coeComplex_mul, ← hc (h*(R α*R β)*P) z hz]
  simp only [mul_assoc]

/-- The largest squared sine reached in two steps. -/
noncomputable def lam (m : ℝ) : ℝ := 4*m^2/(1+m^2)^2

theorem two_step_ratio (m s : ℝ) :
    N₂ (B m*R s*B m)/(N₁ (B m*R s*B m)+N₂ (B m*R s*B m)) = lam m*Real.cos s^2 := by
  have h := Real.sin_sq_add_cos_sq s
  have h0 : (1+m^2)^2 ≠ 0 := by positivity
  have h2 : N₂ (B m*R s*B m) = 4*m^2*Real.cos s^2 := by
    simp [N₂, B, R]; ring
  have h1 : N₁ (B m*R s*B m) = (1+m^2)^2-4*m^2*Real.cos s^2 := by
    simp [N₁, B, R]; linear_combination (1+m^2)^2*h
  rw [h1, h2, lam, show (1+m^2)^2-4*m^2*Real.cos s^2+4*m^2*Real.cos s^2 = (1+m^2)^2 by ring]
  field_simp

theorem lam_pos {m : ℝ} (hm : 0 < m) : 0 < lam m := by unfold lam; positivity

theorem continuous_lam : Continuous lam := by
  unfold lam
  exact (by fun_prop : Continuous fun m : ℝ => 4*m^2).div₀ (by fun_prop) fun m => by positivity

/-- The density of `l * cos s ^ 2` for an angle `s` in a quarter circle. -/
noncomputable def arc (l : ℝ) : ℝ → ℝ := (Ioo 0 l).indicator fun y => (2*√(y*(l-y)))⁻¹

theorem arc_nonneg (l y : ℝ) : 0 ≤ arc l y := indicator_nonneg (fun _ _ => by positivity) _

theorem arc_image {l : ℝ} (hl : 0 < l) :
    (fun s => l*Real.cos s^2) '' Ioo 0 (π/2) = Ioo 0 l := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    have c0 : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have s0 : 0 < Real.sin s := Real.sin_pos_of_mem_Ioo ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩
    refine ⟨by positivity, ?_⟩
    have : Real.cos s^2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq s, pow_pos s0 2]
    simp only; nlinarith
  · rintro ⟨h1, h2⟩
    have a0 : 0 < y/l := div_pos h1 hl
    have a1 : y/l < 1 := (div_lt_one hl).mpr h2
    have b0 : 0 < √(y/l) := Real.sqrt_pos.mpr a0
    have b1 : √(y/l) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using a1
    refine ⟨Real.arccos √(y/l), ⟨Real.arccos_pos.mpr b1, ?_⟩, ?_⟩
    · exact Real.arccos_lt_pi_div_two.mpr b0
    · simp only
      rw [Real.cos_arccos (by linarith) b1.le, Real.sq_sqrt a0.le]; field_simp

theorem arc_integral {l : ℝ} (hl : 0 < l) (H : ℝ → ℝ) :
    ∫ s in Ioo 0 (π/2), H (l*Real.cos s^2) = ∫ y, H y*arc l y := by
  have hd (s : ℝ) (_ : s ∈ Ioo 0 (π/2)) :
      HasDerivWithinAt (fun s => l*Real.cos s^2) (l*(2*Real.cos s*(-Real.sin s)))
        (Ioo 0 (π/2)) s := by
    have h := ((Real.hasDerivAt_cos s).pow 2).const_mul l
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp
  have hinj : InjOn (fun s => l*Real.cos s^2) (Ioo 0 (π/2)) := by
    intro s hs t ht h
    have c0 : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have c1 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have h2 : Real.cos s = Real.cos t :=
      (pow_left_inj₀ c0.le c1.le two_ne_zero).mp (mul_left_cancel₀ hl.ne' h)
    exact Real.injOn_cos ⟨hs.1.le, by linarith [hs.2, Real.pi_pos]⟩
      ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩ h2
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj
    (fun y => H y*(2*√(y*(l-y)))⁻¹)
  rw [arc_image hl] at h
  have e : ∫ y, H y*arc l y = ∫ y in Ioo 0 l, H y*(2*√(y*(l-y)))⁻¹ := by
    rw [← integral_indicator measurableSet_Ioo]
    congr 1; ext y; by_cases hy : y ∈ Ioo 0 l <;> simp [arc, hy]
  rw [e, h]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have c0 : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  have s0 : 0 < Real.sin s := Real.sin_pos_of_mem_Ioo ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩
  have p : 0 < l*Real.cos s*Real.sin s := by positivity
  have e1 : l*Real.cos s^2*(l-l*Real.cos s^2) = (l*Real.cos s*Real.sin s)^2 := by
    linear_combination -(l^2*Real.cos s^2)*Real.sin_sq_add_cos_sq s
  have e2 : |l*(2*Real.cos s*(-Real.sin s))| = 2*(l*Real.cos s*Real.sin s) := by
    rw [show l*(2*Real.cos s*(-Real.sin s)) = -(2*(l*Real.cos s*Real.sin s)) by ring, abs_neg,
      abs_of_pos (by positivity)]
  simp only [smul_eq_mul]
  rw [e1, Real.sqrt_sq p.le, e2]
  field_simp

theorem arc_mass {l : ℝ} (hl : 0 < l) : ∫ y, arc l y = π/2 := by
  have h := arc_integral hl fun _ => 1
  simp only [one_mul] at h
  rw [← h]; simp [show (0:ℝ) ≤ π/2 by positivity]

theorem arc_integrable {l : ℝ} (hl : 0 < l) : Integrable (arc l) := by
  by_contra h
  have := arc_mass hl
  rw [integral_undef h] at this
  linarith [Real.pi_pos]

theorem arc_tendsto {l : ℝ} (hl : 0 < l) :
    Tendsto (fun l' => ∫ y, |arc l' y-arc l y|) (𝓝 l) (𝓝 0) := by
  have h1 : Tendsto (fun l' => ∫ y, min (arc l' y) (arc l y)) (𝓝 l) (𝓝 (∫ y, arc l y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (arc l) ?_ ?_ (arc_integrable hl) ?_
    · filter_upwards [lt_mem_nhds hl] with l' h'
      exact ((arc_integrable h').aestronglyMeasurable.inf (arc_integrable hl).aestronglyMeasurable)
    · refine Eventually.of_forall fun l' => Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (le_min (arc_nonneg _ _) (arc_nonneg _ _))]
      exact min_le_right _ _
    · have : ∀ᵐ y : ℝ, y ≠ l := by simp [ae_iff]
      filter_upwards [this] with y hy
      by_cases h : y ∈ Ioo 0 l
      · have h2 : Tendsto (fun l' => arc l' y) (𝓝 l) (𝓝 (arc l y)) := by
          have h3 : ContinuousAt (fun l' => (2*√(y*(l'-y)))⁻¹) l := by
            have p : 0 < √(y*(l-y)) := Real.sqrt_pos.mpr (mul_pos h.1 (by linarith [h.2]))
            exact ContinuousAt.inv₀ (by fun_prop) (by positivity)
          have h4 : arc l y = (2*√(y*(l-y)))⁻¹ := by simp [arc, h]
          rw [h4]
          refine h3.tendsto.congr' ?_
          filter_upwards [lt_mem_nhds h.2] with l' h'
          simp [arc, show y ∈ Ioo 0 l' from ⟨h.1, h'⟩]
        simpa using h2.min (tendsto_const_nhds (x := arc l y))
      · have h4 : arc l y = 0 := by simp [arc, h]
        simp only [h4]
        refine tendsto_const_nhds.congr fun l' => ?_
        exact (min_eq_right (arc_nonneg _ _)).symm
  have h2 : Tendsto (fun l' => π/2+π/2-2*∫ y, min (arc l' y) (arc l y)) (𝓝 l)
      (𝓝 (π/2+π/2-2*(∫ y, arc l y))) := tendsto_const_nhds.sub (h1.const_mul 2)
  rw [arc_mass hl, show π/2+π/2-2*(π/2) = 0 by ring] at h2
  refine h2.congr' ?_
  filter_upwards [lt_mem_nhds hl] with l' h'
  have i1 := arc_integrable h'
  have i2 := arc_integrable hl
  have e (y : ℝ) : |arc l' y-arc l y| = arc l' y+arc l y-2*min (arc l' y) (arc l y) := by
    rcases le_total (arc l' y) (arc l y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  simp only [e]
  have i3 : Integrable fun y => min (arc l' y) (arc l y) := i1.inf i2
  have i4 : Integrable fun y => arc l' y+arc l y := i1.add i2
  rw [integral_sub i4 (i3.const_mul 2), integral_add i1 i2, arc_mass h', arc_mass hl,
    integral_const_mul]

theorem cos_double (G : ℝ → ℝ) (hG : IntervalIntegrable (fun s => G (Real.cos s^2)) volume 0 π) :
    ∫ s in (0:ℝ)..π, G (Real.cos s^2) = 2*∫ s in Ioo 0 (π/2), G (Real.cos s^2) := by
  have p := Real.pi_pos
  have m : π/2 ∈ uIcc 0 π := by rw [uIcc_of_le p.le]; constructor <;> linarith
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hG.mono_set (uIcc_subset_uIcc_left m)) (hG.mono_set (uIcc_subset_uIcc_right m))
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2)
    (fun s => G (Real.cos s^2)) π
  simp only [Real.cos_pi_sub, neg_sq] at h2
  rw [show π-π/2 = π/2 by ring, sub_zero] at h2
  rw [← h1, ← h2, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  ring

/-- Changing the forbidden distance changes two-step averages by little, uniformly over all
bounded invariant functions. -/
theorem two_step_change {c : ℍ[ℝ] → ℝ} (hc : InvF c) (hm : Measurable c) (hb : ∀ x, |c x| ≤ 1)
    (h : ℍ[ℝ]) {m m' : ℝ} (m0 : 0 < m) (m1 : 0 < m') :
    |(∫ s in (0:ℝ)..π, ∫ α in (0:ℝ)..π, c (h*R α*(B m'*R s*B m')))
      -∫ s in (0:ℝ)..π, ∫ α in (0:ℝ)..π, c (h*R α*(B m*R s*B m))|
      ≤ 2*π*∫ y, |arc (lam m') y-arc (lam m) y| := by
  have p := Real.pi_pos
  let H : ℝ → ℝ := fun y => ∫ α in (0:ℝ)..π, c (h*R α*Pt y)
  have w0 (m s : ℝ) : B m*R s*B m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (B_ne m) (coe_ne (R_ne s))) (B_ne m)
  have cPt : Continuous Pt := by
    have : Pt = fun y : ℝ => ((√(1-y) : ℝ) : ℍ[ℝ])+(√y) • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by
      funext y; ext <;> simp [Pt]
    rw [this]
    exact (Quaternion.continuous_coe.comp (by fun_prop)).add
      ((by fun_prop : Continuous fun y : ℝ => √y).smul continuous_const)
  have Hm : Measurable H := by
    have h1 : Continuous fun x : ℝ × ℝ => h*R x.2*Pt x.1 :=
      (continuous_const.mul (continuous_R.comp continuous_snd)).mul (cPt.comp continuous_fst)
    have h2 : StronglyMeasurable (Function.uncurry fun (y : ℝ) (α : ℝ) => c (h*R α*Pt y)) :=
      (hm.comp h1.measurable).stronglyMeasurable
    have h3 := h2.integral_prod_right (ν := volume.restrict (Ioc 0 π))
    simp only [H, intervalIntegral.integral_of_le p.le]
    exact h3.measurable
  have Hb (y : ℝ) : |H y| ≤ π := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := 1)
      (f := fun α => c (h*R α*Pt y)) fun α _ => hb _
    simpa [abs_of_pos p] using h1
  have key {m : ℝ} (m0 : 0 < m) : ∫ s in (0:ℝ)..π, ∫ α in (0:ℝ)..π, c (h*R α*(B m*R s*B m)) =
      2*∫ y, H y*arc (lam m) y := by
    have e1 : ∫ s in (0:ℝ)..π, ∫ α in (0:ℝ)..π, c (h*R α*(B m*R s*B m)) =
        ∫ s in (0:ℝ)..π, H (lam m*Real.cos s^2) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [H]
      rw [avg_shift hc h (w0 m s), two_step_ratio]
    rw [e1, cos_double fun y => H (lam m*y), arc_integral (lam_pos m0)]
    refine intervalIntegrable_const (c := π) |>.mono_fun ?_ (Eventually.of_forall fun s => ?_)
    · exact (Hm.comp (by fun_prop : Measurable fun s => lam m*Real.cos s^2)).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_of_pos p]; exact Hb _
  rw [key m1, key m0, ← mul_sub]
  have i1 := arc_integrable (lam_pos m1)
  have i0 := arc_integrable (lam_pos m0)
  have bi {k : ℝ → ℝ} (hk : Integrable k) : Integrable fun y => H y*k y :=
    hk.bdd_mul Hm.aestronglyMeasurable (Eventually.of_forall Hb)
  rw [← integral_sub (bi i1) (bi i0), abs_mul, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((i1.sub i0).abs.const_mul π)
    (Eventually.of_forall fun y => ?_)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (Hb y) (abs_nonneg _)

end SphereFive
