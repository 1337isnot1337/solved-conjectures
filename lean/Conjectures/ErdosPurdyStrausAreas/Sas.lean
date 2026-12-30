import Conjectures.ErdosPurdyStrausAreas.Defs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The triangle theorem of Blaschke and Sas

A compact convex set `K` of the plane in which no triangle has area greater than `T` has area
at most `4π/(3√3) · T`. The proof is Sas's averaging argument: with `x = c + ρ cos θ` and the
point taken on the upper or lower boundary according to the sign of `sin θ`, the triangles at
the angles `θ`, `θ + 2π/3`, `θ + 4π/3` have mean signed area `3√3/(4π)` times the area of `K`.
-/

namespace ErdosPurdyStrausAreas

open MeasureTheory Set Real

private lemma integral_three (Y : ℝ → ℝ) (hY : Function.Periodic Y (2 * π))
    (hi : IntervalIntegrable (fun θ => Y θ * sin θ) volume 0 (2 * π)) (φ : ℝ) :
    IntervalIntegrable (fun θ => Y (θ + φ) * sin (θ + φ)) volume 0 (2 * π) ∧
      ∫ θ in (0)..(2 * π), Y (θ + φ) * sin (θ + φ) = ∫ θ in (0)..(2 * π), Y θ * sin θ := by
  have hp : Function.Periodic (fun θ => Y θ * sin θ) (2 * π) := hY.mul sin_periodic
  have hall : ∀ a b : ℝ, IntervalIntegrable (fun θ => Y θ * sin θ) volume a b := fun a b =>
    hp.intervalIntegrable two_pi_pos.ne' (t := 0) (by simpa using hi) a b
  constructor
  · have := (hall φ (2 * π + φ)).comp_add_right φ
    simpa using this
  · rw [intervalIntegral.integral_comp_add_right (fun θ => Y θ * sin θ)]
    have := hp.intervalIntegral_add_eq φ 0
    simp only [zero_add] at this ⊢
    rwa [add_comm (2 * π)]

/-- **Blaschke's triangle theorem** (the triangle case of Sas's theorem). -/
theorem area_le_of_triangle_le {K : Set Pt} (hK : IsCompact K) (hc : Convex ℝ K) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, triangleArea a b c ≤ T) :
    volume.real K ≤ 4 * π / (3 * √3) * T := by
  have h3 : 0 < √3 := by positivity
  have hrhs : 0 ≤ 4 * π / (3 * √3) * T := mul_nonneg (by positivity) hT0
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa using hrhs
  have hpr : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hprne : (Prod.fst '' K).Nonempty := hne.image _
  obtain ⟨α, hα⟩ := hpr.exists_isLeast hprne
  obtain ⟨β, hβ⟩ := hpr.exists_isGreatest hprne
  have hαβ : α ≤ β := hα.2 hβ.1
  have hfst : ∀ p ∈ K, p.1 ∈ Icc α β := fun p hp =>
    ⟨hα.2 (mem_image_of_mem _ hp), hβ.2 (mem_image_of_mem _ hp)⟩
  rcases hαβ.eq_or_lt with hEq | hlt
  · have : volume K = 0 := by
      refine measure_mono_null (t := ({α} : Set ℝ) ×ˢ (univ : Set ℝ)) (fun p hp => ?_) ?_
      · have := hfst p hp
        rw [← hEq, Icc_self] at this
        exact ⟨this, mem_univ _⟩
      · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
    rw [measureReal_def, this]; simpa using hrhs
  have hpc : Convex ℝ (Prod.fst '' K) := hc.linear_image (LinearMap.fst ℝ ℝ ℝ)
  have hproj : Prod.fst '' K = Icc α β := by
    refine Subset.antisymm ?_ (hpc.ordConnected.out hα.1 hβ.1)
    rintro x ⟨p, hp, rfl⟩
    exact hfst p hp
  set sec : ℝ → Set ℝ := fun x => Prod.mk x ⁻¹' K with hsec
  have secK : ∀ x, IsCompact (sec x) := by
    intro x
    refine (hK.image continuous_snd).of_isClosed_subset
      (hK.isClosed.preimage (by fun_prop)) (fun y hy => ⟨(x, y), hy, rfl⟩)
  have secne : ∀ x ∈ Icc α β, (sec x).Nonempty := by
    intro x hx
    rw [← hproj] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p.2, hp⟩
  have secc : ∀ x, Convex ℝ (sec x) := by
    intro x y hy z hz a b ha hb hab
    have := hc hy hz ha hb hab
    have e : a • (x, y) + b • (x, z) = (x, a • y + b • z) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [← add_mul, hab, one_mul]
      · simp
    rwa [e] at this
  set u : ℝ → ℝ := fun x => sSup (sec x) with hu
  set l : ℝ → ℝ := fun x => sInf (sec x) with hl
  have umem : ∀ x ∈ Icc α β, (x, u x) ∈ K := fun x hx => (secK x).sSup_mem (secne x hx)
  have lmem : ∀ x ∈ Icc α β, (x, l x) ∈ K := fun x hx => (secK x).sInf_mem (secne x hx)
  have secIcc : ∀ x ∈ Icc α β, sec x = Icc (l x) (u x) := by
    intro x hx
    refine Subset.antisymm (fun y hy => ⟨csInf_le (secK x).bddBelow hy,
      le_csSup (secK x).bddAbove hy⟩) ((secc x).ordConnected.out (lmem x hx) (umem x hx))
  have comb : ∀ x y z w a b : ℝ, (x, z) ∈ K → (y, w) ∈ K → 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * z + b * w ∈ sec (a * x + b * y) := by
    intro x y z w a b h1 h2 ha hb hab
    have := hc h1 h2 ha hb hab
    exact this
  have ucc : ConcaveOn ℝ (Icc α β) u := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    exact le_csSup (secK _).bddAbove (comb x y _ _ a b (umem x hx) (umem y hy) ha hb hab)
  have lcv : ConvexOn ℝ (Icc α β) l := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    exact csInf_le (secK _).bddBelow (comb x y _ _ a b (lmem x hx) (lmem y hy) ha hb hab)
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have bdd : ∀ x y, (x, y) ∈ K → ‖y‖ ≤ M := fun x y h => (norm_snd_le (x, y)).trans (hM _ h)
  have integ : ∀ g : ℝ → ℝ, ContinuousOn g (Ioo α β) → (∀ x ∈ Icc α β, (x, g x) ∈ K) →
      IntegrableOn g (Ioo α β) := by
    intro g hg hmem
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      (hg.aestronglyMeasurable measurableSet_Ioo) M ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
      bdd x _ (hmem x (Ioo_subset_Icc_self hx))
  have ui : IntegrableOn u (Ioo α β) := integ u
    (by simpa [interior_Icc] using ucc.continuousOn_interior) umem
  have li : IntegrableOn l (Ioo α β) := integ l
    (by simpa [interior_Icc] using lcv.continuousOn_interior) lmem
  -- the area of `K` is the integral of the lengths of its vertical sections
  have vol : volume.real K = (∫ x in Ioo α β, u x) - ∫ x in Ioo α β, l x := by
    have e : volume K = ∫⁻ x in Icc α β, ENNReal.ofReal (u x - l x) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hK.isClosed.measurableSet,
        ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Icc α β
      · rw [indicator_of_mem hx, ← Real.volume_Icc, ← secIcc x hx]
      · have : Prod.mk x ⁻¹' K = ∅ :=
          eq_empty_of_forall_notMem fun y hy => hx (hfst _ hy)
        rw [indicator_of_notMem hx, this, measure_empty]
    have nn : 0 ≤ᵐ[volume.restrict (Ioo α β)] fun x => u x - l x :=
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx => by
        obtain ⟨y, hy⟩ := secne x (Ioo_subset_Icc_self hx)
        exact sub_nonneg.2
          ((csInf_le (secK x).bddBelow hy).trans (le_csSup (secK x).bddAbove hy))
    rw [measureReal_def, e, setLIntegral_congr Ioo_ae_eq_Icc.symm,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun x => u x - l x) (ui.sub li) nn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae nn), integral_sub ui li]
  set c := (α + β) / 2 with hcdef
  set ρ := (β - α) / 2 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  set X : ℝ → ℝ := fun θ => c + ρ * cos θ with hX
  set Y : ℝ → ℝ := fun θ => if 0 ≤ sin θ then u (X θ) else l (X θ) with hY
  have Xmem : ∀ θ, X θ ∈ Icc α β := by
    intro θ
    have h1 := neg_one_le_cos θ
    have h2 := cos_le_one θ
    constructor <;> simp only [hX, hcdef, hρdef] <;> nlinarith
  have PK : ∀ θ, (X θ, Y θ) ∈ K := by
    intro θ
    simp only [hY]
    split_ifs
    · exact umem _ (Xmem θ)
    · exact lmem _ (Xmem θ)
  have Yper : Function.Periodic Y (2 * π) := by
    intro θ
    simp only [hY, hX, sin_add_two_pi, cos_add_two_pi]
  -- the change of variables on each half of the circle
  have half : ∀ (a : ℝ) (s : Set ℝ), s = Ioo a (a + π) → InjOn X s → X '' s = Ioo α β →
      (∀ g : ℝ → ℝ, IntegrableOn g (Ioo α β) →
        IntegrableOn (fun θ => |(-ρ * sin θ)| * g (X θ)) s ∧
        ∫ x in Ioo α β, g x = ∫ θ in s, |(-ρ * sin θ)| * g (X θ)) := by
    intro a s hs inj im g hg
    have ms : MeasurableSet s := hs ▸ measurableSet_Ioo
    have der : ∀ θ ∈ s, HasDerivWithinAt X (-ρ * sin θ) s θ := by
      intro θ _
      have := ((hasDerivAt_cos θ).const_mul ρ).const_add c
      rw [neg_mul, ← mul_neg]
      exact this.hasDerivWithinAt
    rw [← im] at hg
    have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul ms der inj g).1 hg
    have h2 := integral_image_eq_integral_abs_deriv_smul ms der inj g
    rw [im] at h2
    exact ⟨h1, h2⟩
  have π0 := pi_pos
  have anti : StrictAntiOn X (Icc 0 π) := fun a ha b hb hab => by
    have := strictAntiOn_cos ha hb hab
    simp only [hX]; nlinarith
  have mono : StrictMonoOn X (Icc π (2 * π)) := fun a ha b hb hab => by
    have key : cos (2 * π - a) < cos (2 * π - b) :=
      strictAntiOn_cos ⟨by linarith [hb.2], by linarith [hb.1]⟩
        ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    rw [cos_two_pi_sub, cos_two_pi_sub] at key
    simp only [hX]; nlinarith
  have X0 : X 0 = β := by simp only [hX, cos_zero, hcdef, hρdef]; ring
  have Xπ : X π = α := by simp only [hX, cos_pi, hcdef, hρdef]; ring
  have X2 : X (2 * π) = β := by simp only [hX, cos_two_pi, hcdef, hρdef]; ring
  have Xc : Continuous X := by fun_prop
  have im1 : X '' Ioo 0 π = Ioo α β := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨θ, hθ, rfl⟩
      have h1 := anti (left_mem_Icc.2 π0.le) (Ioo_subset_Icc_self hθ) hθ.1
      have h2 := anti (Ioo_subset_Icc_self hθ) (right_mem_Icc.2 π0.le) hθ.2
      rw [X0] at h1; rw [Xπ] at h2
      exact ⟨h2, h1⟩
    · have := intermediate_value_Ioo' π0.le Xc.continuousOn
      rwa [X0, Xπ] at this
  have im2 : X '' Ioo π (2 * π) = Ioo α β := by
    have le : π ≤ 2 * π := by linarith
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨θ, hθ, rfl⟩
      have h1 := mono (left_mem_Icc.2 le) (Ioo_subset_Icc_self hθ) hθ.1
      have h2 := mono (Ioo_subset_Icc_self hθ) (right_mem_Icc.2 le) hθ.2
      rw [Xπ] at h1; rw [X2] at h2
      exact ⟨h1, h2⟩
    · have := intermediate_value_Ioo le Xc.continuousOn
      rwa [Xπ, X2] at this
  have H1 := half 0 (Ioo 0 π) (by rw [zero_add]) (anti.injOn.mono Ioo_subset_Icc_self) im1 u ui
  have H2 := half π (Ioo π (2 * π)) (by rw [two_mul]) (mono.injOn.mono Ioo_subset_Icc_self)
    im2 l li
  have e1 : EqOn (fun θ => |(-ρ * sin θ)| * u (X θ)) (fun θ => ρ * (Y θ * sin θ))
      (Ioo 0 π) := by
    intro θ hθ
    have hs : 0 < sin θ := sin_pos_of_mem_Ioo hθ
    have : |(-ρ * sin θ)| = ρ * sin θ := by
      rw [neg_mul, abs_neg, abs_of_pos (mul_pos hρ hs)]
    simp only [hY, ite_eq_left hs.le, this]; ring
  have e2 : EqOn (fun θ => |(-ρ * sin θ)| * l (X θ)) (fun θ => -(ρ * (Y θ * sin θ)))
      (Ioo π (2 * π)) := by
    intro θ hθ
    have hs : sin θ < 0 := by
      have : 0 < sin (θ - π) :=
        sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [sin_sub_pi] at this; linarith
    have : |(-ρ * sin θ)| = -(ρ * sin θ) := by
      rw [neg_mul, abs_neg, abs_of_neg (mul_neg_of_pos_of_neg hρ hs)]
    simp only [hY, ite_eq_right (not_le.2 hs), this]; ring
  have toII : ∀ a b : ℝ, a ≤ b → IntegrableOn (fun θ => ρ * (Y θ * sin θ)) (Ioo a b) →
      IntervalIntegrable (fun θ => Y θ * sin θ) volume a b := by
    intro a b hab h
    have := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 h
    refine (this.const_mul ρ⁻¹).congr (fun θ _ => ?_)
    exact inv_mul_cancel_left₀ hρ.ne' _
  have I1 := toII 0 π π0.le (H1.1.congr_fun e1 measurableSet_Ioo)
  have I2 := toII π (2 * π) (by linarith)
    (by
      have := (H2.1.congr_fun e2 measurableSet_Ioo).neg
      refine this.congr_fun (fun θ _ => ?_) measurableSet_Ioo
      simp)
  have I := I1.trans I2
  have total : ρ * ∫ θ in (0)..(2 * π), Y θ * sin θ = volume.real K := by
    rw [vol, H1.2, H2.2, setIntegral_congr_fun measurableSet_Ioo e1,
      setIntegral_congr_fun measurableSet_Ioo e2,
      ← intervalIntegral.integral_add_adjacent_intervals I1 I2, mul_add,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le π0.le,
      intervalIntegral.integral_of_le (by linarith : π ≤ 2 * π),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, integral_neg, sub_neg_eq_add]
  -- the triangles at three equally spaced angles
  set P : ℝ → Pt := fun θ => (X θ, Y θ) with hP
  set φ : ℝ := 2 * π / 3 with hφ
  have hcos : cos φ = -(1 / 2) := by
    rw [hφ, show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have hsin : sin φ = √3 / 2 := by
    rw [hφ, show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have hc2 : cos (2 * φ) = -(1 / 2) := by rw [cos_two_mul, hcos]; norm_num
  have hs2 : sin (2 * φ) = -(√3 / 2) := by rw [sin_two_mul, hsin, hcos]; ring
  have detP : ∀ θ, det2 (P θ) (P (θ + φ)) (P (θ + 2 * φ)) = ρ * √3 *
      (Y θ * sin θ + Y (θ + φ) * sin (θ + φ) + Y (θ + 2 * φ) * sin (θ + 2 * φ)) := by
    intro θ
    simp only [det2, hP, hX, cos_add, sin_add, hcos, hsin, hc2, hs2]
    ring_nf
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have J1 := integral_three Y Yper I φ
  have J2 := integral_three Y Yper I (2 * φ)
  have sum : ∫ θ in (0)..(2 * π), det2 (P θ) (P (θ + φ)) (P (θ + 2 * φ))
      = 3 * √3 * volume.real K := by
    simp only [detP]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (I.add J1.1) J2.1, intervalIntegral.integral_add I J1.1,
      J1.2, J2.2, ← total]
    ring
  have bound : ‖∫ θ in (0)..(2 * π), det2 (P θ) (P (θ + φ)) (P (θ + 2 * φ))‖
      ≤ 2 * T * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    have := hT _ (PK θ) _ (PK (θ + φ)) _ (PK (θ + 2 * φ))
    unfold triangleArea at this
    rw [Real.norm_eq_abs]
    simp only [hP]
    linarith
  rw [sum, sub_zero, abs_of_pos two_pi_pos, Real.norm_eq_abs] at bound
  have := (le_abs_self _).trans bound
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The determinant bound passes from a finite set to its convex hull. -/
lemma abs_det2_le_of_mem_convexHull {S : Set Pt} {M : ℝ}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, |det2 a b c| ≤ M) :
    ∀ a ∈ convexHull ℝ S, ∀ b ∈ convexHull ℝ S, ∀ c ∈ convexHull ℝ S,
      |det2 a b c| ≤ M := by
  have step : ∀ a b : Pt, (∀ c ∈ S, |det2 a b c| ≤ M) →
      ∀ c ∈ convexHull ℝ S, |det2 a b c| ≤ M := by
    intro a b h c hc
    refine (convexHull_min (t := {c | |det2 a b c| ≤ M}) h ?_) hc
    intro x hx y hy s t hs ht hst
    have e : det2 a b (s • x + t • y) = s * det2 a b x + t * det2 a b y := by
      obtain rfl : t = 1 - s := by linarith
      simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    change |det2 a b _| ≤ M
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    calc s * |det2 a b x| + t * |det2 a b y| ≤ s * M + t * M := by
          gcongr
          exacts [hx, hy]
      _ = M := by rw [← add_mul, hst, one_mul]
  have rot : ∀ a b c : Pt, det2 a b c = det2 b c a := fun a b c => by
    simp only [det2]; ring
  intro a ha b hb c hc
  have h1 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ convexHull ℝ S, |det2 a b c| ≤ M :=
    fun a ha b hb => step a b (h a ha b hb)
  have h2 : ∀ a ∈ S, ∀ c ∈ convexHull ℝ S, ∀ b ∈ convexHull ℝ S, |det2 c a b| ≤ M :=
    fun a ha c hc => step c a fun b hb => by rw [rot c a b]; exact h1 a ha b hb c hc
  rw [rot]
  refine step b c (fun x hx => ?_) a ha
  rw [← rot x b c, ← rot c x b]
  exact h2 x hx c hc b hb

/-- Blaschke's theorem for the convex hull of a finite set. -/
theorem area_convexHull_le {S : Finset Pt} {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, triangleArea a b c ≤ T) :
    volume.real (convexHull ℝ (S : Set Pt)) ≤ 4 * π / (3 * √3) * T := by
  refine area_le_of_triangle_le (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _)
    hT0 fun a ha b hb c hc => ?_
  have := abs_det2_le_of_mem_convexHull (S := (S : Set Pt)) (M := 2 * T)
    (fun a ha b hb c hc => by
      have := hT a ha b hb c hc
      unfold triangleArea at this; linarith) a ha b hb c hc
  unfold triangleArea; linarith

end ErdosPurdyStrausAreas
