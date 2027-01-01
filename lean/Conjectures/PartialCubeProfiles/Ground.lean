import Conjectures.PartialCubeProfiles.Gap
import Conjectures.PartialCubeProfiles.Ident
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Uniqueness of the ground state in a box -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The open box with half side `L`. -/
def bxD (d : ℕ) (L : ℝ) : Set (Eu d) := {x | ∀ i, |x i| < L}

lemma bxD_open (L : ℝ) : IsOpen (bxD d L) := by
  rw [bxD, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

lemma bxD_convex (L : ℝ) : Convex ℝ (bxD d L) := by
  intro x hx y hy a b ha hb hab i
  have h1 := abs_lt.1 (hx i); have h2 := abs_lt.1 (hy i)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [abs_lt]
  have e : b = 1 - a := by linarith
  subst e
  rcases eq_or_lt_of_le ha with h | h
  · subst h; constructor <;> linarith
  · constructor <;> nlinarith

lemma bxD_mono {L L' : ℝ} (h : L ≤ L') : bxD d L ⊆ bxD d L' := fun _ hx i => (hx i).trans_le h

lemma bxD_ball {L : ℝ} (hL : 0 ≤ L) : bxD d L ⊆ Metric.ball 0 (d * L + 1) := fun x hx => by
  rw [mem_ball_zero_iff]
  exact (norm_le_of_coord hL fun i => (hx i).le).trans_lt (by linarith)

lemma fderiv_zero {f : Eu d → ℝ} {x : Eu d} (h : ∀ i, pd i f x = 0) : fderiv ℝ f x = 0 := by
  ext v; rw [fderiv_eq_inner, show grad f x = 0 by ext i; exact h i, inner_zero_left]; rfl

/-- A function without weak gradient in a box is constant in smaller boxes. -/
lemma const_on_box {L L' : ℝ} (hL' : 0 < L') (hLL : L' < L) {w : Eu d → ℝ} (hw : IntegrableOn w (bxD d L))
    (h0 : ∀ (i : Fin d) (θ : Eu d → ℝ), Smooth θ → HasCompactSupport θ → tsupport θ ⊆ bxD d L → ∫ x, w x * pd i θ x = 0) :
    ∃ c, ∀ᵐ x, x ∈ bxD d L' → w x = c := by
  set v := indicator (bxD d L) w with hv
  have hvi : Integrable v := (integrable_indicator_iff (bxD_open L).measurableSet).2 hw
  have hvl := hvi.locallyIntegrable
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (sub_pos.2 hLL)
  have key : ∀ n ≥ n₀, ∀ x ∈ bxD d L', mol n volume v x = mol n volume v 0 := fun n hn x hx => by
    have hn1 : 1 / ((n : ℝ) + 1) < L - L' := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      linarith)) hn₀
    refine (bxD_open L').is_const_of_fderiv_eq_zero (𝕜 := ℝ) (bxD_convex L').isPreconnected
      ((mol_smooth n hvl).differentiable (by simp)).differentiableOn (fun y hy => ?_) hx fun i => by simpa using hL'
    refine fderiv_zero fun i => ?_
    have hsub : tsupport (fun z => ker d n (y - z)) ⊆ bxD d L := by
      refine (closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall : _ ⊆ Metric.closedBall y (1 / ((n : ℝ) + 1))).trans fun z hz i => ?_
      · rw [mem_closedBall_iff_norm]
        by_contra hcon
        push Not at hcon
        rw [norm_sub_rev] at hcon
        exact hz (ker_zero n hcon.le)
      · rw [mem_closedBall_iff_norm] at hz
        have h1 := (coord_le_norm (z - y) i).trans hz
        rw [PiLp.sub_apply] at h1
        have h2 := abs_le.1 h1; have h3 := abs_lt.1 (hy i)
        rw [abs_lt]; constructor <;> linarith
    rw [mol_pd_ker n hvl, neg_eq_zero, ← h0 i _ (ker_sub_smooth n y) (ker_sub_supp n y) hsub]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ bxD d L
    · simp only [hv, indicator_of_mem hz]
    · beta_reduce
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (hsub (tsupport_pd _ i h)), mul_zero, mul_zero]
  refine ⟨limUnder atTop fun n => mol n volume v 0, ?_⟩
  filter_upwards [mol_ae hvl] with x hx hxL
  rw [hv, indicator_of_mem (bxD_mono hLL.le hxL)] at hx
  refine (Tendsto.limUnder_eq (hx.congr' ?_)).symm
  filter_upwards [eventually_ge_atTop n₀] with n hn using key n hn x hxL

lemma pd_congr {f g : Eu d → ℝ} {x : Eu d} (h : f =ᶠ[𝓝 x] g) (i : Fin d) : pd i f x = pd i g x := by
  simp only [pd, h.fderiv_eq]

/-- The test belonging to a logarithm. -/
lemma tst_log {φ f : Eu d → ℝ} {x : Eu d} {η : ℝ} (hf : Smooth f) (hx : 0 < f x + η)
    (h : φ =ᶠ[𝓝 x] fun y => Real.log (f y + η)) :
    (∀ i, pd i φ x = pd i f x / (f x + η)) ∧ tst φ x = -lap f x / (f x + η) := by
  have hev : ∀ᶠ y in 𝓝 x, 0 < f y + η := (hf.continuous.add continuous_const).continuousAt.eventually_const_lt hx
  have h1 : ∀ y, 0 < f y + η → ∀ i, pd i (fun y => Real.log (f y + η)) y = (f y + η)⁻¹ * pd i f y := fun y hy i => by
    have hg : HasDerivAt (fun t : ℝ => Real.log (t + η)) (f y + η)⁻¹ (f y) := by
      simpa using ((hasDerivAt_id (f y)).add_const η).log hy.ne'
    exact pd_comp (hf.diff y) hg i
  have h2 : ∀ i, pd i φ =ᶠ[𝓝 x] fun y => (f y + η)⁻¹ * pd i f y := fun i => by
    filter_upwards [h.eventuallyEq_nhds, hev] with y a b
    rw [pd_congr a, h1 y b]
  have h3 : ∀ i, pd i (pd i φ) x = (f x + η)⁻¹ * pd i (pd i f) x - ((f x + η)⁻¹ * pd i f x) ^ 2 := fun i => by
    have hg : HasDerivAt (fun t : ℝ => (t + η)⁻¹) (-((f x + η) ^ 2)⁻¹) (f x) :=
      (((hasDerivAt_id (f x)).add_const η).inv hx.ne').congr_deriv (by simp [neg_div])
    have hdi : DifferentiableAt ℝ (fun y => (f y + η)⁻¹) x := ((hf.diff x).add_const η).inv hx.ne'
    rw [pd_congr (h2 i), pd_mul hdi ((pd_smooth hf i).diff x), pd_comp (hf.diff x) hg]
    rw [mul_pow, inv_pow]; ring
  refine ⟨fun i => by rw [(h2 i).eq_of_nhds]; ring, ?_⟩
  simp only [tst, lap, gsq, h3, fun i => (h2 i).eq_of_nhds, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- A smooth function that is the identity on `[0, ∞)` and at least `-η/2`. -/
noncomputable def pt (η t : ℝ) : ℝ := t * Real.smoothTransition (1 + 2 / η * t)

lemma pt_smooth (η : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pt η) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

lemma pt_eq {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) : pt η t = t := by
  rw [pt, Real.smoothTransition.one_of_one_le, mul_one]
  have : 0 ≤ 2 / η * t := by positivity
  linarith

lemma pt_ge {η : ℝ} (hη : 0 < η) (t : ℝ) : 0 < pt η t + η := by
  rcases le_or_gt 0 t with h | h
  · rw [pt_eq hη h]; positivity
  have h1 := Real.smoothTransition.nonneg (1 + 2 / η * t)
  have h2 := Real.smoothTransition.le_one (1 + 2 / η * t)
  rcases le_or_gt (1 + 2 / η * t) 0 with h3 | h3
  · rw [pt, Real.smoothTransition.zero_of_nonpos h3]; simpa using hη
  · have h4 : -(η / 2) < t := by
      have : 0 < (1 + 2 / η * t) * (η / 2) := by positivity
      have e : (1 + 2 / η * t) * (η / 2) = η / 2 + t := by field_simp
      linarith
    rw [pt]; nlinarith

/-- Quotients of tests supported where the denominator is positive. -/
lemma div_smooth {θ f : Eu d → ℝ} (hθ : Smooth θ) (hf : Smooth f) (h : ∀ x ∈ tsupport θ, 0 < f x) :
    Smooth fun x => θ x / f x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport θ
  · exact hθ.contDiffAt.div hf.contDiffAt (h x hx).ne'
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    rw [hy]; simp

lemma div_tsupp (θ f : Eu d → ℝ) : tsupport (fun x => θ x / f x) ⊆ tsupport θ :=
  closure_mono fun x hx h => hx (by simp only [h, zero_div])

/-- **Uniqueness of the ground state.** If `κ f = -Δf` in a box, `f > 0` there, and the energy of `h` is at most
`∫ κ h²`, where `h` vanishes off the box, then `h` is a multiple of `f` in the box. -/
theorem ground {L : ℝ} (hL : 0 < L) {f κ : Eu d → ℝ} (hf : Smooth f) (hpos : ∀ x ∈ bxD d L, 0 < f x)
    (hκc : Continuous κ) (hκ : ∀ x ∈ bxD d L, κ x * f x = -lap f x) {h : Eu d → ℝ} {G : Eu d → Eu d}
    (hm : AEStronglyMeasurable h volume) (hh : ∀ R, IntegrableOn (fun x => h x ^ 2) (Metric.ball 0 R))
    (hl : LocallyIntegrable h) (hG : MemLp G 2 volume) (hw : WG h G) (h0 : ∀ᵐ x, x ∉ bxD d L → h x = 0)
    (hE : ∫ x, ‖G x‖ ^ 2 ≤ ∫ x, κ x * h x ^ 2) : ∃ c : ℝ, ∀ᵐ x, x ∈ bxD d L → h x = c * f x := by
  have hDm := (bxD_open (d := d) L).measurableSet
  set R := d * L + 1 with hR
  have hRpos : 0 < R := by positivity
  -- the tests
  let η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hη : ∀ n, 0 < η n := fun n => by positivity
  have hηl : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ : ℕ → Eu d → ℝ := fun n x => chiL R x * Real.log (pt (η n) (f x) + η n)
  have hφs : ∀ n, Smooth (φ n) := fun n => (chiL_smooth R).mul
    ((((pt_smooth (η n)).comp hf).add contDiff_const).log fun x => (pt_ge (hη n) _).ne')
  have hφc : ∀ n, HasCompactSupport (φ n) := fun n => (chiL_supp hRpos).mul_right
  have hφe : ∀ n, ∀ x ∈ bxD d L, φ n =ᶠ[𝓝 x] fun y => Real.log (f y + η n) := fun n x hx => by
    filter_upwards [(bxD_open L).mem_nhds hx] with y hy
    simp only [φ]
    rw [chiL_one hRpos (mem_ball_zero_iff.1 (bxD_ball hL.le hy)).le, one_mul, pt_eq (hη n) (hpos y hy).le]
  have hφ1 : ∀ n, ∀ x ∈ bxD d L, (∀ i, pd i (φ n) x = pd i f x / (f x + η n)) ∧ tst (φ n) x = -lap f x / (f x + η n) :=
    fun n x hx => tst_log hf (by linarith [hpos x hx, hη n]) (hφe n x hx)
  have hκi : Integrable fun x => κ x * h x ^ 2 := by
    have h1 : Integrable fun x => chiL R x * κ x * h x ^ 2 := by
      have := (locInt_of_balls hh).integrable_smul_left_of_hasCompactSupport
        ((chiL_smooth R).continuous.mul hκc) (chiL_supp hRpos).mul_right
      simpa only [smul_eq_mul, Pi.mul_apply] using this
    refine h1.congr ?_
    filter_upwards [h0] with x hx
    by_cases hxD : x ∈ bxD d L
    · rw [chiL_one hRpos (mem_ball_zero_iff.1 (bxD_ball hL.le hxD)).le, one_mul]
    · rw [hx hxD]; ring
  have ht : ∀ n, ∫ x, tst (φ n) x * h x ^ 2 = ∫ x, κ x * h x ^ 2 * (f x / (f x + η n)) * indicator (bxD d L) 1 x := fun n => by
    refine integral_congr_ae ?_
    filter_upwards [h0] with x hx
    by_cases hxD : x ∈ bxD d L
    · rw [(hφ1 n x hxD).2, ← hκ x hxD, indicator_of_mem hxD, Pi.one_apply]; ring
    · rw [hx hxD, indicator_of_notMem hxD]; ring
  have hlim : Tendsto (fun n => ∫ x, tst (φ n) x * h x ^ 2) atTop (𝓝 (∫ x, κ x * h x ^ 2)) := by
    simp only [ht]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖κ x * h x ^ 2‖) (fun n => ?_) hκi.norm (fun n => ?_) ?_
    · refine (hκi.aestronglyMeasurable.mul ?_).mul (aestronglyMeasurable_one.indicator hDm)
      exact ((hf.continuous.measurable).div (hf.continuous.measurable.add_const _)).aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      by_cases hxD : x ∈ bxD d L
      · rw [indicator_of_mem hxD, Pi.one_apply, mul_one, norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        have h1 := hpos x hxD; have h2 := hη n
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact (div_le_one (by linarith)).2 (by linarith)
      · rw [indicator_of_notMem hxD, mul_zero, norm_zero]; exact norm_nonneg _
    · filter_upwards [h0] with x hx
      by_cases hxD : x ∈ bxD d L
      · have h1 : Tendsto (fun n => f x / (f x + η n)) atTop (𝓝 1) := by
          have := (tendsto_const_nhds (x := f x)).div (hηl.const_add (f x)) (by rw [add_zero]; exact (hpos x hxD).ne')
          rwa [add_zero, div_self (hpos x hxD).ne'] at this
        simpa [indicator_of_mem hxD] using h1.const_mul (κ x * h x ^ 2)
      · simp [hx hxD]
  have hgap := fun n => gap hm hh hl hG hw (hφs n) (hφc n)
  -- the gradient in the box
  have hGe : ∀ᵐ x, x ∈ bxD d L → G x = (h x / f x) • grad f x := by
    have h1 := fatou_real (μ := volume) (l := atTop) (u := fun n => indicator (bxD d L) fun x => ‖G x - h x • grad (φ n) x‖ ^ 2)
      (v := indicator (bxD d L) fun x => ‖G x - (h x / f x) • grad f x‖ ^ 2) (c := 0)
      (C := fun n => (∫ x, κ x * h x ^ 2) - ∫ x, tst (φ n) x * h x ^ 2)
      (fun n x => indicator_nonneg (fun _ _ => by positivity) _) (fun n => (hgap n).1.indicator hDm)
      (ae_of_all _ fun x => by
        by_cases hxD : x ∈ bxD d L
        · simp only [indicator_of_mem hxD]
          have e : ∀ n, h x • grad (φ n) x = (h x / (f x + η n)) • grad f x := fun n => by
            ext i; simp only [PiLp.smul_apply, grad_apply, smul_eq_mul, (hφ1 n x hxD).1 i]; ring
          simp only [e]
          have h2 : Tendsto (fun n => h x / (f x + η n)) atTop (𝓝 (h x / f x)) := by
            have := (tendsto_const_nhds (x := h x)).div (hηl.const_add (f x)) (by rw [add_zero]; exact (hpos x hxD).ne')
            rwa [add_zero] at this
          exact ((tendsto_const_nhds.sub (h2.smul_const _)).norm).pow 2
        · simp only [indicator_of_notMem hxD]; exact tendsto_const_nhds)
      (by have := hlim.const_sub (∫ x, κ x * h x ^ 2); rwa [sub_self] at this)
      (Eventually.of_forall fun n => by
        refine (integral_mono ((hgap n).1.indicator hDm) (hgap n).1 fun x => ?_).trans ?_
        · exact indicator_le_self' (fun _ _ => by positivity) x
        · rw [(hgap n).2]; linarith)
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x => indicator_nonneg (fun _ _ => by positivity) x) h1.1).1
      (le_antisymm h1.2 (integral_nonneg fun x => indicator_nonneg (fun _ _ => by positivity) x))
    filter_upwards [h2] with x hx hxD
    rw [indicator_of_mem hxD] at hx
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx))
  -- the quotient has no weak gradient
  have hq : ∀ (i : Fin d) (θ : Eu d → ℝ), Smooth θ → HasCompactSupport θ → tsupport θ ⊆ bxD d L → ∫ x, h x / f x * pd i θ x = 0 := by
    intro i θ hθ hc hsub
    have hp : ∀ x ∈ tsupport θ, 0 < f x := fun x hx => hpos x (hsub hx)
    have a1 := div_smooth hθ hf hp
    have c1 : HasCompactSupport fun x => θ x / f x := hc.of_isClosed_subset (isClosed_tsupport _) (div_tsupp θ f)
    have a2 : Smooth fun x => pd i θ x / f x := div_smooth (pd_smooth hθ i) hf fun x hx => hp x (tsupport_pd θ i hx)
    have c2 : HasCompactSupport fun x => pd i θ x / f x := (pd_supp hc i).of_isClosed_subset (isClosed_tsupport _) (div_tsupp _ f)
    have a3 : Smooth fun x => θ x / f x * pd i f x / f x := div_smooth (a1.mul (pd_smooth hf i)) hf fun x hx =>
      hp x (div_tsupp θ f (tsupport_mul_subset_left hx))
    have c3 : HasCompactSupport fun x => θ x / f x * pd i f x / f x := (c1.mul_right).of_isClosed_subset (isClosed_tsupport _) (div_tsupp _ f)
    have e1 : ∀ x, pd i (fun x => θ x / f x) x = pd i θ x / f x - θ x / f x * pd i f x / f x := fun x => by
      by_cases hx : x ∈ tsupport θ
      · have hg : HasDerivAt (fun t : ℝ => t⁻¹) (-(f x ^ 2)⁻¹) (f x) := hasDerivAt_inv (hp x hx).ne'
        have hdi : DifferentiableAt ℝ (fun y => (f y)⁻¹) x := (hf.diff x).inv (hp x hx).ne'
        simp only [div_eq_mul_inv]
        rw [pd_mul (hθ.diff x) hdi, pd_comp (hf.diff x) hg]; ring
      · rw [image_eq_zero_of_notMem_tsupport fun h' => hx (div_tsupp θ f (tsupport_pd _ i h')),
          image_eq_zero_of_notMem_tsupport fun h' => hx (tsupport_pd _ i h'), image_eq_zero_of_notMem_tsupport hx]; simp
    have i2 : Integrable fun x => h x * (pd i θ x / f x) := by
      simpa only [smul_eq_mul] using hl.integrable_smul_right_of_hasCompactSupport a2.continuous c2
    have i3 : Integrable fun x => h x * (θ x / f x * pd i f x / f x) := by
      simpa only [smul_eq_mul] using hl.integrable_smul_right_of_hasCompactSupport a3.continuous c3
    have h1 := hw i _ a1 c1
    simp only [e1, mul_sub] at h1
    rw [integral_sub i2 i3] at h1
    have h2 : ∫ x, G x i * (θ x / f x) = ∫ x, h x * (θ x / f x * pd i f x / f x) := by
      refine integral_congr_ae ?_
      filter_upwards [hGe] with x hx
      by_cases hxD : x ∈ bxD d L
      · rw [hx hxD, PiLp.smul_apply, grad_apply, smul_eq_mul]; ring
      · rw [image_eq_zero_of_notMem_tsupport fun h' => hxD (hsub h')]; simp
    rw [h2] at h1
    have h3 : ∫ x, h x / f x * pd i θ x = ∫ x, h x * (pd i θ x / f x) := integral_congr_ae (ae_of_all _ fun x => by beta_reduce; ring)
    rw [h3]; linarith
  have hbox : ∀ L' : ℝ, 0 < L' → L' < L → ∃ c : ℝ, ∀ᵐ x, x ∈ bxD d L' → h x = c * f x := fun L' h1 h2 => by
    set L'' := (L' + L) / 2
    have h3 : L'' < L := by simp only [L'']; linarith
    have h4 : L' < L'' := by simp only [L'']; linarith
    have hK : IsCompact {x : Eu d | ∀ i, |x i| ≤ L''} := by
      refine (isCompact_closedBall (0 : Eu d) (d * L'')).of_isClosed_subset ?_ fun x hx => by
        simpa using norm_le_of_coord (h1.trans h4).le hx
      rw [ofPred_forall]; exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    have hsub : {x : Eu d | ∀ i, |x i| ≤ L''} ⊆ bxD d L := fun x hx i => (hx i).trans_lt h3
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun x => (f x)⁻¹)
      (hf.continuous.continuousOn.inv₀ fun x hx => (hpos x (hsub hx)).ne')
    have hint : IntegrableOn (fun x => h x / f x) (bxD d L'') := by
      have i1 : IntegrableOn h (bxD d L'') := (hl.integrableOn_isCompact hK).mono_set fun x hx i => (hx i).le
      refine (i1.norm.mul_const M).mono' (hm.restrict.mul (hf.continuous.measurable.inv).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' (bxD_open L'').measurableSet).2 (ae_of_all _ fun x hx => ?_)
      rw [div_eq_mul_inv, norm_mul]; exact mul_le_mul_of_nonneg_left (hM x fun i => (hx i).le) (norm_nonneg _)
    obtain ⟨c, hc⟩ := const_on_box h1 h4 hint fun i θ a b c => hq i θ a b (c.trans (bxD_mono h3.le))
    refine ⟨c, ?_⟩
    filter_upwards [hc] with x hx hxD
    have := (hpos x (bxD_mono (h4.trans h3).le hxD)).ne'
    rw [← hx hxD]; field_simp
  obtain ⟨c, hc⟩ := hbox (L / 2) (by positivity) (by linarith)
  refine ⟨c, ?_⟩
  have hn : ∀ n : ℕ, ∀ᵐ x, x ∈ bxD d (L - L / 2 * η n) → h x = c * f x := fun n => by
    have h1 : η n ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h2 := hη n
    have h3 : L / 2 ≤ L - L / 2 * η n := by nlinarith
    obtain ⟨c', hc'⟩ := hbox (L - L / 2 * η n) (by linarith) (by nlinarith)
    have hne : (ae (volume.restrict (bxD d (L / 2)))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero]
      exact ((bxD_open _).measure_pos volume ⟨0, fun i => by simpa using hL⟩).ne'
    have hr : ∀ᵐ x ∂(volume.restrict (bxD d (L / 2))), x ∈ bxD d (L / 2) ∧ h x = c * f x ∧ h x = c' * f x := by
      rw [ae_restrict_iff' (bxD_open _).measurableSet]
      filter_upwards [hc, hc'] with x a b hx using ⟨hx, a hx, b (bxD_mono h3 hx)⟩
    obtain ⟨x, hx, a, b⟩ := hr.exists
    have hfx := (hpos x (bxD_mono (by linarith) hx)).ne'
    have : c = c' := mul_right_cancel₀ hfx (a.symm.trans b)
    rwa [this]
  filter_upwards [ae_all_iff.2 hn] with x hx hxD
  have hT : Tendsto (fun n => L - L / 2 * η n) atTop (𝓝 L) := by simpa using (hηl.const_mul (L / 2)).const_sub L
  have h1 : ∀ᶠ n in atTop, ∀ i, |x i| < L - L / 2 * η n := eventually_all.2 fun i => hT.eventually_const_lt (hxD i)
  obtain ⟨n, hn⟩ := h1.exists
  exact hx n hn

end PartialCubeProfiles
