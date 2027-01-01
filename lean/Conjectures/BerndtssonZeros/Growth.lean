import Conjectures.BerndtssonZeros.Volume
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Growth of functions of the class `P(K)`

A subharmonic function in a half-plane that grows at most linearly and has boundary values `≤ 0`
satisfies a bound that only depends on the linear term. As a consequence `u(x + iy) ≤ C |x|` for
`u ∈ P(K)`.
-/

open MeasureTheory Set Filter Topology Metric Real

namespace BerndtssonZeros

/-- Nonnegative subharmonic functions in the right half-plane, extended by `0`, with a bound
`A |λ| + B` and boundary values `0`. -/
structure HS (v : ℂ → ℝ) (A B : ℝ) : Prop where
  meas : Measurable v
  nonneg : ∀ z, 0 ≤ v z
  zero : ∀ z : ℂ, z.re ≤ 0 → v z = 0
  bound : ∀ z, v z ≤ A * ‖z‖ + B
  sub : ∀ a w : ℂ, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → 0 < (a + ζ • w).re) →
    CircleIntegrable (fun ζ => v (a + ζ • w)) 0 1 ∧
      v a ≤ circleAverage (fun ζ => v (a + ζ • w)) 0 1
  bdry : ∀ t : ℝ, Tendsto (fun s : ℝ => v (s + t * Complex.I)) (𝓝[>] 0) (𝓝 0)

variable {v : ℂ → ℝ} {A B : ℝ}

lemma contDiff_kap : ContDiff ℝ 2 kap := by
  have h1 : ContDiff ℝ 1 k1 := contDiff_one_iff_deriv.2
    ⟨fun x => (hasDerivAt_k1 x).differentiableAt, by
      rw [show deriv k1 = k2 from funext fun x => (hasDerivAt_k1 x).deriv]; exact continuous_k2⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_kap x).differentiableAt, by simp, ?_⟩
  rw [show deriv kap = k1 from funext fun x => (hasDerivAt_kap x).deriv]; exact h1

/-- The test functions `kk · σ(s/ε - 1)`. -/
noncomputable def phe (ε : ℝ) (z : ℂ) : ℝ := kk z.re z.im * smoothTransition (ε⁻¹ * z.re - 1)

lemma contDiff_phe (ε : ℝ) : ContDiff ℝ 2 (phe ε) := by
  have h1 : ContDiff ℝ 2 Complex.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ 2 Complex.im := Complex.imCLM.contDiff
  have h3 : ContDiff ℝ 2 smoothTransition := smoothTransition.contDiff
  unfold phe kk
  exact (h1.mul (contDiff_kap.comp ((h1.pow 2).add (h2.pow 2)))).mul
    (h3.comp ((contDiff_const.mul h1).sub contDiff_const))

lemma phe_supp {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (phe ε) ∧
    tsupport (phe ε) ⊆ {z | 0 < z.re} ∧ tsupport (phe ε) ⊆ closedBall 0 4 := by
  set S : Set ℂ := closedBall 0 4 ∩ {z | ε ≤ z.re}
  have hS : IsCompact S := (isCompact_closedBall 0 4).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have h : Function.support (phe ε) ⊆ S := fun z hz => by
    rw [Function.mem_support, phe] at hz
    have h1 := left_ne_zero_of_mul hz; have h2 := right_ne_zero_of_mul hz
    constructor
    · by_contra h3
      rw [mem_closedBall_zero_iff, not_le] at h3
      refine h1 ?_
      have : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [kk, kap_eq_zero (by rw [this]; nlinarith), mul_zero]
    · by_contra h3
      rw [mem_ofPred_eq, not_le] at h3
      refine h2 (smoothTransition.zero_of_nonpos ?_)
      have : ε⁻¹ * z.re ≤ 1 := by rw [inv_mul_le_iff₀ hε]; linarith
      linarith
  have h2 : tsupport (phe ε) ⊆ S := closure_minimal h hS.isClosed
  exact ⟨hS.of_isClosed_subset (isClosed_tsupport _) h2, fun z hz => hε.trans_le (h2 hz).2,
    fun z hz => (h2 hz).1⟩

/-- The first derivative of the kernel `kk` in the real direction. -/
noncomputable def kks (s t : ℝ) : ℝ := kap (s ^ 2 + t ^ 2) + 2 * s ^ 2 * k1 (s ^ 2 + t ^ 2)

/-- The dilated kernel minus the kernel. -/
noncomputable def dg (z : ℂ) : ℝ := gg (z.re / 2) (z.im / 2) / 8 - gg z.re z.im

lemma levi_phe (ε : ℝ) (z : ℂ) : levi (phe ε) z 1 =
    dg z * smoothTransition (ε⁻¹ * z.re - 1) +
      2 * ε⁻¹ * kks z.re z.im * deriv smoothTransition (ε⁻¹ * z.re - 1) +
      ε⁻¹ ^ 2 * kk z.re z.im * deriv (deriv smoothTransition) (ε⁻¹ * z.re - 1) := by
  have hk := kk_C2
  have hs : ContDiff ℝ 2 smoothTransition := smoothTransition.contDiff
  have s1 : ∀ x, HasDerivAt smoothTransition (deriv smoothTransition x) x := fun x =>
    (hs.differentiable two_ne_zero x).hasDerivAt
  have hs' : ContDiff ℝ 1 (deriv smoothTransition) := by
    have := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) smoothTransition by
      norm_num; exact hs)
    exact this.2.2
  have s2 : ∀ x, HasDerivAt (deriv smoothTransition) (deriv (deriv smoothTransition) x) x :=
    fun x => (hs'.differentiable one_ne_zero x).hasDerivAt
  have l : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ε⁻¹ * (z.re + t) - 1) ε⁻¹ t := fun t => by
    simpa using (((hasDerivAt_id t).const_add z.re).const_mul ε⁻¹).sub_const 1
  have l' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z.re + t) 1 t := fun t => by
    simpa using (hasDerivAt_id t).const_add z.re
  have l'' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z.im + t) 1 t := fun t => by
    simpa using (hasDerivAt_id t).const_add z.im
  have e1 : (fun t : ℝ => phe ε (z + t • (1:ℂ))) = fun t : ℝ =>
      kk (z.re + t) z.im * smoothTransition (ε⁻¹ * (z.re + t) - 1) := by
    ext t; simp [phe]
  have e2 : (fun t : ℝ => phe ε (z + t • (Complex.I • (1:ℂ)))) = fun t : ℝ =>
      kk z.re (z.im + t) * smoothTransition (ε⁻¹ * z.re - 1) := by
    ext t; simp [phe]
  have a1 : deriv (fun t : ℝ => kk (z.re + t) z.im * smoothTransition (ε⁻¹ * (z.re + t) - 1)) =
      fun t => kks (z.re + t) z.im * smoothTransition (ε⁻¹ * (z.re + t) - 1) +
        kk (z.re + t) z.im * (deriv smoothTransition (ε⁻¹ * (z.re + t) - 1) * ε⁻¹) := by
    ext1 t
    have h1 := (hk.ds (z.re + t) z.im).comp t (l' t)
    have h2 := (s1 _).comp t (l t)
    rw [mul_one] at h1
    exact (h1.mul h2).deriv
  have a2 : deriv (fun t : ℝ => kk z.re (z.im + t) * smoothTransition (ε⁻¹ * z.re - 1)) =
      fun t => 2 * z.re * (z.im + t) * k1 (z.re ^ 2 + (z.im + t) ^ 2) *
        smoothTransition (ε⁻¹ * z.re - 1) := by
    ext1 t
    have h1 := (hk.dt z.re (z.im + t)).comp t (l'' t)
    rw [mul_one] at h1
    exact (h1.mul_const _).deriv
  rw [levi, ← second_line (contDiff_phe ε), ← second_line (contDiff_phe ε), e1, e2, a1, a2]
  have h1 := (hk.dss (z.re + 0) z.im).comp 0 (l' 0)
  have h2 := (s1 _).comp 0 (l 0)
  have h3 := (hk.ds (z.re + 0) z.im).comp 0 (l' 0)
  have h4 := ((s2 _).comp 0 (l 0)).mul_const ε⁻¹
  have h5 := (hk.dtt z.re (z.im + 0)).comp 0 (l'' 0)
  rw [HasDerivAt.deriv (f := fun t => kks (z.re + t) z.im *
      smoothTransition (ε⁻¹ * (z.re + t) - 1) + kk (z.re + t) z.im *
        (deriv smoothTransition (ε⁻¹ * (z.re + t) - 1) * ε⁻¹)) ((h1.mul h2).add (h3.mul h4)),
    HasDerivAt.deriv (f := fun t => 2 * z.re * (z.im + t) * k1 (z.re ^ 2 + (z.im + t) ^ 2) *
      smoothTransition (ε⁻¹ * z.re - 1)) (h5.mul_const _)]
  have := kk_lap z.re z.im
  simp only [Function.comp, add_zero, mul_one]
  rw [dg, ← this, kks]; ring

lemma deriv_st_zero {x : ℝ} (h : 1 < x) : deriv smoothTransition x = 0 ∧
    deriv (deriv smoothTransition) x = 0 := by
  have h1 : ∀ y, 1 < y → deriv smoothTransition y = 0 := fun y hy => by
    have : smoothTransition =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [eventually_gt_nhds hy] with w hw using smoothTransition.one_of_one_le hw.le
    rw [this.deriv_eq]; simp
  refine ⟨h1 x h, ?_⟩
  have : deriv smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds h] with w hw using h1 w hw
  rw [this.deriv_eq]; simp

lemma dg_eq_zero {z : ℂ} (h : 4 ≤ ‖z‖) : dg z = 0 := by
  have e : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [dg, gg_eq_zero (by nlinarith), gg_eq_zero (by nlinarith)]; simp

/-- The cutoff only matters in a thin strip. -/
lemma phe_err : ∃ D > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z : ℂ, 0 < z.re →
    levi (phe ε) z 1 ≤ dg z +
      D / ε * (Ioc 0 (2 * ε) ×ˢ Icc (-4) 4 : Set (ℝ × ℝ)).indicator (fun _ => 1) (z.re, z.im) := by
  have cs := (smoothTransition.contDiff (n := 2))
  have c1 : Continuous (deriv smoothTransition) := cs.continuous_deriv (by simp)
  have c2 : Continuous (deriv (deriv smoothTransition)) := by
    have := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) smoothTransition by
      norm_num; exact cs)
    exact this.2.2.continuous_deriv le_rfl
  have cg := continuous_gg
  have ck0 := continuous_kap; have ck1 := continuous_k1
  have cd : Continuous fun p : ℝ × ℝ => gg (p.1 / 2) (p.2 / 2) / 8 - gg p.1 p.2 := by fun_prop
  have ckk : Continuous fun p : ℝ × ℝ => kks p.1 p.2 := by unfold kks; fun_prop
  have hK : IsCompact (Icc (0:ℝ) 2 ×ˢ Icc (-4 : ℝ) 4) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨S1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 1) c1.continuousOn
  obtain ⟨S2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 1) c2.continuousOn
  obtain ⟨G0, h3⟩ := hK.exists_bound_of_continuousOn cd.continuousOn
  obtain ⟨G1, h4⟩ := hK.exists_bound_of_continuousOn ckk.continuousOn
  obtain ⟨G2, h5⟩ := hK.exists_bound_of_continuousOn
    (by fun_prop : Continuous fun p : ℝ × ℝ => kap (p.1 ^ 2 + p.2 ^ 2)).continuousOn
  have m0 : ((0:ℝ), (0:ℝ)) ∈ Icc (0:ℝ) 2 ×ˢ Icc (-4 : ℝ) 4 := by simp
  have S10 : 0 ≤ S1 := (norm_nonneg _).trans (h1 0 (by norm_num))
  have S20 : 0 ≤ S2 := (norm_nonneg _).trans (h2 0 (by norm_num))
  have G00 : 0 ≤ G0 := (norm_nonneg _).trans (h3 _ m0)
  have G10 : 0 ≤ G1 := (norm_nonneg _).trans (h4 _ m0)
  have G20 : 0 ≤ G2 := (norm_nonneg _).trans (h5 _ m0)
  refine ⟨2 * G0 + 2 * (G1 * S1) + 2 * (G2 * S2) + 1, by positivity, fun ε hε hε1 z hz => ?_⟩
  have hfac : 0 < (2 * G0 + 2 * (G1 * S1) + 2 * (G2 * S2) + 1) / ε := by positivity
  rcases lt_or_ge (2 * ε) z.re with h | h
  · have h7 : 1 < ε⁻¹ * z.re - 1 := by
      have : 2 < ε⁻¹ * z.re := by rw [lt_inv_mul_iff₀ hε]; linarith
      linarith
    obtain ⟨d1, d2⟩ := deriv_st_zero h7
    rw [levi_phe, d1, d2, smoothTransition.one_of_one_le h7.le, indicator_of_notMem]
    · simp
    · simp only [mem_prod, mem_Ioc, not_and]; intro h8; linarith [h8.2]
  by_cases hn : ‖z‖ ≤ 4
  · have him : z.im ∈ Icc (-4 : ℝ) 4 := abs_le.1 ((Complex.abs_im_le_norm z).trans hn)
    have hre : z.re ∈ Icc (0 : ℝ) 2 := ⟨hz.le, by linarith⟩
    have hm : (z.re, z.im) ∈ (Ioc 0 (2 * ε) ×ˢ Icc (-4) 4 : Set (ℝ × ℝ)) := ⟨⟨hz, h⟩, him⟩
    rw [indicator_of_mem hm, mul_one, levi_phe]
    set x := ε⁻¹ * z.re - 1 with hx
    have hxm : x ∈ Icc (-1 : ℝ) 1 := by
      have a1 : 0 ≤ ε⁻¹ * z.re := by positivity
      have a2 : ε⁻¹ * z.re ≤ 2 := by rw [inv_mul_le_iff₀ hε]; linarith
      exact ⟨by linarith, by linarith⟩
    have q1 := h1 x hxm; have q2 := h2 x hxm
    have q3 := h3 (z.re, z.im) ⟨hre, him⟩; have q4 := h4 (z.re, z.im) ⟨hre, him⟩
    have q5 := h5 (z.re, z.im) ⟨hre, him⟩
    dsimp only at q3 q4 q5
    rw [Real.norm_eq_abs] at q1 q2 q3 q4 q5
    have he : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
    have t1 : dg z * smoothTransition x - dg z ≤ 2 * G0 * ε⁻¹ := by
      have a1 := smoothTransition.nonneg x; have a2 := smoothTransition.le_one x
      have a3 : |dg z| ≤ G0 := q3
      have : |dg z * smoothTransition x - dg z| ≤ G0 * 1 := by
        rw [show dg z * smoothTransition x - dg z = dg z * (smoothTransition x - 1) by ring, abs_mul]
        gcongr; rw [abs_le]; constructor <;> linarith
      have := (le_abs_self _).trans this
      nlinarith
    have t2 : 2 * ε⁻¹ * kks z.re z.im * deriv smoothTransition x ≤ 2 * (G1 * S1) * ε⁻¹ := by
      have : kks z.re z.im * deriv smoothTransition x ≤ G1 * S1 :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * ε⁻¹ by positivity)
      linarith
    have t3 : ε⁻¹ ^ 2 * kk z.re z.im * deriv (deriv smoothTransition) x ≤ 2 * (G2 * S2) * ε⁻¹ := by
      have a1 : kap (z.re ^ 2 + z.im ^ 2) * deriv (deriv smoothTransition) x ≤ G2 * S2 :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      have a2 : 0 ≤ ε⁻¹ ^ 2 * z.re := by positivity
      have a3 : ε⁻¹ ^ 2 * z.re ≤ 2 * ε⁻¹ := by
        have : ε⁻¹ * z.re ≤ 2 := by rw [inv_mul_le_iff₀ hε]; linarith
        nlinarith [inv_pos.2 hε]
      calc _ = ε⁻¹ ^ 2 * z.re * (kap (z.re ^ 2 + z.im ^ 2) * deriv (deriv smoothTransition) x) := by
            rw [kk]; ring
        _ ≤ ε⁻¹ ^ 2 * z.re * (G2 * S2) := by gcongr
        _ ≤ 2 * ε⁻¹ * (G2 * S2) := by gcongr
        _ = _ := by ring
    rw [div_eq_mul_inv]
    linarith
  · push Not at hn
    have h0 : z ∉ tsupport (phe ε) := fun h => by
      have := mem_closedBall_zero_iff.1 ((phe_supp hε).2.2 h); linarith
    rw [levi_eq_zero h0, dg_eq_zero hn.le]
    have : 0 ≤ (Ioc 0 (2 * ε) ×ˢ Icc (-4) 4 : Set (ℝ × ℝ)).indicator (fun _ => (1:ℝ))
      (z.re, z.im) := indicator_nonneg (fun _ _ => zero_le_one) _
    positivity

lemma HS.cA (h : HS v A B) (z : ℂ) : ‖v z‖ ≤ |A| * ‖z‖ + |B| := by
  rw [Real.norm_of_nonneg (h.nonneg z)]
  refine (h.bound z).trans ?_
  gcongr <;> exact le_abs_self _

lemma HS.locInt (h : HS v A B) : LocallyIntegrable v := by
  refine (locallyIntegrable_iff).2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine Measure.integrableOn_of_bounded (M := |A| * R + |B|) hK.measure_lt_top.ne
    h.meas.aestronglyMeasurable ?_
  exact (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun z hz =>
    (h.cA z).trans (by gcongr; exact hR z hz))

lemma HS.int (h : HS v A B) {g : ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable fun z => v z * g z := by
  simpa [mul_comm] using h.locInt.integrable_smul_left_of_hasCompactSupport hg hc

lemma integral_complex (f : ℂ → ℝ) : ∫ z, f z = ∫ p : ℝ × ℝ, f ⟨p.1, p.2⟩ :=
  (Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding f).symm

/-- The integral over a thin strip along the imaginary axis is small. -/
lemma HS.strip (h : HS v A B) {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∫ z : ℂ, v z * (Ioc 0 (2 * ε) ×ˢ Icc (-4) 4 : Set (ℝ × ℝ)).indicator (fun _ => 1)
      (z.re, z.im) ≤ δ * ε := by
  set w : ℝ → ℝ := fun s => ∫ t in Icc (-4 : ℝ) 4, v ⟨s, t⟩ with hw
  have hm : Measurable fun p : ℝ × ℝ => v ⟨p.1, p.2⟩ :=
    h.meas.comp Complex.measurableEquivRealProd.symm.measurable
  have hb : ∀ s ∈ Ioo (0:ℝ) 2, ∀ t ∈ Icc (-4 : ℝ) 4, ‖v ⟨s, t⟩‖ ≤ |A| * 6 + |B| := by
    intro s hs t ht
    refine (h.cA _).trans ?_
    gcongr
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have : |t| ≤ 4 := abs_le.2 ht
    have : |s| ≤ 2 := by rw [abs_of_pos hs.1]; exact hs.2.le
    dsimp only; linarith
  have lim : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Icc (-4 : ℝ) 4))
      (F := fun s t => v ⟨s, t⟩) (f := fun _ => 0) (l := 𝓝[>] (0:ℝ)) (fun _ => |A| * 6 + |B|)
      (Eventually.of_forall fun s => (hm.comp measurable_prodMk_left).aestronglyMeasurable)
      (by
        filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 2 by norm_num)] with s hs
        exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => hb s hs t ht))
      (integrable_const _) (Eventually.of_forall fun t => by
        refine (h.bdry t).congr fun s => ?_
        congr 1; apply Complex.ext <;> simp)
    simpa using this
  have hev := lim.eventually (gt_mem_nhds (show (0:ℝ) < δ / 2 by positivity))
  obtain ⟨r, hr, hr1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hr0 : 0 < r := hr
  set ε := min (1/2) (r / 4) with hε
  have hε0 : 0 < ε := by positivity
  have e1 : ε ≤ 1/2 := min_le_left _ _
  have e2 : ε ≤ r / 4 := min_le_right _ _
  refine ⟨ε, hε0, by linarith, ?_⟩
  have hsub : ∀ s ∈ Ioc 0 (2 * ε), s ∈ Ioo (0:ℝ) 2 := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have iS : IntegrableOn (fun p : ℝ × ℝ => v ⟨p.1, p.2⟩) (Ioc 0 (2 * ε) ×ˢ Icc (-4) 4) := by
    refine Measure.integrableOn_of_bounded (M := |A| * 6 + |B|) ?_ hm.aestronglyMeasurable ?_
    · exact ((measure_mono (Set.prod_mono Ioc_subset_Icc_self le_rfl)).trans_lt
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
    · exact (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Icc)).2
        (Eventually.of_forall fun p hp => hb _ (hsub _ hp.1) _ hp.2)
  rw [integral_complex]
  have e3 : ∀ p : ℝ × ℝ, v ⟨p.1, p.2⟩ * (Ioc 0 (2 * ε) ×ˢ Icc (-4) 4 : Set (ℝ × ℝ)).indicator
      (fun _ => 1) ((⟨p.1, p.2⟩ : ℂ).re, (⟨p.1, p.2⟩ : ℂ).im) =
      (Ioc 0 (2 * ε) ×ˢ Icc (-4) 4 : Set (ℝ × ℝ)).indicator (fun p => v ⟨p.1, p.2⟩) p := fun p => by
    by_cases hp : p ∈ (Ioc 0 (2 * ε) ×ˢ Icc (-4) 4 : Set (ℝ × ℝ)) <;> simp [hp]
  simp_rw [e3]
  rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Icc), Measure.volume_eq_prod,
    setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have i1 : IntegrableOn w (Ioc 0 (2 * ε)) := by
    have := iS.integrable
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at iS
    exact iS.integral_prod_left
  calc ∫ s in Ioc 0 (2 * ε), w s ≤ ∫ s in Ioc 0 (2 * ε), δ / 2 := by
        refine setIntegral_mono_on i1 (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
          fun s hs => ?_
        have : w s < δ / 2 := hr1 ⟨hs.1, by linarith [hs.2]⟩
        exact this.le
    _ = δ * ε := by simp [hε0.le]; ring

lemma continuous_dg : Continuous dg := by
  have cg := continuous_gg
  have : Continuous fun p : ℝ × ℝ => gg (p.1 / 2) (p.2 / 2) / 8 - gg p.1 p.2 := by fun_prop
  exact this.comp (Complex.continuous_re.prodMk Complex.continuous_im)

lemma dg_compact : HasCompactSupport dg := HasCompactSupport.intro (isCompact_closedBall 0 4)
  fun z hz => dg_eq_zero (by rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le)

lemma HS.dg_nonneg (h : HS v A B) : 0 ≤ ∫ z, v z * dg z := by
  obtain ⟨D, hD, hDe⟩ := phe_err
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨ε, h0, h1, h2⟩ := h.strip (δ := δ / (2 * D)) (by positivity)
  obtain ⟨s1, s2, _⟩ := phe_supp h0
  have pos := levi_integral_nonneg (μ := volume) h.meas
    (isOpen_lt continuous_const Complex.continuous_re) (h.locInt.locallyIntegrableOn _)
    (Eventually.of_forall fun a _ w hw => h.sub a w hw) (contDiff_phe ε) s1 s2 (fun z => by
      rcases le_or_gt z.re 0 with hz | hz
      · have : smoothTransition (ε⁻¹ * z.re - 1) = 0 := smoothTransition.zero_of_nonpos (by
          nlinarith [inv_pos.2 h0])
        rw [phe, this, mul_zero]
      · exact mul_nonneg (kk_nonneg hz.le _) (smoothTransition.nonneg _)) 1
  set S : Set (ℝ × ℝ) := Ioc 0 (2 * ε) ×ˢ Icc (-4) 4 with hS
  have iS : Integrable fun z : ℂ => v z * S.indicator (fun _ => 1) (z.re, z.im) := by
    have hmS : MeasurableSet ((fun z : ℂ => (z.re, z.im)) ⁻¹' S) :=
      (Complex.measurable_re.prodMk Complex.measurable_im)
        (measurableSet_Ioc.prod measurableSet_Icc)
    have e : (fun z : ℂ => v z * S.indicator (fun _ => 1) (z.re, z.im)) =
        ((fun z : ℂ => (z.re, z.im)) ⁻¹' S).indicator v := by
      ext z; by_cases hz : (z.re, z.im) ∈ S <;> simp [indicator, hz]
    rw [e, integrable_indicator_iff hmS]
    refine (h.locInt.integrableOn_isCompact (isCompact_closedBall 0 6)).mono_set fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have a1 : |z.re| ≤ 2 := abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have a2 : |z.im| ≤ 4 := abs_le.2 hz.2
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  have id := h.int continuous_dg dg_compact
  have : ∫ z, v z * levi (phe ε) z 1 ≤ ∫ z, (v z * dg z +
      D / ε * (v z * S.indicator (fun _ => 1) (z.re, z.im))) := by
    refine integral_mono (h.int (continuous_levi (contDiff_phe ε) 1)
      (HasCompactSupport.intro s1 fun z hz => levi_eq_zero hz 1)) (id.add (iS.const_mul _))
      fun z => ?_
    dsimp only
    rcases le_or_gt z.re 0 with hz | hz
    · simp [h.zero z hz]
    · have := mul_le_mul_of_nonneg_left (hDe ε h0 h1 z hz) (h.nonneg z)
      linarith
  rw [integral_add id (iS.const_mul _), MeasureTheory.integral_const_mul] at this
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ D / ε by positivity)
  have h4 : D / ε * (δ / (2 * D) * ε) = δ / 2 := by field_simp
  linarith

/-- The kernel `gg` as a function on `ℂ`. -/
noncomputable def ggc (z : ℂ) : ℝ := gg z.re z.im

lemma continuous_ggc : Continuous ggc :=
  continuous_gg.comp (Complex.continuous_re.prodMk Complex.continuous_im)

lemma ggc_zero {z : ℂ} (h : 2 ≤ ‖z‖) : ggc z = 0 := by
  have e : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  exact gg_eq_zero (by nlinarith)

lemma ggc_compact : HasCompactSupport ggc := HasCompactSupport.intro (isCompact_closedBall 0 2)
  fun z hz => ggc_zero (by rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le)

lemma HS.dil (h : HS v A B) : HS (fun z => v (2 * z) / 2) A (B / 2) := by
  constructor
  · exact (h.meas.comp (measurable_const_mul 2)).div_const 2
  · exact fun z => div_nonneg (h.nonneg _) two_pos.le
  · intro z hz
    rw [h.zero _ (by simp; linarith), zero_div]
  · intro z
    have := h.bound (2 * z)
    rw [norm_mul, Complex.norm_ofNat] at this
    linarith
  · intro a w hw
    have := h.sub (2 * a) (2 * w) fun ζ hζ => by
      have := hw ζ hζ
      have e : 2 * a + ζ • (2 * w) = 2 * (a + ζ • w) := by simp; ring
      rw [e]; simpa using this
    have e : ∀ ζ : ℂ, 2 * (a + ζ • w) = 2 * a + ζ • (2 * w) := fun ζ => by simp; ring
    simp_rw [e]
    refine ⟨?_, ?_⟩
    · have h2 := this.1
      simp only [CircleIntegrable] at h2 ⊢
      exact h2.div_const 2
    · have h2 := this.2
      rw [circleAverage, intervalIntegral.integral_div]
      rw [circleAverage, smul_eq_mul] at h2
      rw [smul_eq_mul]; linarith
  · intro t
    have h1 := h.bdry (2 * t)
    have h2 : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => 2 * s) (𝓝 0) (𝓝 (2 * 0)) := by
          exact (continuous_const_mul 2).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_pos two_pos (mem_Ioi.1 hs)
    have h3 := (h1.comp h2).div_const 2
    rw [zero_div] at h3
    refine h3.congr fun s => ?_
    simp only [Function.comp]
    congr 2; push_cast; ring

lemma HS.chain (h : HS v A B) : ∫ z, v z * ggc z ≤ ∫ z, v (2 * z) / 2 * ggc z := by
  have h1 := h.dg_nonneg
  have c1 : Continuous fun z : ℂ => ggc ((1/2 : ℝ) • z) := continuous_ggc.comp (by fun_prop)
  have s1 : HasCompactSupport fun z : ℂ => ggc ((1/2 : ℝ) • z) :=
    HasCompactSupport.intro (isCompact_closedBall 0 4) fun z hz => ggc_zero (by
      rw [mem_closedBall_zero_iff, not_le] at hz
      rw [norm_smul]; norm_num; linarith)
  have e : ∀ z, v z * dg z = (1/8) * (v z * ggc ((1/2 : ℝ) • z)) - v z * ggc z := fun z => by
    have : ggc ((1/2 : ℝ) • z) = gg (z.re / 2) (z.im / 2) := by
      simp [ggc]; ring_nf
    rw [dg, this, ggc]; ring
  simp_rw [e] at h1
  rw [integral_sub ((h.int c1 s1).const_mul _) (h.int continuous_ggc ggc_compact),
    MeasureTheory.integral_const_mul] at h1
  have h2 := Measure.integral_comp_smul (volume : Measure ℂ)
    (fun z => v ((2:ℝ) • z) * ggc z) (1/2 : ℝ)
  simp only [smul_smul] at h2
  norm_num [Complex.finrank_real_complex] at h2
  rw [show (fun z : ℂ => v (2 * z) / 2 * ggc z) = fun z => (1/2) * (v (2 * z) * ggc z) from
    funext fun z => by ring, MeasureTheory.integral_const_mul]
  norm_num at h1 h2 ⊢
  rw [h2] at h1
  linarith

lemma HS.iter (j : ℕ) : ∀ (v : ℂ → ℝ) (B : ℝ), HS v A B →
    ∫ z, v z * ggc z ≤ (2 * |A| + |B| / 2 ^ j) * ∫ z, |ggc z| := by
  induction j with
  | zero =>
    intro v B h
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono (h.int continuous_ggc ggc_compact)
      ((continuous_ggc.abs.integrable_of_hasCompactSupport ggc_compact.abs).const_mul _) fun z => ?_
    dsimp only
    by_cases hz : ‖z‖ ≤ 2
    · calc v z * ggc z ≤ |v z| * |ggc z| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ (2 * |A| + |B| / 2 ^ 0) * |ggc z| := by
          gcongr
          have := h.cA z
          rw [Real.norm_eq_abs] at this
          refine this.trans ?_
          have : |A| * ‖z‖ ≤ |A| * 2 := by gcongr
          simp; linarith
    · rw [ggc_zero (by linarith)]; simp
  | succ j ih =>
    intro v B h
    refine (h.chain.trans (ih _ _ h.dil)).trans (le_of_eq ?_)
    rw [abs_div, abs_two, pow_succ]; congr 2; field_simp

lemma HS.mean (h : HS v A B) {a : ℂ} {r : ℝ} (hra : r < a.re) :
    volume.real (closedBall (0:ℂ) r) * v a ≤ ∫ z in closedBall a r, v z := by
  set D := closedBall (0:ℂ) r with hD
  have hDm : MeasurableSet D := isClosed_closedBall.measurableSet
  have bd : ∀ w ∈ D, ‖v (a + w)‖ ≤ |A| * (‖a‖ + r) + |B| := fun w hw => by
    refine (h.cA _).trans ?_
    gcongr
    exact (norm_add_le _ _).trans (by gcongr; exact mem_closedBall_zero_iff.1 hw)
  have e0 : ∫ z in closedBall a r, v z = ∫ w, D.indicator (fun w => v (a + w)) w := by
    rw [← integral_indicator isClosed_closedBall.measurableSet,
      ← integral_add_left_eq_self _ a]
    congr 1; ext w
    by_cases hw : w ∈ D
    · have : a + w ∈ closedBall a r := by simpa [hD] using hw
      simp [hw, this]
    · have : a + w ∉ closedBall a r := by simpa [hD] using hw
      simp [hw, this]
  have hn : ∀ (θ : ℝ) w, circleMap 0 1 θ • w ∈ D ↔ w ∈ D := fun θ w => by simp [hD]
  have e1 : ∀ θ : ℝ, ∫ w, D.indicator (fun w => v (a + circleMap 0 1 θ • w)) w =
      ∫ w, D.indicator (fun w => v (a + w)) w := fun θ => by
    have hme : Measurable (D.indicator fun w => v (a + w)) :=
      (h.meas.comp (measurable_const_add a)).indicator hDm
    have hp := rotation_measurePreserving (μ := (volume : Measure ℂ)) (c := circleMap 0 1 θ)
      (by simp)
    have := integral_map (μ := (volume : Measure ℂ)) hp.measurable.aemeasurable
      (f := D.indicator fun w => v (a + w)) hme.aestronglyMeasurable
    rw [hp.map_eq] at this
    rw [this]
    congr 1; ext w
    by_cases hw : w ∈ D
    · rw [indicator_of_mem hw, indicator_of_mem ((hn θ w).2 hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (fun h => hw ((hn θ w).1 h))]
  have hcm : Measurable fun p : ℝ × ℂ => D.indicator (fun w => v (a + circleMap 0 1 p.1 • w)) p.2 := by
    have : (fun p : ℝ × ℂ => D.indicator (fun w => v (a + circleMap 0 1 p.1 • w)) p.2) =
        (univ ×ˢ D).indicator fun p : ℝ × ℂ => v (a + circleMap 0 1 p.1 • p.2) := by
      ext p; by_cases hp : p.2 ∈ D <;> simp [indicator, hp]
    rw [this]
    refine (h.meas.comp ?_).indicator (MeasurableSet.univ.prod hDm)
    exact ((continuous_const.add (((continuous_circleMap 0 1).comp continuous_fst).smul
      continuous_snd))).measurable
  have hfin : Integrable (Function.uncurry fun (θ : ℝ) w =>
      D.indicator (fun w => v (a + circleMap 0 1 θ • w)) w)
      ((volume.restrict (uIoc 0 (2 * π))).prod volume) := by
    have i0 : Integrable (fun p : ℝ × ℂ => (1:ℝ) * D.indicator (fun _ => |A| * (‖a‖ + r) + |B|) p.2)
        ((volume.restrict (uIoc 0 (2 * π))).prod volume) := by
      refine Integrable.mul_prod (f := fun _ : ℝ => (1:ℝ))
        (g := D.indicator fun _ => |A| * (‖a‖ + r) + |B|) (integrableOn_const (by rw [uIoc]; exact measure_Ioc_lt_top.ne)) ?_
      exact (integrable_indicator_iff hDm).2 (integrableOn_const measure_closedBall_lt_top.ne)
    refine i0.mono' hcm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rcases p with ⟨θ, w⟩
    by_cases hw : w ∈ D
    · simp only [Function.uncurry, indicator_of_mem hw, one_mul]
      exact bd _ ((hn θ w).2 hw)
    · simp [hw]
  have sw := intervalIntegral_integral_swap hfin
  simp_rw [e1] at sw
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at sw
  have key : (D.indicator fun _ => 2 * π * v a) ≤ fun w =>
      ∫ θ in (0:ℝ)..(2 * π), D.indicator (fun w => v (a + circleMap 0 1 θ • w)) w := fun w => by
    dsimp only
    by_cases hw : w ∈ D
    · simp only [indicator_of_mem hw]
      have h2 := (h.sub a w fun ζ hζ => by
        have h3 : ‖ζ • w‖ ≤ r := by
          rw [norm_smul]; nlinarith [mem_closedBall_zero_iff.1 hw, norm_nonneg w, norm_nonneg ζ]
        have := (abs_le.1 (Complex.abs_re_le_norm (ζ • w))).1
        rw [Complex.add_re]; linarith).2
      rw [circleAverage, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ two_pi_pos] at h2
      linarith
    · simp [hw]
  have i3 : Integrable fun w => ∫ θ in (0:ℝ)..(2 * π),
      D.indicator (fun w => v (a + circleMap 0 1 θ • w)) w := by
    simp_rw [intervalIntegral.integral_of_le two_pi_pos.le]
    rw [uIoc_of_le two_pi_pos.le] at hfin
    exact hfin.integral_prod_right
  have i2 := integral_mono ((integrable_indicator_iff hDm).2
    (integrableOn_const measure_closedBall_lt_top.ne)) i3 key
  rw [integral_indicator hDm, setIntegral_const, smul_eq_mul, ← sw, ← e0] at i2
  refine le_of_mul_le_mul_left ?_ two_pi_pos
  linarith

/-- The bound at one point only depends on the linear term. -/
theorem HS.growth : ∃ C > 0, ∀ (v : ℂ → ℝ) (A B : ℝ), HS v A B → v (3/2 : ℝ) ≤ C * |A| := by
  set D := closedBall (((3/2 : ℝ)) : ℂ) (1/4) with hD
  have pos : ∀ z ∈ D, 0 < ggc z := fun z hz => by
    rw [hD, mem_closedBall, dist_eq_norm] at hz
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hz)
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      at h1 h2
    have hs : 0 < z.re := by linarith [h1.1]
    have w1 : 1 < z.re ^ 2 + z.im ^ 2 := by nlinarith [h1.1, sq_nonneg z.im]
    have w2 : z.re ^ 2 + z.im ^ 2 < 4 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
    have := ei_pos (z.re ^ 2 + z.im ^ 2); have := bh_pos w1 w2
    unfold ggc gg; positivity
  obtain ⟨z0, hz0, hmin⟩ := (isCompact_closedBall (((3/2 : ℝ)) : ℂ) (1/4)).exists_isMinOn
    ⟨_, mem_closedBall_self (by norm_num)⟩ continuous_ggc.continuousOn
  set c := ggc z0
  have hc : 0 < c := pos z0 hz0
  set V := volume.real (closedBall (0:ℂ) (1/4))
  have hV : 0 < V := by
    refine ENNReal.toReal_pos ?_ measure_closedBall_lt_top.ne
    exact (measure_closedBall_pos volume _ (by norm_num)).ne'
  set G := ∫ z, |ggc z|
  have hG : 0 ≤ G := integral_nonneg fun _ => abs_nonneg _
  refine ⟨2 * G / (V * c) + 1, by positivity, fun v A B h => ?_⟩
  have h1 := h.mean (a := ((3/2 : ℝ) : ℂ)) (r := 1/4) (by norm_num)
  have iv := h.int continuous_ggc ggc_compact
  have h2 : c * ∫ z in D, v z ≤ ∫ z, v z * ggc z := by
    have a1 : c * ∫ z in D, v z ≤ ∫ z in D, v z * ggc z := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on ((h.locInt.integrableOn_isCompact
        (isCompact_closedBall _ _)).const_mul c) iv.integrableOn
        isClosed_closedBall.measurableSet fun z hz => ?_
      have := mul_le_mul_of_nonneg_left (hmin hz) (h.nonneg z)
      dsimp only [c]; linarith
    refine a1.trans (setIntegral_le_integral iv (Eventually.of_forall fun z => ?_))
    rcases le_or_gt z.re 0 with hz | hz
    · simp [h.zero z hz]
    · exact mul_nonneg (h.nonneg z) (gg_nonneg hz.le _)
  have h3 : ∫ z, v z * ggc z ≤ 2 * |A| * G := by
    have lim : Tendsto (fun j : ℕ => (2 * |A| + |B| / 2 ^ j) * G) atTop (𝓝 ((2 * |A| + 0) * G)) := by
      refine (tendsto_const_nhds.add ?_).mul_const G
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
        (by norm_num)).const_mul |B|
      simpa [div_eq_mul_inv] using this
    have := ge_of_tendsto' lim fun j => HS.iter j v B h
    simpa using this
  have h4 : V * c * v (3/2 : ℝ) ≤ 2 * |A| * G := by
    have := mul_le_mul_of_nonneg_left h1 hc.le
    linarith
  have h5 : v (3/2 : ℝ) ≤ 2 * |A| * G / (V * c) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have : 2 * |A| * G / (V * c) = 2 * G / (V * c) * |A| := by ring
  rw [this] at h5
  linarith [abs_nonneg A]

variable {n : ℕ}

/-- **Growth.** Functions of the class `P(K)` satisfy `u(x + iy) ≤ C |x|`. -/
theorem ClassP.growth_re {K : Set (Fin n → ℝ)} (hK : IsOpenConvexCone K)
    {u : (Fin n → ℂ) → EReal} (hu : ClassP K u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Tube K, u z ≤ ((C * ‖reV z‖ : ℝ) : EReal) := by
  classical
  obtain ⟨C, hC, hg⟩ := HS.growth
  obtain ⟨A, B, hAB⟩ := hu.growth
  refine ⟨C * (|A| * √n * (2/3)), by positivity, fun z hz => ?_⟩
  set x := (2/3 : ℝ) • reV z with hx
  set y := imV z
  have hxK : x ∈ K := hK.smul_mem _ (by norm_num) _ hz
  set f : ℂ → (Fin n → ℂ) := fun l => cm 1 x |> fun p => cm Complex.I y + l • p with hf
  have fc : Continuous f := by fun_prop
  have fre : ∀ l : ℂ, reV (f l) = l.re • x := fun l => by ext i; simp [hf, reV]
  have fT : ∀ l : ℂ, 0 < l.re → f l ∈ Tube K := fun l hl => by
    change reV (f l) ∈ K
    rw [fre]; exact hK.smul_mem _ hl _ hxK
  set v : ℂ → ℝ := fun l => if 0 < l.re then max (u (f l)).toReal 0 else 0 with hv
  have hT := isOpen_tube hK.isOpen
  have vm : Measurable v := by
    have h1 := hu.psh.measurable_ext hT
    have h2 : v = fun l => if 0 < l.re then
        max (if f l ∈ Tube K then u (f l) else ⊥ : EReal).toReal 0 else 0 := by
      ext l; simp only [hv]
      split_ifs with h h'
      · rfl
      · exact absurd (fT l h) h'
      · rfl
    rw [h2]
    exact Measurable.ite (measurableSet_lt measurable_const Complex.measurable_re)
      ((((h1.comp fc.measurable).ereal_toReal).max measurable_const)) measurable_const
  have v0 : ∀ l, 0 ≤ v l := fun l => by
    simp only [hv]; split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have vb : ∀ l, v l ≤ |A| * √n * ‖x‖ * ‖l‖ + (|A| * √n * ‖y‖ + |B|) := fun l => by
    simp only [hv]; split_ifs with h
    · refine max_le ?_ (by positivity)
      have h1 := hAB _ (fT l h)
      by_cases hb : u (f l) = ⊥
      · rw [hb, EReal.toReal_bot]; positivity
      rw [← EReal.coe_toReal (hu.psh.lt_top _ (fT l h)).ne hb] at h1
      refine (EReal.coe_le_coe_iff.1 h1).trans ?_
      have h2 : √(∑ i, ‖f l i‖ ^ 2) ≤ √n * ‖f l‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (f l)), ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        calc _ ≤ ∑ _i : Fin n, ‖f l‖ ^ 2 := Finset.sum_le_sum fun i _ => by
              gcongr; exact norm_le_pi_norm _ i
          _ = _ := by simp
      have h3 : ‖f l‖ ≤ ‖y‖ + ‖l‖ * ‖x‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        simp only [hf, Pi.add_apply, Pi.smul_apply, cm_apply, smul_eq_mul, one_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
        gcongr <;> exact norm_le_pi_norm _ i
      calc A * √(∑ i, ‖f l i‖ ^ 2) + B ≤ |A| * (√n * (‖y‖ + ‖l‖ * ‖x‖)) + |B| := by
            gcongr
            · exact le_abs_self A
            · exact h2.trans (by gcongr)
            · exact le_abs_self B
        _ = _ := by ring
    · positivity
  have hs : HS v (|A| * √n * ‖x‖) (|A| * √n * ‖y‖ + |B|) := by
    refine ⟨vm, v0, fun l hl => by simp [hv, hl], vb, fun a w haw => ?_, fun t => ?_⟩
    · have ev : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → v (a + ζ • w) = max (u (f a + ζ • (w • cm 1 x))).toReal 0 :=
        fun ζ hζ => by
          have : f (a + ζ • w) = f a + ζ • (w • cm 1 x) := by
            simp only [hf]; rw [add_smul, smul_eq_mul, mul_smul, add_assoc]
          simp only [hv]; rw [ite_eq_left_of_eq_true _ _ (by simpa using haw ζ hζ), this]
      have ci : CircleIntegrable (fun ζ => v (a + ζ • w)) 0 1 := by
        rw [CircleIntegrable, intervalIntegrable_iff]
        refine Measure.integrableOn_of_bounded (M := |A| * √n * ‖x‖ * (‖a‖ + ‖w‖) +
          (|A| * √n * ‖y‖ + |B|)) (by rw [uIoc]; exact measure_Ioc_lt_top.ne) ?_ ?_
        · exact (vm.comp ((continuous_const.add ((continuous_circleMap 0 1).smul
            continuous_const)).measurable)).aestronglyMeasurable
        · refine Eventually.of_forall fun θ => ?_
          rw [Real.norm_of_nonneg (v0 _)]
          refine (vb _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul]; simp
      refine ⟨ci, ?_⟩
      have h0 : v a = max (u (f a)).toReal 0 := by simpa using ev 0 (by simp)
      have nn : 0 ≤ circleAverage (fun ζ => v (a + ζ • w)) 0 1 := by
        rw [circleAverage, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 two_pi_pos.le)
          (intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => v0 _)
      rw [h0]
      refine max_le ?_ nn
      have hd : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → f a + ζ • (w • cm 1 x) ∈ Tube K := fun ζ hζ => by
        have : f (a + ζ • w) = f a + ζ • (w • cm 1 x) := by
          simp only [hf]; rw [add_smul, smul_eq_mul, mul_smul, add_assoc]
        rw [← this]; exact fT _ (haw ζ hζ)
      obtain h | ⟨_, h2, h3⟩ := hu.psh.submean (f a) (w • cm 1 x) hd
      · rw [h, EReal.toReal_bot]; exact nn
      refine h3.trans ?_
      rw [circleAverage, circleAverage, smul_eq_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 two_pi_pos.le)
      refine intervalIntegral.integral_mono_on two_pi_pos.le h2 ci fun θ _ => ?_
      rw [ev _ (by simp)]
      exact le_max_left _ _
    · refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun s => ha.trans_le (v0 _),
        fun e he => ?_⟩
      have h1 : ∀ᶠ x' in 𝓝[K] (0 : Fin n → ℝ), u (cpx x' (t • x + y)) < ((e : ℝ) : EReal) :=
        eventually_lt_of_limsup_lt ((hu.boundary _).trans_lt (by exact_mod_cast he))
      have h2 : Tendsto (fun s : ℝ => s • x) (𝓝[>] 0) (𝓝[K] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun s : ℝ => s • x) (𝓝 0) (𝓝 ((0:ℝ) • x)) :=
            (continuous_id.smul continuous_const).tendsto 0
          rw [zero_smul] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs using hK.smul_mem _ (mem_Ioi.1 hs) _ hxK
      filter_upwards [h2.eventually h1, self_mem_nhdsWithin] with s hs hs0
      have e1 : f (s + t * Complex.I) = cpx (s • x) (t • x + y) := by
        ext i; apply Complex.ext <;> simp [hf, cpx]; ring
      have hre : 0 < ((s : ℂ) + t * Complex.I).re := by simpa using hs0
      simp only [hv]; rw [ite_eq_left_of_eq_true _ _ (by simpa using hre), e1]
      refine max_lt ?_ he
      by_cases hb : u (cpx (s • x) (t • x + y)) = ⊥
      · rw [hb, EReal.toReal_bot]; exact he
      · rw [← EReal.coe_toReal (hu.psh.lt_top _ (e1 ▸ fT _ hre)).ne hb] at hs
        exact EReal.coe_lt_coe_iff.1 hs
  have h1 := hg v _ _ hs
  have e1 : f ((3/2 : ℝ) : ℂ) = z := by
    ext i; apply Complex.ext
    · simp [hf, hx, reV]; ring
    · simp [hf, hx, y, imV]
  have e2 : v ((3/2 : ℝ) : ℂ) = max (u z).toReal 0 := by
    simp only [hv]; rw [ite_eq_left_of_eq_true _ _ (by simp), e1]
  rw [e2, abs_of_nonneg (by positivity), hx, norm_smul] at h1
  norm_num at h1
  by_cases hb : u z = ⊥
  · rw [hb]; exact bot_le
  rw [← EReal.coe_toReal (hu.psh.lt_top _ hz).ne hb, EReal.coe_le_coe_iff]
  linarith [h1.1]

end BerndtssonZeros
