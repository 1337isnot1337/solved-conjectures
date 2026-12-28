import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Units

/-!
# The algebra `R(K)`, peak points, representing measures and Gleason parts

For `K ⊆ ℂ` the algebra `R(K)` is the closure in `C(K, ℂ)` of the rational functions with poles
outside `K`.  This file contains the definitions and the parts of the general theory of `R(K)`
that the paper takes from the literature, with proofs:

* `isPeakPoint_iff`: a point is a peak point if and only if the unit mass is its only representing
  probability measure;
* `exists_represents_of_not_isPeakPoint`: a point that is not a peak point has a representing
  probability measure without mass at the point;
* `gleasonRel_equivalence`: the Gleason relation is an equivalence relation;
* `exists_common_measures`: two points of one Gleason part have mutually absolutely continuous
  representing measures (Bishop).
-/

open MeasureTheory Polynomial Set Filter Topology

namespace NonPeakPointsFinitePaths

/-- The restrictions to `K` of the rational functions with poles outside `K`. -/
def rationalFunctions (K : Set ℂ) : Subalgebra ℂ C(K, ℂ) where
  carrier := {f | ∃ p q : ℂ[X], (∀ z ∈ K, q.eval z ≠ 0) ∧
    ∀ z : K, f z = p.eval (z : ℂ) / q.eval (z : ℂ)}
  mul_mem' := by
    rintro f g ⟨p, q, hq, hf⟩ ⟨p', q', hq', hg⟩
    refine ⟨p * p', q * q', fun z hz => by simp [hq z hz, hq' z hz], fun z => ?_⟩
    simp [hf, hg, div_mul_div_comm]
  add_mem' := by
    rintro f g ⟨p, q, hq, hf⟩ ⟨p', q', hq', hg⟩
    refine ⟨p * q' + q * p', q * q', fun z hz => by simp [hq z hz, hq' z hz], fun z => ?_⟩
    simp [hf, hg, div_add_div _ _ (hq z z.2) (hq' z z.2)]
  algebraMap_mem' c := ⟨C c, 1, by simp, by simp⟩

/-- The algebra `R(K)` of all limits in `C(K, ℂ)` of rational functions with poles outside `K`.
Here `K` is compact, and the topology of `C(K, ℂ)` is that of uniform convergence. -/
noncomputable def R (K : Set ℂ) [CompactSpace K] : Subalgebra ℂ C(K, ℂ) := (rationalFunctions K).topologicalClosure

/-- `x` is a peak point for `R(K)`. -/
def IsPeakPoint {K : Set ℂ} [CompactSpace K] (x : K) : Prop :=
  ∃ f ∈ R K, f x = 1 ∧ ∀ z : K, z ≠ x → ‖f z‖ < 1

/-- The measure `μ` on `K` represents `x`: `∫ f dμ = f(x)` for all `f ∈ R(K)`. -/
def Represents {K : Set ℂ} [CompactSpace K] (μ : Measure K) (x : K) : Prop :=
  ∀ f ∈ R K, ∫ z, f z ∂μ = f x

/-- `sup {|f(x) - f(y)| : f ∈ R(K), |f| ≤ 1 on K}`. -/
noncomputable def gleasonDist {K : Set ℂ} [CompactSpace K] (x y : K) : ℝ :=
  sSup {r | ∃ f ∈ R K, (∀ z, ‖f z‖ ≤ 1) ∧ r = ‖f x - f y‖}

/-- The relation whose classes are the Gleason parts of `R(K)`. -/
def GleasonRel {K : Set ℂ} [CompactSpace K] (x y : K) : Prop := gleasonDist x y < 2

/-- `P` is a Gleason part of `R(K)`, that is, a class of the relation `GleasonRel`. -/
def IsGleasonPart {K : Set ℂ} [CompactSpace K] (P : Set K) : Prop := ∃ p : K, P = {y | GleasonRel p y}

variable {K : Set ℂ} [CompactSpace K]

lemma rational_mem_R {f : C(K, ℂ)} (p q : ℂ[X]) (hq : ∀ z ∈ K, q.eval z ≠ 0)
    (hf : ∀ z : K, f z = p.eval (z : ℂ) / q.eval (z : ℂ)) : f ∈ R K :=
  Subalgebra.le_topologicalClosure _ ⟨p, q, hq, hf⟩

lemma isClosed_R : IsClosed (R K : Set C(K, ℂ)) := Subalgebra.isClosed_topologicalClosure _

lemma const_mem_R (c : ℂ) : ContinuousMap.const K c ∈ R K := (R K).algebraMap_mem c

lemma smul_real_mem_R {f : C(K, ℂ)} (hf : f ∈ R K) (c : ℝ) : c • f ∈ R K := by
  have := (R K).smul_mem hf (c : ℂ)
  convert this using 1

/-- `R(K)` is inverse closed. -/
lemma exists_inv {f : C(K, ℂ)} (hf : f ∈ R K) (h0 : ∀ z, f z ≠ 0) :
    ∃ g ∈ R K, ∀ z, g z = (f z)⁻¹ := by
  obtain ⟨u, rfl⟩ := (ContinuousMap.isUnit_iff_forall_ne_zero f).2 h0
  refine ⟨Ring.inverse (u : C(K, ℂ)), ?_, fun z => ?_⟩
  · have hc := NormedRing.inverse_continuousAt u
    have hne : (𝓝[(rationalFunctions K : Set C(K, ℂ))] (u : C(K, ℂ))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 hf
    change _ ∈ closure (rationalFunctions K : Set C(K, ℂ))
    have := hne
    refine mem_closure_of_tendsto (b := 𝓝[(rationalFunctions K : Set C(K, ℂ))] (u : C(K, ℂ))) (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Units.nhds u)] with r hr hu
    obtain ⟨p, q, hq, h⟩ := hr
    have hr0 := (ContinuousMap.isUnit_iff_forall_ne_zero r).1 hu
    obtain ⟨v, rfl⟩ := hu
    refine ⟨q, p, fun z hz hp => hr0 ⟨z, hz⟩ (by simp [h, hp]), fun z => ?_⟩
    have h1 : (v : C(K, ℂ)) z * (Ring.inverse (v : C(K, ℂ))) z = 1 := by
      rw [← ContinuousMap.mul_apply, Ring.inverse_unit, Units.mul_inv]; rfl
    rw [← inv_div, ← h]
    exact eq_inv_of_mul_eq_one_right h1
  · have h1 : (u : C(K, ℂ)) z * (Ring.inverse (u : C(K, ℂ))) z = 1 := by
      rw [← ContinuousMap.mul_apply, Ring.inverse_unit, Units.mul_inv]; rfl
    exact eq_inv_of_mul_eq_one_right h1

/-- `R(K)` is closed under the exponential function. -/
lemma exists_exp {f : C(K, ℂ)} (hf : f ∈ R K) :
    ∃ g ∈ R K, ∀ z, g z = Complex.exp (f z) := by
  refine ⟨NormedSpace.exp f, ?_, fun z => ?_⟩
  · exact NormedSpace.exp_mem (s := R K) isClosed_R hf
  · have := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ z)
      (ContinuousEvalConst.continuous_eval_const z) f
    rw [Complex.exp_eq_exp_ℂ]
    exact this

/-- Extension of positive functionals: if `T ≥ 0` on the functions of `R(K)` with non-negative real part, then `T` is given
on `R(K)` by a finite measure.  For a given function `u₀` the measure can be chosen such that
`∫ u₀` is the infimum of `T f` over the `f ∈ R(K)` with `u₀ ≤ Re f`. -/
lemma exists_measure (T : C(K, ℂ) →ₗ[ℝ] ℝ)
    (hT : ∀ f ∈ R K, (∀ z, 0 ≤ (f z).re) → 0 ≤ T f) (u₀ : C(K, ℝ)) :
    ∃ α : Measure K, IsFiniteMeasure α ∧ (∀ f ∈ R K, ∫ z, (f z).re ∂α = T f) ∧
      ∀ ε > 0, ∃ f ∈ R K, (∀ z, u₀ z ≤ (f z).re) ∧ T f < ∫ z, u₀ z ∂α + ε := by
  classical
  let V : C(K, ℝ) → Set ℝ := fun u => {r | ∃ f ∈ R K, (∀ z, u z ≤ (f z).re) ∧ r = T f}
  let N : C(K, ℝ) → ℝ := fun u => sInf (V u)
  have hne : ∀ u, (V u).Nonempty := fun u =>
    ⟨_, ContinuousMap.const K ((‖u‖ : ℝ) : ℂ), const_mem_R _,
      fun z => by simpa using (le_abs_self _).trans (u.norm_coe_le_norm z), rfl⟩
  have hbd : ∀ u, BddBelow (V u) := fun u => by
    refine ⟨- T (ContinuousMap.const K ((‖u‖ : ℝ) : ℂ)), ?_⟩
    rintro r ⟨f, hf, hu, rfl⟩
    have := hT (f + ContinuousMap.const K ((‖u‖ : ℝ) : ℂ)) ((R K).add_mem hf (const_mem_R _))
      (fun z => by
        have h1 := (abs_le.1 (u.norm_coe_le_norm z)).1
        have h2 := hu z
        simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, Complex.add_re,
          Complex.ofReal_re]
        linarith)
    rw [map_add] at this; linarith
  have hle : ∀ u, ∀ f ∈ R K, (∀ z, u z ≤ (f z).re) → N u ≤ T f :=
    fun u f hf h => csInf_le (hbd u) ⟨f, hf, h, rfl⟩
  have hlt : ∀ u, ∀ ε > 0, ∃ f ∈ R K, (∀ z, u z ≤ (f z).re) ∧ T f < N u + ε := fun u ε hε => by
    obtain ⟨r, ⟨f, hf, h, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (hne u) (lt_add_of_pos_right (N u) hε)
    exact ⟨f, hf, h, hr⟩
  have Nadd : ∀ u v, N (u + v) ≤ N u + N v := fun u v => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨f, hf, h, h'⟩ := hlt u (ε / 2) (half_pos hε)
    obtain ⟨g, hg, k, k'⟩ := hlt v (ε / 2) (half_pos hε)
    have := hle (u + v) (f + g) ((R K).add_mem hf hg)
      (fun z => by simpa using add_le_add (h z) (k z))
    rw [map_add] at this; linarith
  have Nsmul' : ∀ c : ℝ, 0 < c → ∀ u, N (c • u) ≤ c * N u := fun c hc u => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨f, hf, h, h'⟩ := hlt u (ε / c) (div_pos hε hc)
    have := hle (c • u) (c • f) (smul_real_mem_R hf c)
      (fun z => by simpa using mul_le_mul_of_nonneg_left (h z) hc.le)
    rw [map_smul, smul_eq_mul] at this
    have h2 := mul_lt_mul_of_pos_left h' hc
    rw [mul_add, mul_div_cancel₀ _ hc.ne'] at h2
    linarith
  have Nsmul : ∀ c : ℝ, 0 < c → ∀ u, N (c • u) = c * N u := fun c hc u => by
    refine le_antisymm (Nsmul' c hc u) ?_
    have := Nsmul' c⁻¹ (inv_pos.2 hc) (c • u)
    rw [inv_smul_smul₀ hc.ne'] at this
    calc c * N u ≤ c * (c⁻¹ * N (c • u)) := mul_le_mul_of_nonneg_left this hc.le
      _ = N (c • u) := by field_simp
  have N0 : N 0 = 0 := by
    have := Nsmul 2 two_pos 0
    rw [smul_zero] at this; linarith
  -- a linear functional below `N` with the value `N u₀` at `u₀`
  have hex : ∃ g : C(K, ℝ) →ₗ[ℝ] ℝ, g u₀ = N u₀ ∧ ∀ u, g u ≤ N u := by
    by_cases hu : u₀ = 0
    · obtain ⟨g, -, hg⟩ := exists_extension_of_le_sublinear (⊥ : C(K, ℝ) →ₗ.[ℝ] ℝ) N Nsmul Nadd
        (by
          rintro ⟨x, hx⟩
          have hx' : x = 0 := (Submodule.mem_bot ℝ).1 hx
          subst hx'
          rw [show (⟨0, hx⟩ : (⊥ : C(K, ℝ) →ₗ.[ℝ] ℝ).domain) = 0 from rfl, LinearPMap.map_zero]
          exact N0.ge)
      exact ⟨g, by rw [hu, map_zero, N0], hg⟩
    · obtain ⟨g, hg1, hg⟩ := exists_extension_of_le_sublinear
        (LinearPMap.mkSpanSingleton (σ := RingHom.id ℝ) u₀ (N u₀) hu) N Nsmul Nadd (by
          rintro ⟨x, hx⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
          rw [LinearPMap.mkSpanSingleton'_apply]
          simp only [RingHom.id_apply, smul_eq_mul]
          rcases lt_trichotomy c 0 with hc | rfl | hc
          · have h1 := Nadd (c • u₀) ((-c) • u₀)
            rw [← add_smul, add_neg_cancel, zero_smul, N0, Nsmul (-c) (neg_pos.2 hc)] at h1
            linarith
          · simp [N0]
          · exact (Nsmul c hc u₀).ge)
      refine ⟨g, ?_, hg⟩
      have := hg1 ⟨u₀, Submodule.mem_span_singleton_self u₀⟩
      rw [LinearPMap.mkSpanSingleton_apply] at this
      exact this
  obtain ⟨g, hg0, hgN⟩ := hex
  have hpos : ∀ u : C(K, ℝ), (∀ z, 0 ≤ u z) → 0 ≤ g u := fun u hu => by
    have h1 := hgN (-u)
    have h2 := hle (-u) 0 (R K).zero_mem (fun z => by simpa using hu z)
    rw [map_neg] at h1; rw [map_zero] at h2; linarith
  let Λ : CompactlySupportedContinuousMap K ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun u => g u.toContinuousMap
      map_add' := fun u v => g.map_add u.toContinuousMap v.toContinuousMap
      map_smul' := fun c u => g.map_smul c u.toContinuousMap
      monotone' := fun u v huv => by
        have := hpos (v.toContinuousMap - u.toContinuousMap) (fun z => sub_nonneg.2 (huv z))
        rw [map_sub] at this
        exact sub_nonneg.1 this }
  have hint : ∀ u : C(K, ℝ), ∫ z, u z ∂(RealRMK.rieszMeasure Λ) = g u := fun u =>
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv u)
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f hf => ?_, fun ε hε => ?_⟩
  · let ref : C(K, ℝ) := ⟨fun z => (f z).re, Complex.continuous_re.comp f.continuous⟩
    refine (hint ref).trans (le_antisymm ?_ ?_)
    · exact (hgN ref).trans (hle _ f hf fun z => le_rfl)
    · have h1 := (hgN (-ref)).trans (hle _ (-f) ((R K).neg_mem hf) fun z => by simp [ref])
      rw [map_neg, map_neg] at h1; linarith
  · rw [hint, hg0]
    exact hlt u₀ ε hε

/-- A finite measure that gives the right real parts is a representing probability measure. -/
lemma represents_of_re {α : Measure K} [IsFiniteMeasure α] {x : K}
    (h : ∀ f ∈ R K, ∫ z, (f z).re ∂α = (f x).re) :
    IsProbabilityMeasure α ∧ Represents α x := by
  have hint : ∀ f : C(K, ℂ), Integrable (fun z => f z) α := fun f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · have h1 := h 1 (R K).one_mem
    simp only [ContinuousMap.one_apply, Complex.one_re, integral_const, smul_eq_mul, mul_one] at h1
    exact ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top α univ)]
              exact (congrArg _ h1).trans ENNReal.ofReal_one⟩
  · intro f hf
    have h1 := Complex.reCLM.integral_comp_comm (hint f)
    have h2 := Complex.imCLM.integral_comp_comm (hint f)
    have h3 := h ((-Complex.I) • f) ((R K).smul_mem hf _)
    have h4 : ∀ w : ℂ, ((-Complex.I) • w).re = w.im := fun w => by simp
    simp only [ContinuousMap.smul_apply, h4] at h3
    exact Complex.ext (h1.symm.trans (h f hf)) (h2.symm.trans h3)

/-- Evaluation of the real part at a point. -/
noncomputable def reEval {K : Set ℂ} (x : K) : C(K, ℂ) →ₗ[ℝ] ℝ where
  toFun f := (f x).re
  map_add' f g := by simp
  map_smul' c f := by simp

omit [CompactSpace K] in
@[simp] lemma reEval_apply (x : K) (f : C(K, ℂ)) : reEval x f = (f x).re := rfl

/-- If the unit mass at `x` is the only representing measure, then `R(K)` contains functions with
prescribed bounds for the modulus and a prescribed value at `x`. -/
lemma exists_bounded {x : K}
    (hx : ∀ μ : Measure K, IsProbabilityMeasure μ → Represents μ x → μ {x} = 1)
    (p : C(K, ℝ)) (hp : ∀ z, 0 < p z) {c : ℝ} (hc : 0 < c) (hcp : c < p x) :
    ∃ g ∈ R K, (∀ z, ‖g z‖ ≤ p z) ∧ g x = c := by
  let u : C(K, ℝ) := ⟨fun z => -Real.log (p z),
    (p.continuous.log fun z => (hp z).ne').neg⟩
  obtain ⟨α, hα, h1, h2⟩ := exists_measure (reEval x) (fun f _ h => h x) u
  obtain ⟨h3, h4⟩ := represents_of_re h1
  have hae : ∀ᵐ z ∂α, z = x := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (measurableSet_singleton x)).2 (hx α h3 h4)
  have hu : ∫ z, u z ∂α = u x := by
    rw [integral_congr_ae (hae.mono fun z hz => by simp only [hz] : _ =ᵐ[α] fun _ => u x)]
    simp
  obtain ⟨f, hf, hfu, hfx⟩ := h2 (Real.log (p x) - Real.log c)
    (sub_pos.2 (Real.log_lt_log hc hcp))
  rw [hu, reEval_apply] at hfx
  have hfx' : (f x).re < -Real.log c := by
    have : u x = -Real.log (p x) := rfl
    linarith
  obtain ⟨g, hg, hgf⟩ := exists_exp ((R K).neg_mem hf)
  have hgx : c < ‖g x‖ := by
    rw [hgf, Complex.norm_exp, ← Real.exp_log hc]
    exact Real.exp_lt_exp.2 (by simp; linarith)
  have hgz : ∀ z, ‖g z‖ ≤ p z := fun z => by
    rw [hgf, Complex.norm_exp, ← Real.exp_log (hp z)]
    refine Real.exp_le_exp.2 ?_
    have : u z = -Real.log (p z) := rfl
    have := hfu z
    simp; linarith
  have hgx0 : g x ≠ 0 := norm_pos_iff.1 (hc.trans hgx)
  refine ⟨((c : ℂ) / g x) • g, (R K).smul_mem hg _, fun z => ?_, by simp [hgx0]⟩
  rw [ContinuousMap.smul_apply, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (hc.trans hgx)).2 hgx.le)).trans (hgz z)

/-- If the unit mass at `x` is the only representing measure, then `x` is a peak point. -/
lemma isPeakPoint_of_unique {x : K}
    (hx : ∀ μ : Measure K, IsProbabilityMeasure μ → Represents μ x → μ {x} = 1) :
    IsPeakPoint x := by
  let p : C(K, ℝ) := ⟨fun z => 1 / (1 + dist z x),
    continuous_const.div (by fun_prop) fun z => by positivity⟩
  have hp : ∀ z, 0 < p z := fun z => by change 0 < 1 / (1 + dist z x); positivity
  have hpx : p x = 1 := by change 1 / (1 + dist x x) = 1; simp
  let A : ℕ → C(K, ℂ) → Prop := fun n s => s ∈ R K ∧ s x = ((1 - (1 / 2) ^ n : ℝ) : ℂ) ∧
    ∀ z, ‖s z‖ ≤ (1 - (1 / 2) ^ (n + 1)) * p z
  have step : ∀ n, ∀ s : {s // A n s}, ∃ t : {t // A (n + 1) t}, ∀ z,
      ‖t.1 z - s.1 z‖ ≤ (1 / 2 : ℝ) ^ n := by
    rintro n ⟨s, hs, hsx, hsz⟩
    have h2 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have h21 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let q : C(K, ℝ) := ⟨fun z => min ((1 - (1 / 2) ^ (n + 2)) * p z - ‖s z‖) ((1 / 2) ^ n),
      by fun_prop⟩
    have hq : ∀ z, 0 < q z := fun z => by
      refine lt_min ?_ h2
      have := hsz z
      have h3 : (1 / 2 : ℝ) ^ (n + 2) * p z < (1 / 2) ^ (n + 1) * p z := by
        refine mul_lt_mul_of_pos_right ?_ (hp z)
        rw [pow_succ _ (n + 1)]
        have : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
        linarith
      nlinarith
    have hsn : ‖s x‖ = 1 - (1 / 2) ^ n := by
      rw [hsx, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hqx : (1 / 2 : ℝ) ^ (n + 1) < q x := by
      refine lt_min ?_ ?_
      · have e1 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
        have e2 : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2) ^ n * (1 / 4) := by rw [pow_add]; norm_num
        rw [hpx, hsn, e1, e2]
        linarith
      · rw [pow_succ]; linarith
    obtain ⟨g, hg, hgz, hgx⟩ := exists_bounded hx q hq (by positivity) hqx
    refine ⟨⟨s + g, (R K).add_mem hs hg, ?_, fun z => ?_⟩, fun z => ?_⟩
    · rw [ContinuousMap.add_apply, hsx, hgx, ← Complex.ofReal_add]
      congr 1; rw [pow_succ]; ring
    · have h3 := (hgz z).trans (min_le_left _ _)
      exact (norm_add_le _ _).trans (by linarith)
    · simpa using (hgz z).trans (min_le_right _ _)
  choose next hnext using step
  let S : (n : ℕ) → {s // A n s} := fun n => Nat.rec
    ⟨0, (R K).zero_mem, by simp, fun z => by have := (hp z).le; simp; linarith⟩ (fun n s => next n s) n
  have hS : ∀ n, dist (S n).1 (S (n + 1)).1 ≤ 2 / 2 / 2 ^ n := fun n => by
    rw [dist_comm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    intro z
    refine (hnext n (S n) z).trans (le_of_eq ?_)
    rw [div_self two_ne_zero, one_div_pow]
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hS)
  have hev : ∀ z, Tendsto (fun n => (S n).1 z) atTop (𝓝 (f z)) := fun z =>
    ((ContinuousEvalConst.continuous_eval_const z).tendsto f).comp hf
  have hpow : ∀ k, Tendsto (fun n : ℕ => (1 : ℝ) - (1 / 2) ^ (n + k)) atTop (𝓝 1) := fun k => by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat k)
    simpa using tendsto_const_nhds.sub this
  refine ⟨f, isClosed_R.mem_of_tendsto hf (Eventually.of_forall fun n => (S n).2.1), ?_, ?_⟩
  · refine tendsto_nhds_unique (hev x) ?_
    simp_rw [fun n => (S n).2.2.1]
    have := (Complex.continuous_ofReal.tendsto 1).comp (hpow 0)
    simpa [Function.comp_def] using this
  · intro z hz
    have h1 : ‖f z‖ ≤ 1 * p z :=
      le_of_tendsto_of_tendsto (hev z).norm ((hpow 1).mul_const (p z))
        (Eventually.of_forall fun n => (S n).2.2.2 z)
    refine h1.trans_lt ?_
    rw [one_mul]
    change 1 / (1 + dist z x) < 1
    have := dist_pos.2 hz
    rw [div_lt_one (by positivity)]; linarith

/-- The mass at the point can be removed from a representing measure. -/
lemma represents_removeMass {x : K} {μ : Measure K} [IsProbabilityMeasure μ] (h : Represents μ x)
    (h1 : μ {x} ≠ 1) :
    ∃ ν : Measure K, IsProbabilityMeasure ν ∧ Represents ν x ∧ ν {x} = 0 ∧
      ν = (μ {x}ᶜ)⁻¹ • μ.restrict {x}ᶜ := by
  have hm : MeasurableSet ({x} : Set K) := measurableSet_singleton x
  have hc : μ {x}ᶜ ≠ 0 := fun h0 => h1 ((prob_compl_eq_zero_iff hm).1 h0)
  have hct : μ {x}ᶜ ≠ ⊤ := measure_ne_top _ _
  refine ⟨_, ⟨?_⟩, fun f hf => ?_, ?_, rfl⟩
  · simp [ENNReal.inv_mul_cancel hc hct]
  · have hint : Integrable (fun z => f z) μ :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 := integral_add_compl hm hint
    rw [h f hf, integral_singleton] at h2
    have h3 : μ.real {x} + μ.real {x}ᶜ = 1 := by rw [measureReal_add_measureReal_compl hm]; simp
    have h4 : μ.real {x}ᶜ ≠ 0 := (ENNReal.toReal_pos hc hct).ne'
    have h5 : ∫ z in {x}ᶜ, f z ∂μ = μ.real {x}ᶜ • f x := by
      rw [← eq_sub_iff_add_eq'] at h2
      rw [h2, eq_sub_iff_add_eq'.2 h3, sub_smul, one_smul]
    rw [integral_smul_measure, h5, ENNReal.toReal_inv, ← measureReal_def, inv_smul_smul₀ h4]
  · simp [Measure.restrict_apply hm]

/-- A point that is not a peak point has a representing probability measure without mass at the
point. -/
theorem exists_represents_of_not_isPeakPoint {x : K} (hx : ¬ IsPeakPoint x) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ Represents μ x ∧ μ {x} = 0 := by
  by_contra hcon
  refine hx (isPeakPoint_of_unique fun μ hμ h => ?_)
  by_contra h1
  obtain ⟨ν, h2, h3, h4, -⟩ := represents_removeMass h h1
  exact hcon ⟨ν, h2, h3, h4⟩

/-- If `x` is a peak point, then the unit mass is the only representing probability measure. -/
lemma measure_singleton_of_isPeakPoint {x : K} (hx : IsPeakPoint x) {μ : Measure K}
    [IsProbabilityMeasure μ] (h : Represents μ x) : μ {x} = 1 := by
  obtain ⟨f, hf, hfx, hf1⟩ := hx
  have hint : Integrable (fun z => f z) μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : Integrable (fun z => (f z).re) μ := hint.re
  have h1 : ∫ z, (f z).re ∂μ = 1 := by
    have h2 := Complex.reCLM.integral_comp_comm hint
    rw [h f hf, hfx] at h2
    exact h2
  have h0 : ∀ z, 0 ≤ 1 - (f z).re := fun z => by
    by_cases hz : z = x
    · rw [hz, hfx]; simp
    · linarith [(Complex.re_le_norm (f z)).trans_lt (hf1 z hz)]
  have h3 : ∫ z, (1 - (f z).re) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) hr, h1]; simp
  rw [integral_eq_zero_iff_of_nonneg h0 ((integrable_const _).sub hr)] at h3
  rw [← prob_compl_eq_zero_iff (measurableSet_singleton x)]
  refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h3)
  have := (Complex.re_le_norm (f z)).trans_lt (hf1 z hz)
  exact fun h4 => by
    have h5 : 1 - (f z).re = 0 := h4
    linarith

/-- A point is a peak point if and only if the unit mass at the point is its only representing
probability measure. -/
theorem isPeakPoint_iff {x : K} : IsPeakPoint x ↔
    ∀ μ : Measure K, IsProbabilityMeasure μ → Represents μ x → μ = Measure.dirac x := by
  refine ⟨fun hx μ _ h => ?_, fun h => isPeakPoint_of_unique fun μ hμ hr => by
    rw [h μ hμ hr]; simp⟩
  have h1 : ∀ᵐ z ∂μ, z = x :=
    (prob_compl_eq_zero_iff (measurableSet_singleton x)).2 (measure_singleton_of_isPeakPoint hx h)
  refine Measure.ext fun s hs => ?_
  rw [Measure.dirac_apply' x hs]
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs]
    refine (prob_compl_eq_zero_iff hs).1
      (measure_mono_null (t := {z | ¬ z = x}) (fun z hz (hzx : z = x) => hz ?_) (ae_iff.1 h1))
    rw [hzx]; exact hxs
  · rw [indicator_of_notMem hxs]
    refine measure_mono_null (t := {z | ¬ z = x}) (fun z hz (hzx : z = x) => hxs ?_) (ae_iff.1 h1)
    rw [← hzx]; exact hz

/-! ### Gleason parts -/

lemma norm_sub_le_gleasonDist {f : C(K, ℂ)} (hf : f ∈ R K) (h1 : ∀ z, ‖f z‖ ≤ 1) (x y : K) :
    ‖f x - f y‖ ≤ gleasonDist x y := by
  refine le_csSup ⟨2, ?_⟩ ⟨f, hf, h1, rfl⟩
  rintro r ⟨g, -, hg, rfl⟩
  exact (norm_sub_le _ _).trans (by linarith [hg x, hg y])

lemma gleasonDist_le {x y : K} {r : ℝ}
    (h : ∀ f ∈ R K, (∀ z, ‖f z‖ ≤ 1) → ‖f x - f y‖ ≤ r) : gleasonDist x y ≤ r := by
  refine csSup_le ⟨_, 0, (R K).zero_mem, by simp, rfl⟩ ?_
  rintro _ ⟨f, hf, h1, rfl⟩
  exact h f hf h1

lemma gleasonDist_comm (x y : K) : gleasonDist x y = gleasonDist y x := by
  unfold gleasonDist
  congr 1; ext r
  constructor <;> rintro ⟨f, hf, h1, rfl⟩ <;> exact ⟨f, hf, h1, norm_sub_rev _ _⟩

/-- Harnack's inequality for two points of the same part. -/
lemma harnack_of_rel {x y : K} (h : GleasonRel x y) :
    ∃ c > 1, ∀ f ∈ R K, (∀ z, 0 ≤ (f z).re) → (f y).re ≤ c * (f x).re := by
  set D := gleasonDist x y with hD
  have hD2 : D < 2 := h
  have hD0 : 0 ≤ D := by
    simpa using norm_sub_le_gleasonDist (R K).zero_mem (by simp) x y
  set k := (2 + D) / (2 - D) with hk
  have hk1 : 1 ≤ k := by rw [hk, le_div_iff₀ (by linarith)]; linarith
  have key : ∀ F ∈ R K, (∀ z, 0 < (F z).re) → (F y).re ≤ k ^ 2 * (F x).re := by
    intro F₀ hF₀ hpos₀
    -- make the value at `x` real
    let F : C(K, ℂ) := F₀ - ContinuousMap.const K (((F₀ x).im : ℂ) * Complex.I)
    have hF : F ∈ R K := (R K).sub_mem hF₀ (const_mem_R _)
    have hre : ∀ z, (F z).re = (F₀ z).re := fun z => by simp [F]
    have hpos : ∀ z, 0 < (F z).re := fun z => by rw [hre]; exact hpos₀ z
    have him : F x = (((F x).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [F]
    rw [← hre, ← hre]
    set a := (F x).re with ha
    set b := (F y).re with hb
    have ha0 : 0 < a := hpos x
    by_contra hcon
    push Not at hcon
    set l := 1 / (k * a) with hl
    have hl0 : 0 < l := by positivity
    have hla : l * a = 1 / k := by rw [hl]; field_simp
    have hlb : k < l * b := by
      rw [hl, one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
      calc k * (k * a) = k ^ 2 * a := by ring
        _ < b := hcon
    let H : C(K, ℂ) := 1 + l • F
    have hH : H ∈ R K := (R K).add_mem (R K).one_mem (smul_real_mem_R hF l)
    have hHz : ∀ z, H z = 1 + l * F z := fun z => by simp [H]
    have hHre : ∀ z, 1 + l * (F z).re ≤ ‖H z‖ := fun z => by
      have := Complex.re_le_norm (H z)
      rw [hHz] at this ⊢
      simpa using this
    have hHpos : ∀ z, 0 < ‖H z‖ := fun z =>
      lt_of_lt_of_le (by have := mul_pos hl0 (hpos z); linarith) (hHre z)
    obtain ⟨g, hg, hgz⟩ := exists_inv hH fun z => norm_pos_iff.1 (hHpos z)
    let G : C(K, ℂ) := (2 : ℝ) • g - 1
    have hG : G ∈ R K := (R K).sub_mem (smul_real_mem_R hg 2) (R K).one_mem
    have hG1 : ∀ z, ‖G z‖ ≤ 1 := fun z => by
      have e : G z = (1 - l * F z) / H z := by
        have : H z ≠ 0 := norm_pos_iff.1 (hHpos z)
        simp only [G, ContinuousMap.sub_apply, ContinuousMap.smul_apply, hgz,
          ContinuousMap.one_apply, Complex.real_smul]
        field_simp
        rw [hHz]; push_cast; ring
      rw [e, norm_div, div_le_one (hHpos z), hHz]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      have := mul_pos hl0 (hpos z)
      simp
      nlinarith
    have h1 := norm_sub_le_gleasonDist hG hG1 x y
    have h2 : G x - G y = 2 * ((H x)⁻¹ - (H y)⁻¹) := by
      simp only [G, ContinuousMap.sub_apply, ContinuousMap.smul_apply, hgz,
          ContinuousMap.one_apply, Complex.real_smul]
      push_cast; ring
    have h3 : ‖(H x)⁻¹‖ = k / (k + 1) := by
      have : H x = ((1 + 1 / k : ℝ) : ℂ) := by
        rw [hHz, him, ← hla]; push_cast; ring
      rw [this, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp
    have h4 : ‖(H y)⁻¹‖ < 1 / (k + 1) := by
      rw [norm_inv, ← one_div]
      refine one_div_lt_one_div_of_lt (by positivity) (lt_of_lt_of_le ?_ (hHre y))
      linarith
    have h5 : 2 * (k / (k + 1) - 1 / (k + 1)) < D := by
      refine lt_of_lt_of_le ?_ h1
      rw [h2, norm_mul]
      have := norm_sub_norm_le (H x)⁻¹ (H y)⁻¹
      rw [h3] at this
      simp only [Complex.norm_ofNat]
      linarith
    have h6 : 2 * (k / (k + 1) - 1 / (k + 1)) = D := by
      have : (2 - D) ≠ 0 := by linarith
      rw [hk]; field_simp; ring
    linarith
  refine ⟨k ^ 2 + 1, by nlinarith, fun f hf h0 => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := key (f + ContinuousMap.const K ((ε / k ^ 2 : ℝ) : ℂ)) ((R K).add_mem hf (const_mem_R _))
    fun z => by
      have h1 : 0 < ε / k ^ 2 := by positivity
      have := h0 z
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, Complex.add_re,
        Complex.ofReal_re]
      linarith
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, Complex.add_re,
        Complex.ofReal_re] at this
  have h1 : 0 < ε / k ^ 2 := by positivity
  have h2 : k ^ 2 * (ε / k ^ 2) = ε := by field_simp
  have := h0 x
  nlinarith

/-- For two points with `|f(x) - f(y)|` large there is a function of modulus at most one with real
part near `1` at `x` and near `-1` at `y`. -/
lemma exists_rotate {f : C(K, ℂ)} (hf : f ∈ R K) (h1 : ∀ z, ‖f z‖ ≤ 1) (x y : K) :
    ∃ g ∈ R K, (∀ z, ‖g z‖ ≤ 1) ∧ (g x).re - (g y).re = ‖f x - f y‖ := by
  by_cases h0 : f x - f y = 0
  · exact ⟨f, hf, h1, by rw [← Complex.sub_re, h0]; simp⟩
  have hn : (‖f x - f y‖ : ℂ) ≠ 0 := by simpa using h0
  refine ⟨((starRingEnd ℂ) (f x - f y) / ‖f x - f y‖) • f, (R K).smul_mem hf _, fun z => ?_, ?_⟩
  · rw [ContinuousMap.smul_apply, norm_smul, norm_div, Complex.norm_conj, Complex.norm_real,
      norm_norm, div_self (norm_ne_zero_iff.2 h0), one_mul]
    exact h1 z
  · rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply, ← Complex.sub_re, ← smul_sub,
      smul_eq_mul, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hn, mul_one,
      Complex.ofReal_re]

lemma rel_of_harnack {x y : K} {c : ℝ} (hc : 0 < c)
    (h : ∀ f ∈ R K, (∀ z, 0 ≤ (f z).re) → (f x).re ≤ c * (f y).re) : GleasonRel x y := by
  refine lt_of_le_of_lt (gleasonDist_le (r := 2 * (1 - 1 / c)) fun f hf h1 => ?_) ?_
  · obtain ⟨g, hg, hg1, hgd⟩ := exists_rotate hf h1 x y
    have h2 := h (1 + g) ((R K).add_mem (R K).one_mem hg) fun z => by
      have := (abs_le.1 ((Complex.abs_re_le_norm (g z)).trans (hg1 z))).1
      simp; linarith
    have h3 := (abs_le.1 ((Complex.abs_re_le_norm (g x)).trans (hg1 x))).2
    simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, Complex.add_re,
      Complex.one_re] at h2
    rw [← hgd]
    have h4 : (1 + (g x).re) / c ≤ 1 + (g y).re := by rw [div_le_iff₀ hc]; linarith
    have h5 : -1 ≤ (g y).re := (abs_le.1 ((Complex.abs_re_le_norm (g y)).trans (hg1 y))).1
    have h6 : (1 : ℝ) / c * c = 1 := by field_simp
    have h7 : (1 + (g x).re) / c = 1 / c + 1 / c * (g x).re := by ring
    by_cases hc1 : 1 / c ≤ 1
    · nlinarith
    · push Not at hc1
      -- the inequality for constants shows that `c ≥ 1`
      have := h 1 (R K).one_mem (by simp)
      simp only [ContinuousMap.one_apply, Complex.one_re, mul_one] at this
      exact absurd ((div_le_one hc).2 this) (not_le.2 hc1)
  · have : 0 < 1 / c := by positivity
    linarith

/-- The Gleason relation is an equivalence relation. -/
theorem gleasonRel_equivalence : Equivalence (GleasonRel (K := K)) where
  refl x := rel_of_harnack one_pos fun f _ _ => by simp
  symm {x y} h := by rw [GleasonRel, gleasonDist_comm]; exact h
  trans {x y z} h h' := by
    obtain ⟨c, hc, H⟩ := harnack_of_rel h
    obtain ⟨d, hd, H'⟩ := harnack_of_rel h'
    rw [GleasonRel, gleasonDist_comm]
    refine rel_of_harnack (c := d * c) (by positivity) fun f hf h0 => (H' f hf h0).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (H f hf h0) (by linarith)

/-- Two points in different parts are separated by functions with modulus at most one. -/
lemma exists_of_not_rel {x y : K} (h : ¬ GleasonRel x y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f ∈ R K, (∀ z, ‖f z‖ ≤ 1) ∧ 1 - δ < (f x).re ∧ (f y).re < -1 + δ := by
  have h2 : 2 - δ < gleasonDist x y := by
    have : 2 ≤ gleasonDist x y := not_lt.1 h
    linarith
  have hne : {r | ∃ f ∈ R K, (∀ z, ‖f z‖ ≤ 1) ∧ r = ‖f x - f y‖}.Nonempty :=
    ⟨_, 0, (R K).zero_mem, by simp, rfl⟩
  obtain ⟨_, ⟨f, hf, h1, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne h2
  obtain ⟨g, hg, hg1, hgd⟩ := exists_rotate hf h1 x y
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm (g x)).trans (hg1 x))).2
  have h4 := (abs_le.1 ((Complex.abs_re_le_norm (g y)).trans (hg1 y))).1
  exact ⟨g, hg, hg1, by linarith, by linarith⟩

/-- Bishop's theorem: two points of the same part have mutually absolutely continuous representing
probability measures. -/
theorem exists_common_measures {x y : K} (h : GleasonRel x y) :
    ∃ μ ν : Measure K, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Represents μ x ∧ Represents ν y ∧ μ ≪ ν ∧ ν ≪ μ := by
  obtain ⟨c₁, hc₁, H₁⟩ := harnack_of_rel h
  obtain ⟨c₂, hc₂, H₂⟩ := harnack_of_rel (gleasonRel_equivalence.symm h)
  set c := max c₁ c₂
  have hc : 1 < c := lt_max_of_lt_left hc₁
  have T : ∀ a b : K, (∀ f ∈ R K, (∀ z, 0 ≤ (f z).re) → (f b).re ≤ c * (f a).re) →
      ∃ α : Measure K, IsFiniteMeasure α ∧
        ∀ f ∈ R K, ∫ z, (f z).re ∂α = c * (f a).re - (f b).re := fun a b hab => by
    obtain ⟨α, h1, h2, -⟩ := exists_measure (c • reEval a - reEval b)
      (fun f hf h0 => by simpa using hab f hf h0) 0
    exact ⟨α, h1, fun f hf => by simpa using h2 f hf⟩
  obtain ⟨α, hα, hαi⟩ := T x y fun f hf h0 =>
    (H₁ f hf h0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 x))
  obtain ⟨β, hβ, hβi⟩ := T y x fun f hf h0 =>
    (H₂ f hf h0).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 y))
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  let e : NNReal := ⟨(c ^ 2 - 1)⁻¹, (inv_pos.2 hc2).le⟩
  let d : NNReal := ⟨c, by linarith⟩
  have he : e ≠ 0 := fun h => (inv_pos.2 hc2).ne' (congrArg NNReal.toReal h)
  have hd : d ≠ 0 := fun h => by have := congrArg NNReal.toReal h; change c = 0 at this; linarith
  have M : ∀ (a b : K) (σ τ : Measure K), IsFiniteMeasure σ → IsFiniteMeasure τ →
      (∀ f ∈ R K, ∫ z, (f z).re ∂σ = c * (f a).re - (f b).re) →
      (∀ f ∈ R K, ∫ z, (f z).re ∂τ = c * (f b).re - (f a).re) →
      IsProbabilityMeasure (e • (d • σ + τ)) ∧ Represents (e • (d • σ + τ)) a := by
    intro a b σ τ _ _ h1 h2
    refine represents_of_re fun f hf => ?_
    have hint : ∀ ρ : Measure K, IsFiniteMeasure ρ → Integrable (fun z => (f z).re) ρ := fun ρ _ =>
      (Complex.continuous_re.comp f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_smul_nnreal_measure, integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
      integral_smul_nnreal_measure, h1 f hf, h2 f hf]
    change (c ^ 2 - 1)⁻¹ * (c * _ + _) = _
    field_simp; ring
  obtain ⟨p1, r1⟩ := M x y α β hα hβ hαi hβi
  obtain ⟨p2, r2⟩ := M y x β α hβ hα hβi hαi
  have ac : ∀ σ τ : Measure K, e • (d • σ + τ) ≪ e • (d • τ + σ) := fun σ τ => by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    simp only [Measure.smul_apply, Measure.add_apply, smul_add, add_eq_zero, smul_eq_zero, he, hd,
      false_or] at hs ⊢
    exact ⟨hs.2, hs.1⟩
  exact ⟨_, _, p1, p2, r1, r2, ac α β, ac β α⟩

/-- A Gleason part is a Borel set. -/
theorem IsGleasonPart.measurableSet {P : Set K} (hP : IsGleasonPart P) : MeasurableSet P := by
  obtain ⟨p, rfl⟩ := hP
  have : {y | GleasonRel p y} = ⋃ n : ℕ, ⋂ f ∈ {f : C(K, ℂ) | f ∈ R K ∧ ∀ z, ‖f z‖ ≤ 1},
      {y | ‖f p - f y‖ ≤ 2 - 1 / ((n : ℝ) + 1)} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨n, fun f hf => (norm_sub_le_gleasonDist hf.1 hf.2 p y).trans (by linarith)⟩
    · rintro ⟨n, hn⟩
      refine lt_of_le_of_lt (gleasonDist_le fun f hf h1 => hn f ⟨hf, h1⟩) ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [this]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  refine isClosed_biInter fun f _ => isClosed_le ?_ continuous_const
  exact (continuous_const.sub f.continuous).norm

end NonPeakPointsFinitePaths
