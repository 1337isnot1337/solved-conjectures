module

public import Conjectures.PereiraPloskerTrumping.Dirichlet
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.HalfPlane

/-! # The conjecture of Pereira and Plosker, with the meaning of a simple zero explicit -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PereiraPloskerTrumping

/-- The closed half-plane `Re s ≥ 1`. -/
def closedHalfPlane : Set ℂ := {s | 1 ≤ s.re}

namespace GenDirichlet

variable (Z : GenDirichlet)

/-- The value at a complex argument. -/
noncomputable def evalC (s : ℂ) : ℂ := ∑' n, (Z.coeff n : ℂ) * Complex.exp (-(Z.expo n * s))

lemma evalC_ofReal (s : ℝ) : Z.evalC s = Z.eval s := by
  rw [evalC, eval, Complex.ofReal_tsum]
  exact tsum_congr fun n => by push_cast; ring_nf

/-- Absolute convergence on the closed half-plane `Re s ≥ 1`. -/
lemma summable_evalC {s : ℂ} (hs : s ∈ closedHalfPlane) :
    Summable fun n => ‖(Z.coeff n : ℂ) * Complex.exp (-(Z.expo n * s))‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) Z.summable
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
  have hs : 1 ≤ s.re := hs
  simp only [Complex.neg_re, Complex.re_ofReal_mul]
  nlinarith [Z.nonneg n]

/-- A simple zero at `1` in the sense of a nonzero derivative from the closed half-plane. -/
def SimpleZeroFromHalfPlane : Prop :=
  Z.evalC 1 = 0 ∧ ∃ d : ℂ, d ≠ 0 ∧ HasDerivWithinAt Z.evalC d closedHalfPlane 1

/-- A simple zero at `1` of a holomorphic function near `1` extending `Z` from the closed
half-plane. -/
def SimpleZeroOfExtension : Prop :=
  Z.evalC 1 = 0 ∧ ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ deriv G 1 ≠ 0 ∧
    ∀ᶠ s in 𝓝[closedHalfPlane] 1, Z.evalC s = G s

end GenDirichlet

/-- **Conjecture 1 of Pereira and Plosker**, relative to a reading `SimpleZero` of the phrase
"simple zero at `1`".  `Z` has positive strictly increasing exponents and converges absolutely on
`Re s ≥ 1`.  The claim is that positivity of `Z` on `(1, ∞)` is equivalent to the existence of a
nonzero positive-coefficient series `B` with the same convergence for which
`Z(s) B(s) / (s (s - 1))` is completely monotone on `(1, ∞)`. -/
def PereiraPloskerConjecture (SimpleZero : GenDirichlet → Prop) : Prop :=
  ∀ Z : GenDirichlet, (∀ n, 0 < Z.expo n) → SimpleZero Z →
    ((∀ s : ℝ, 1 < s → 0 < Z.eval s) ↔ Z.HasPositiveMultiplier)

namespace GenDirichlet

variable (Z : GenDirichlet)

/-- A derivative from the half-plane gives a real slope along the real axis. -/
lemma slope_of_hasDerivWithinAt (h1 : Z.evalC 1 = 0) {d : ℂ}
    (hd : HasDerivWithinAt Z.evalC d closedHalfPlane 1) :
    Z.eval 1 = 0 ∧ Tendsto (fun u => (Z.eval (1 + u) - Z.eval 1) / u) (𝓝[>] 0) (𝓝 d.re) ∧
      (d.re : ℂ) = d := by
  have e1 : Z.eval 1 = 0 := by
    have := Z.evalC_ofReal 1
    rw [Complex.ofReal_one, h1] at this
    exact_mod_cast this.symm
  have hc : HasDerivWithinAt (fun u : ℝ => Z.evalC (1 + u)) d (Ici 0) 0 := by
    have hin : HasDerivWithinAt (fun u : ℝ => (1 : ℂ) + u) 1 (Ici 0) 0 :=
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add 1).hasDerivWithinAt
    have hmaps : MapsTo (fun u : ℝ => (1 : ℂ) + u) (Ici 0) closedHalfPlane := fun u hu => by
      have hu : 0 ≤ u := hu
      simp only [closedHalfPlane, mem_ofPred_eq, Complex.add_re, Complex.one_re, Complex.ofReal_re]
      linarith
    have := HasDerivWithinAt.comp (h₂ := Z.evalC) (h := fun u : ℝ => (1 : ℂ) + u) (h₂' := d)
      (h' := 1) (0 : ℝ) (by simpa using hd) hin hmaps
    rw [mul_one] at this
    exact this
  have hs := hasDerivWithinAt_iff_tendsto_slope.1 hc
  have hs' := hs.mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from
    fun u hu => ⟨le_of_lt hu, ne_of_gt hu⟩))
  have hC : Tendsto (fun u : ℝ => (((Z.eval (1 + u) - Z.eval 1) / u : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 d) := by
    refine hs'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have := Z.evalC_ofReal (1 + u)
    push_cast at this
    rw [slope_def_module]
    simp only [Complex.ofReal_zero, add_zero, sub_zero, h1, e1, this]
    rw [Complex.real_smul]; push_cast; ring
  have hR := (Complex.continuous_re.tendsto d).comp hC
  have hI := (Complex.continuous_im.tendsto d).comp hC
  have hR' : Tendsto (fun u => (Z.eval (1 + u) - Z.eval 1) / u) (𝓝[>] 0) (𝓝 d.re) := hR
  have him : d.im = 0 := by
    refine tendsto_nhds_unique hI ?_
    refine tendsto_const_nhds.congr fun u => ?_
    exact (Complex.ofReal_im _).symm
  exact ⟨e1, hR', Complex.ext (by simp) (by simp [him])⟩

/-- Under the half-plane reading, a multiplier exists exactly when the cumulative sum is
integrable, for series positive on `(1, ∞)`. -/
theorem multiplier_iff_integrable (h : Z.SimpleZeroFromHalfPlane) :
    Z.HasPositiveMultiplier ↔
      (∀ s : ℝ, 1 < s → 0 < Z.eval s) ∧ IntegrableOn Z.cumulative (Ioi 0) := by
  obtain ⟨h1, d, hd0, hd⟩ := h
  obtain ⟨e1, hs, hre⟩ := Z.slope_of_hasDerivWithinAt h1 hd
  have hr0 : d.re ≠ 0 := fun h => hd0 (by rw [← hre, h, Complex.ofReal_zero])
  have hne : ∃ n, Z.coeff n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ s, Z.eval s = 0 := fun s => by simp [eval, hcon]
    simp only [hz, sub_self, zero_div] at hs
    exact hr0 (tendsto_nhds_unique hs tendsto_const_nhds)
  rw [Z.hasPositiveMultiplier_iff hne hs e1]
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, lt_of_le_of_ne ?_ hr0.symm, h.2⟩⟩
  refine ge_of_tendsto hs ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu : 0 < u := hu
  rw [e1, sub_zero]
  exact div_nonneg (h.1 _ (by linarith)).le hu.le

lemma SimpleZeroOfExtension.fromHalfPlane {Z : GenDirichlet} (h : Z.SimpleZeroOfExtension) :
    Z.SimpleZeroFromHalfPlane := by
  obtain ⟨h1, G, hG, hG', he⟩ := h
  refine ⟨h1, deriv G 1, hG', ?_⟩
  exact hG.differentiableAt.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq he
    (he.self_of_nhdsWithin (by simp [closedHalfPlane]))

/-! ### Termwise differentiation on the closed half-plane -/

/-- The partial sums of the differentiated series. -/
noncomputable def derivPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, -(Z.expo n : ℂ) * (Z.coeff n * Complex.exp (-(Z.expo n * s)))

lemma continuousOn_evalC : ContinuousOn Z.evalC closedHalfPlane := by
  refine continuousOn_tsum (u := fun n => |Z.coeff n| * Real.exp (-Z.expo n))
    (fun n => by fun_prop) Z.summable fun n s hs => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
  have hs : 1 ≤ s.re := hs
  simp only [Complex.neg_re, Complex.re_ofReal_mul]
  nlinarith [Z.nonneg n]

/-- If the differentiated series converges uniformly on the closed half-plane, its sum is the
derivative of `Z` from the closed half-plane at every point, boundary included. -/
theorem hasDerivWithinAt_of_uniform {g : ℂ → ℂ}
    (hg : TendstoUniformlyOn Z.derivPartial g atTop closedHalfPlane) :
    ContinuousOn g closedHalfPlane ∧
      ∀ s ∈ closedHalfPlane, HasDerivWithinAt Z.evalC (g s) closedHalfPlane s := by
  have hcont : ContinuousOn g closedHalfPlane := hg.continuousOn (Frequently.of_forall fun N => by
    unfold derivPartial; fun_prop)
  refine ⟨hcont, fun s hs => ?_⟩
  set O : Set ℂ := {s | 1 < s.re} with hO
  have hOo : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  have hsub : O ⊆ closedHalfPlane := fun s (hs : 1 < s.re) => le_of_lt hs
  have hcl : closure O = closedHalfPlane := Complex.closure_setOfPred_lt_re 1
  have hint : ∀ s ∈ O, HasDerivAt Z.evalC (g s) s := by
    intro s hs
    refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) hOo (hg.mono hsub)
      (f := fun N s => ∑ n ∈ Finset.range N, (Z.coeff n : ℂ) * Complex.exp (-(Z.expo n * s)))
      (Eventually.of_forall fun N s _ => ?_) (fun s hs => ?_) hs
    · unfold derivPartial
      refine HasDerivAt.fun_sum fun n _ => ?_
      have h1 : HasDerivAt (fun s : ℂ => -((Z.expo n : ℂ) * s)) (-(Z.expo n : ℂ)) s := by
        have := ((hasDerivAt_id s).const_mul (Z.expo n : ℂ)).neg
        rw [mul_one] at this; exact this
      exact ((h1.cexp).const_mul (Z.coeff n : ℂ)).congr_deriv (by ring)
    · exact (Z.summable_evalC (hsub hs)).of_norm.hasSum.tendsto_sum_nat
  have hF := hasFDerivWithinAt_closure_of_tendsto_fderiv (f := Z.evalC) (s := O) (x := s)
    (f' := (ContinuousLinearMap.toSpanSingleton ℂ (g s)).restrictScalars ℝ)
    (fun z hz => ((hint z hz).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
    (convex_halfSpace_re_gt 1) hOo
    (fun z hz => by rw [hcl] at hz; exact ((Z.continuousOn_evalC z hz).mono hsub)) ?_
  · rw [hcl] at hF
    exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 (hF.of_restrictScalars ℝ rfl)
  · have h1 : Tendsto g (𝓝[O] s) (𝓝 (g s)) := (hcont s hs).mono_left (nhdsWithin_mono _ hsub)
    have h2 : Continuous fun z : ℂ =>
        (ContinuousLinearMap.toSpanSingleton ℂ z).restrictScalars ℝ := by
      have h3 : Continuous fun z : ℂ => ContinuousLinearMap.toSpanSingleton ℂ z :=
        (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).continuous
      exact (ContinuousLinearMap.continuous_restrictScalars ℝ).comp h3
    refine ((h2.tendsto _).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((hint z hz).hasFDerivAt.restrictScalars ℝ).fderiv.symm

end GenDirichlet

end PereiraPloskerTrumping
