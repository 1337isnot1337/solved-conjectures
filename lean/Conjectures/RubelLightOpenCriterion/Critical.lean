import Conjectures.RubelLightOpenCriterion.Extension
import Conjectures.RubelLightOpenCriterion.Weierstrass
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Critical values of a real analytic function are locally isolated

Let `v` be real analytic at `q`. Then `v p = v q` for all critical points `p` of `v` close to `q`.

For the proof, suppose that there are critical points `p` arbitrarily close to `q` with `v p ≠ v q`.
An ultrafilter on these points gives a generalised point `x` infinitely close to `q`, and the values
at `x` of the functions that are analytic at `q` generate a subfield of the ultrapower of `ℝ`. By
induction on the dimension, an element of this field that is annihilated by all derivations that
satisfy the chain rule at `x` is a real number. The induction step uses Weierstrass division. The
value of `v` at `x` is such an element, so it is a real number, which has to be `v q`.
-/

open Filter Topology Polynomial

namespace RubelLightOpenCriterion

section Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero germ is nonzero on some line through the origin. -/
lemma exists_line {g : E → ℝ} (hg : AnalyticAt ℝ g 0) (hne : ¬ ∀ᶠ v in 𝓝 0, g v = 0) :
    ∃ e : E, ¬ ∀ᶠ t : ℝ in 𝓝 0, g (t • e) = 0 := by
  by_contra! h
  apply hne
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 hg.eventually_analyticAt
  refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun v hv ↦ ?_⟩
  let s : Set ℝ := (fun t : ℝ ↦ t • v) ⁻¹' Metric.ball 0 r
  have hs : Convex ℝ s :=
    (convex_ball (0 : E) r).is_linear_preimage (IsLinearMap.mk (by intros; simp [add_smul])
      (by intros; simp [mul_smul]))
  have ha : AnalyticOnNhd ℝ (fun t : ℝ ↦ g (t • v)) s := by
    intro t ht
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ t • v) t := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.fun_comp (g := g) (f := fun t : ℝ ↦ t • v) (hr' _ ht) h1
  have h0 : (0 : ℝ) ∈ s := by simpa [s] using hr
  have h1 : (1 : ℝ) ∈ s := by simpa [s] using hv
  simpa using ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hs.isPreconnected h0 (h v) h1

lemma not_eventually_monic (m : ℕ) (c : ℕ → ℝ) :
    ¬ ∀ᶠ z : ℝ in 𝓝 0, z ^ m - ∑ i ∈ Finset.range m, c i * z ^ i = 0 := by
  intro h
  let P : ℝ[X] := X ^ m - ∑ i ∈ Finset.range m, C (c i) * X ^ i
  have hP : P.Monic := by
    refine monic_X_pow_sub ?_
    rw [Finset.sum_range]
    exact degree_sum_fin_lt _
  refine hP.ne_zero (eq_zero_of_infinite_isRoot P ((infinite_of_mem_nhds (0 : ℝ) h).mono ?_))
  intro z hz
  simpa [P, IsRoot, eval_finsetSum] using hz

/-- **Weierstrass preparation and division** in linear coordinates adapted to `g`. -/
theorem exists_preparation [FiniteDimensional ℝ E] {g : E → ℝ} (hg : AnalyticAt ℝ g 0)
    (hg0 : g 0 = 0) (hne : ¬ ∀ᶠ v in 𝓝 0, g v = 0) :
    ∃ (F : Submodule ℝ E) (T : E ≃L[ℝ] ℝ × F), Module.finrank ℝ F < Module.finrank ℝ E ∧
      ∃ (m M : ℕ) (c : ℕ → F → ℝ) (q₀ W : E → ℝ), (∀ i, AnalyticAt ℝ (c i) 0) ∧
        AnalyticAt ℝ q₀ 0 ∧
        (∀ v, W v = (T v).1 ^ m - ∑ i ∈ Finset.range m, c i (T v).2 * (T v).1 ^ i) ∧
        (∀ᶠ v in 𝓝 0, W v = g v * q₀ v) ∧
        ∀ f : E → ℝ, AnalyticAt ℝ f 0 → ∃ (q : E → ℝ) (r : ℕ → F → ℝ), AnalyticAt ℝ q 0 ∧
          (∀ i, AnalyticAt ℝ (r i) 0) ∧
          ∀ᶠ v in 𝓝 0, f v = W v * q v + ∑ i ∈ Finset.range M, r i (T v).2 * (T v).1 ^ i := by
  obtain ⟨e, he⟩ := exists_line hg hne
  have he0 : e ≠ 0 := by
    rintro rfl
    exact he (by simp [hg0])
  obtain ⟨ζ, hζ⟩ := SeparatingDual.exists_eq_one (R := ℝ) he0
  let s : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ e
  have hs : Function.RightInverse s ζ := fun t ↦ by simp [s, hζ]
  let F : Submodule ℝ E := ζ.ker
  let T : E ≃L[ℝ] ℝ × F := ContinuousLinearEquiv.equivOfRightInverse ζ s hs
  have hTs : ∀ t : ℝ, T.symm (t, 0) = t • e := fun t ↦ by
    change s t + ((0 : F) : E) = t • e
    simp [s]
  have hcomp : ∀ {f : E → ℝ}, AnalyticAt ℝ f 0 → AnalyticAt ℝ (fun p ↦ f (T.symm p)) 0 := by
    intro f hf
    refine AnalyticAt.fun_comp (g := f) (f := fun p ↦ T.symm p) (by simpa using hf) ?_
    exact T.symm.toContinuousLinearMap.analyticAt 0
  have hcomp' : ∀ {f : ℝ × F → ℝ}, AnalyticAt ℝ f 0 → AnalyticAt ℝ (fun p ↦ f (T p)) 0 := by
    intro f hf
    refine AnalyticAt.fun_comp (g := f) (f := fun p ↦ T p) (by simpa using hf) ?_
    exact T.toContinuousLinearMap.analyticAt 0
  have hT0 : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  obtain ⟨m, hm⟩ := weierstrass_division (hcomp hg) (by simpa only [hTs] using he)
  have hfst : AnalyticAt ℝ (fun p : ℝ × F ↦ p.1) 0 := analyticAt_fst
  obtain ⟨q₀, c, hq₀, hc, hc'⟩ := hm (fun p ↦ p.1 ^ m) (hfst.pow m)
  let V : ℝ × F → ℝ := fun p ↦ p.1 ^ m - ∑ i ∈ Finset.range m, c i p.2 * p.1 ^ i
  have hV : AnalyticAt ℝ V 0 := by
    refine (hfst.pow m).sub (Finset.analyticAt_fun_sum _ fun i _ ↦ ?_)
    exact (AnalyticAt.fun_comp (g := c i) (f := fun p : ℝ × F ↦ p.2) (hc i) analyticAt_snd).mul
      (hfst.pow i)
  obtain ⟨M, hM⟩ := weierstrass_division hV (not_eventually_monic m fun i ↦ c i 0)
  refine ⟨F, T, ?_, m, M, c, fun v ↦ q₀ (T v), fun v ↦ V (T v), hc, hcomp' hq₀, fun v ↦ rfl,
    ?_, fun f hf ↦ ?_⟩
  · rw [T.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
    omega
  · filter_upwards [hT0.eventually hc'] with v hv
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hv
    simp only [V]
    linarith
  · obtain ⟨q, r, hq, hr, h⟩ := hM _ (hcomp hf)
    refine ⟨fun v ↦ q (T v), r, hcomp' hq, hr, ?_⟩
    filter_upwards [hT0.eventually h] with v hv
    simpa using hv

end Division

section Germ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type} {l : Ultrafilter α}

/-- The value of `f` at the generalised point given by the family `x`, in the ultrapower of the
real numbers. -/
def ev (l : Ultrafilter α) (x : α → E) (f : E → ℝ) : Germ (l : Filter α) ℝ :=
  ((fun j ↦ f (x j) : α → ℝ) : Germ (l : Filter α) ℝ)

/-- The directional derivative of `f`. -/
noncomputable def pd (v : E) (f : E → ℝ) : E → ℝ := fun p ↦ fderiv ℝ f p v

omit [NormedSpace ℝ E] in
lemma ev_congr {x : α → E} (hx : Tendsto x l (𝓝 0)) {f g : E → ℝ} (h : f =ᶠ[𝓝 0] g) :
    ev l x f = ev l x g := Germ.coe_eq.2 (hx.eventually h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma ev_add (x : α → E) (f g : E → ℝ) : ev l x (f + g) = ev l x f + ev l x g := rfl
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma ev_sub (x : α → E) (f g : E → ℝ) : ev l x (f - g) = ev l x f - ev l x g := rfl
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma ev_mul (x : α → E) (f g : E → ℝ) : ev l x (f * g) = ev l x f * ev l x g := rfl

lemma analyticAt_pd {f : E → ℝ} (hf : AnalyticAt ℝ f 0) (v : E) : AnalyticAt ℝ (pd v f) 0 :=
  analyticAt_clm_apply hf.fderiv analyticAt_const

lemma pd_congr {f g : E → ℝ} (h : f =ᶠ[𝓝 0] g) (v : E) : pd v f =ᶠ[𝓝 0] pd v g :=
  (h.fderiv (𝕜 := ℝ)).mono fun p hp ↦ by simp only [pd, hp]

lemma pd_add {f g : E → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (v : E) :
    pd v (f + g) =ᶠ[𝓝 0] pd v f + pd v g := by
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with p h1 h2
  simp [pd, fderiv_add h1.differentiableAt h2.differentiableAt]

lemma pd_mul {f g : E → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (v : E) :
    pd v (f * g) =ᶠ[𝓝 0] f * pd v g + g * pd v f := by
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with p h1 h2
  simp [pd, fderiv_mul h1.differentiableAt h2.differentiableAt]

/-- The ring of the values at `x` of all functions that are analytic at the origin. -/
def valueRing (l : Ultrafilter α) (x : α → E) : Subring (Germ (l : Filter α) ℝ) where
  carrier := {a | ∃ f : E → ℝ, AnalyticAt ℝ f 0 ∧ ev l x f = a}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩
  one_mem' := ⟨fun _ ↦ 1, analyticAt_const, rfl⟩
  zero_mem' := ⟨fun _ ↦ 0, analyticAt_const, rfl⟩

/-- The field generated by the values at `x` of all functions that are analytic at the origin. -/
noncomputable def valueField (l : Ultrafilter α) (x : α → E) : Subfield (Germ (l : Filter α) ℝ) :=
  Subfield.closure (valueRing l x)

lemma ev_mem (x : α → E) {f : E → ℝ} (hf : AnalyticAt ℝ f 0) : ev l x f ∈ valueField l x :=
  Subfield.subset_closure ⟨f, hf, rfl⟩

/-- The formal expression `∑ i, (∂ f / ∂ e i) (x) * w i`. -/
noncomputable def chain (x : α → E) {ι : Type} [Fintype ι] (e : ι → E)
    (w : ι → Germ (l : Filter α) ℝ) (f : E → ℝ) : Germ (l : Filter α) ℝ :=
  ∑ i, ev l x (pd (e i) f) * w i

section Chain

variable {x : α → E} (hx : Tendsto x l (𝓝 0)) {ι : Type} [Fintype ι] (e : ι → E)
  (w : ι → Germ (l : Filter α) ℝ)

include hx

lemma chain_congr {f g : E → ℝ} (h : f =ᶠ[𝓝 0] g) : chain x e w f = chain x e w g :=
  Finset.sum_congr rfl fun i _ ↦ by rw [ev_congr hx (pd_congr h (e i))]

lemma chain_add {f g : E → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    chain x e w (f + g) = chain x e w f + chain x e w g := by
  simp only [chain, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ev_congr hx (pd_add hf hg (e i)), ev_add, add_mul]

lemma chain_mul {f g : E → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    chain x e w (f * g) = ev l x f * chain x e w g + ev l x g * chain x e w f := by
  simp only [chain, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ev_congr hx (pd_mul hf hg (e i)), ev_add, ev_mul, ev_mul]
  ring

end Chain

/-- A derivation of the ultrapower that satisfies the chain rule for analytic functions at `x`. -/
def IsAnalyticDerivation (x : α → E)
    (D : Derivation ℤ (Germ (l : Filter α) ℝ) (Germ (l : Filter α) ℝ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : ι → E) (w : ι → Germ (l : Filter α) ℝ),
    (∀ i, w i ∈ valueField l x) ∧ ∀ f, AnalyticAt ℝ f 0 → D (ev l x f) = chain x e w f

lemma IsAnalyticDerivation.mem {x : α → E}
    {D : Derivation ℤ (Germ (l : Filter α) ℝ) (Germ (l : Filter α) ℝ)}
    (hD : IsAnalyticDerivation x D) : ∀ c ∈ valueField l x, D c ∈ valueField l x := by
  obtain ⟨ι, _, e, w, hw, h⟩ := hD
  intro c hc
  induction hc using Subfield.closure_induction with
  | mem c hc =>
    obtain ⟨f, hf, rfl⟩ := hc
    rw [h f hf]
    exact Subfield.sum_mem _ fun i _ ↦ Subfield.mul_mem _ (ev_mem x (analyticAt_pd hf _)) (hw i)
  | one => simp
  | add a b _ _ ha hb => rw [map_add]; exact Subfield.add_mem _ ha hb
  | neg a _ ha => rw [map_neg]; exact Subfield.neg_mem _ ha
  | inv a hm ha =>
    rw [Derivation.leibniz_inv]
    exact Subfield.mul_mem _ (Subfield.neg_mem _ (Subfield.pow_mem _ (Subfield.inv_mem _ hm) _)) ha
  | mul a b hma hmb ha hb =>
    rw [Derivation.leibniz]
    exact Subfield.add_mem _ (Subfield.mul_mem _ hma hb) (Subfield.mul_mem _ hmb ha)

/-- The real numbers as a subfield of the ultrapower. -/
def constHom (l : Ultrafilter α) : ℝ →+* Germ (l : Filter α) ℝ :=
  (Germ.coeRingHom (l : Filter α)).comp (Pi.constRingHom α ℝ)

lemma eval₂_constHom (φ : α → ℝ) (P : ℝ[X]) :
    P.eval₂ (constHom l) (φ : Germ (l : Filter α) ℝ) =
      ((fun j ↦ P.eval (φ j) : α → ℝ) : Germ (l : Filter α) ℝ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [eval₂_add, hP, hQ]; simp only [eval_add]; rfl
  | monomial n a => rw [eval₂_monomial]; simp only [eval_monomial]; rfl

/-- A root in the ultrapower of a nonzero real polynomial is a real number. -/
lemma const_of_root {a : Germ (l : Filter α) ℝ} {P : ℝ[X]} (hP : P ≠ 0)
    (h : P.eval₂ (constHom l) a = 0) : ∃ c, a = constHom l c := by
  induction a using Germ.inductionOn with
  | h φ =>
    rw [eval₂_constHom] at h
    have h1 : ∀ᶠ j in (l : Filter α), P.eval (φ j) = 0 := Germ.coe_eq.1 h
    have h2 : ∀ᶠ j in (l : Filter α), ∃ c ∈ (P.roots.toFinset : Set ℝ), φ j = c := by
      filter_upwards [h1] with j hj
      exact ⟨φ j, by simpa [hP] using hj, rfl⟩
    obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).1 h2
    exact ⟨c, Germ.coe_eq.2 hc⟩

lemma exists_proportional [FiniteDimensional ℝ E] {f g : E → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (hne : ¬ ∀ᶠ v in 𝓝 0, g v = 0)
    (h : ∀ v, ∀ᶠ p in 𝓝 0, g p * pd v f p = f p * pd v g p) :
    ∃ c : ℝ, ∀ᶠ p in 𝓝 0, f p = c * g p := by
  let b := Module.finBasis ℝ E
  have h1 : ∀ᶠ p in 𝓝 (0 : E), ∀ i, g p * pd (b i) f p = f p * pd (b i) g p :=
    eventually_all.2 fun i ↦ h (b i)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.and (hf.eventually_analyticAt.and hg.eventually_analyticAt))
  obtain ⟨p, hp, hpg⟩ : ∃ p ∈ Metric.ball (0 : E) r, g p ≠ 0 := by
    by_contra! h2
    exact hne (Metric.eventually_nhds_iff_ball.2 ⟨r, hr, h2⟩)
  have h2 : ∀ᶠ q in 𝓝 p, q ∈ Metric.ball (0 : E) r ∧ g q ≠ 0 :=
    (show ∀ᶠ q in 𝓝 p, q ∈ Metric.ball (0 : E) r from
      Metric.isOpen_ball.mem_nhds hp).and
      ((hr' p hp).2.2.continuousAt.eventually_ne hpg)
  obtain ⟨s, hs, hs'⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have hd : ∀ q ∈ Metric.ball p s, HasFDerivAt (fun q ↦ f q / g q) (0 : E →L[ℝ] ℝ) q := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := hs' q hq
    obtain ⟨h3, h4, h5⟩ := hr' q hq1
    have h6 : HasFDerivAt (fun q ↦ (g q)⁻¹) (-(g q ^ 2)⁻¹ • fderiv ℝ g q) q :=
      (hasDerivAt_inv hq2).comp_hasFDerivAt q h5.differentiableAt.hasFDerivAt
    have h8 := h4.differentiableAt.hasFDerivAt.fun_mul h6
    simp only [← div_eq_mul_inv] at h8
    convert h8 using 1
    symm
    refine ContinuousLinearMap.coe_injective (b.ext fun i ↦ ?_)
    have h7 := h3 i
    simp only [pd] at h7
    change f q * (-(g q ^ 2)⁻¹ * fderiv ℝ g q (b i)) + (g q)⁻¹ * fderiv ℝ f q (b i) = 0
    field_simp
    linarith
  have hc : ∀ q ∈ Metric.ball p s, f q / g q = f p / g p := by
    intro q hq
    exact IsOpen.is_const_of_fderiv_eq_zero (𝕜 := ℝ) Metric.isOpen_ball
      (convex_ball p s).isPreconnected
      (fun q hq ↦ (hd q hq).differentiableAt.differentiableWithinAt)
      (fun q hq ↦ (hd q hq).fderiv) hq (Metric.mem_ball_self hs)
  refine ⟨f p / g p, Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun q hq ↦ ?_⟩⟩
  have ha : AnalyticOnNhd ℝ (fun q ↦ f q - f p / g p * g q) (Metric.ball 0 r) := fun q hq ↦
    (hr' q hq).2.1.sub (analyticAt_const.mul (hr' q hq).2.2)
  have h3 : (fun q ↦ f q - f p / g p * g q) =ᶠ[𝓝 p] 0 := by
    filter_upwards [Metric.ball_mem_nhds p hs] with q hq
    have h4 := hc q hq
    rw [div_eq_iff (hs' q hq).2] at h4
    simp [h4]
  exact sub_eq_zero.1 (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball 0 r).isPreconnected hp h3 hq)

/-- The first case: no nonzero analytic germ vanishes at `x`. -/
lemma const_of_injective [FiniteDimensional ℝ E] {x : α → E} (hx : Tendsto x l (𝓝 0))
    (hinj : ∀ f : E → ℝ, AnalyticAt ℝ f 0 → ev l x f = 0 → ∀ᶠ v in 𝓝 0, f v = 0)
    {a : Germ (l : Filter α) ℝ} (ha : a ∈ valueField l x)
    (hD : ∀ D, IsAnalyticDerivation x D → D a = 0) : ∃ c, a = constHom l c := by
  have key : ∀ v : E, ∃ D : Derivation ℤ (Germ (l : Filter α) ℝ) (Germ (l : Filter α) ℝ),
      IsAnalyticDerivation x D ∧ ∀ f, AnalyticAt ℝ f 0 → D (ev l x f) = ev l x (pd v f) := by
    intro v
    choose φ hφ hφ' using fun a : valueRing l x ↦ a.2
    have hwd : ∀ {f g : E → ℝ}, AnalyticAt ℝ f 0 → AnalyticAt ℝ g 0 → ev l x f = ev l x g →
        ev l x (pd v f) = ev l x (pd v g) := by
      intro f g hf hg h
      refine ev_congr hx (pd_congr ?_ v)
      filter_upwards [hinj (f - g) (hf.sub hg) (by rw [ev_sub, h, sub_self])] with p hp
      exact sub_eq_zero.1 hp
    let d₀ : valueRing l x →+ Germ (l : Filter α) ℝ := AddMonoidHom.mk'
      (fun a ↦ ev l x (pd v (φ a))) (fun a b ↦ by
        rw [← ev_add, ← ev_congr hx (pd_add (hφ a) (hφ b) v)]
        refine hwd (hφ _) ((hφ a).add (hφ b)) ?_
        rw [hφ', ev_add, hφ', hφ']; rfl)
    let d : Derivation ℤ (valueRing l x) (Germ (l : Filter α) ℝ) :=
      Derivation.mk' d₀.toIntLinearMap (fun a b ↦ by
        change ev l x (pd v (φ (a * b))) = (a : Germ (l : Filter α) ℝ) * ev l x (pd v (φ b)) +
          (b : Germ (l : Filter α) ℝ) * ev l x (pd v (φ a))
        rw [← hφ' a, ← hφ' b, ← ev_mul, ← ev_mul, ← ev_add,
          ← ev_congr hx (pd_mul (hφ a) (hφ b) v)]
        refine hwd (hφ _) ((hφ a).mul (hφ b)) ?_
        rw [hφ', ev_mul, hφ', hφ']; rfl)
    obtain ⟨D, hD⟩ := exists_derivation_extension d
    have hD' : ∀ f, AnalyticAt ℝ f 0 → D (ev l x f) = ev l x (pd v f) := by
      intro f hf
      refine (hD ⟨ev l x f, f, hf, rfl⟩).trans ?_
      exact hwd (hφ _) hf (hφ' _)
    refine ⟨D, ⟨Unit, inferInstance, fun _ ↦ v, fun _ ↦ 1, fun _ ↦ Subfield.one_mem _, ?_⟩, hD'⟩
    intro f hf
    simp [chain, hD' f hf]
  obtain ⟨b, hb, c, hc, rfl⟩ := Subfield.mem_closure_iff.1 ha
  rw [Subring.closure_eq] at hb hc
  obtain ⟨f, hf, rfl⟩ := hb
  obtain ⟨g, hg, rfl⟩ := hc
  by_cases hg0 : ev l x g = 0
  · exact ⟨0, by rw [hg0, div_zero, map_zero]⟩
  have hgne : ¬ ∀ᶠ v in 𝓝 0, g v = 0 := fun h ↦ hg0 (ev_congr (g := 0) hx h)
  obtain ⟨c, hc⟩ := exists_proportional hf hg hgne (by
    intro v
    obtain ⟨D, hD1, hD2⟩ := key v
    have h1 := hD D hD1
    have h2 : D (ev l x f) = (ev l x f / ev l x g) * D (ev l x g) := by
      conv_lhs => rw [← div_mul_cancel₀ (ev l x f) hg0]
      rw [Derivation.leibniz, h1, smul_zero, add_zero, smul_eq_mul]
    rw [hD2 f hf, hD2 g hg] at h2
    have h3 : ev l x (g * pd v f - f * pd v g) = 0 := by
      rw [ev_sub, ev_mul, ev_mul, h2]
      field_simp
      ring
    filter_upwards [hinj _ ((hg.mul (analyticAt_pd hf v)).sub (hf.mul (analyticAt_pd hg v))) h3]
      with p hp
    exact sub_eq_zero.1 hp)
  refine ⟨c, ?_⟩
  rw [div_eq_iff hg0]
  exact ev_congr (g := fun p ↦ c * g p) hx hc

/-- The second case: derivations that are analytic at the projection of `x` are analytic at `x`. -/
lemma IsAnalyticDerivation.lift {F : Submodule ℝ E} {T : E ≃L[ℝ] ℝ × F} {m M : ℕ}
    {c : ℕ → F → ℝ} {W : E → ℝ} (hc : ∀ i, AnalyticAt ℝ (c i) 0)
    (hW : ∀ v, W v = (T v).1 ^ m - ∑ i ∈ Finset.range m, c i (T v).2 * (T v).1 ^ i)
    (hdiv : ∀ f : E → ℝ, AnalyticAt ℝ f 0 → ∃ (q : E → ℝ) (r : ℕ → F → ℝ), AnalyticAt ℝ q 0 ∧
      (∀ i, AnalyticAt ℝ (r i) 0) ∧
      ∀ᶠ v in 𝓝 0, f v = W v * q v + ∑ i ∈ Finset.range M, r i (T v).2 * (T v).1 ^ i)
    {x : α → E} (hx : Tendsto x l (𝓝 0)) (hWx : ev l x W = 0)
    (hle : valueField l (fun j ↦ (T (x j)).2) ≤ valueField l x)
    {D : Derivation ℤ (Germ (l : Filter α) ℝ) (Germ (l : Filter α) ℝ)}
    (hD : IsAnalyticDerivation (fun j ↦ (T (x j)).2) D)
    (hξ : D (ev l x fun v ↦ (T v).1) ∈ valueField l x) : IsAnalyticDerivation x D := by
  obtain ⟨ι, _, e, w, hw, h⟩ := hD
  let e' : Option ι → E := fun k ↦ k.elim (T.symm (1, 0)) fun i ↦ T.symm (0, e i)
  let w' : Option ι → Germ (l : Filter α) ℝ :=
    fun k ↦ k.elim (D (ev l x fun v ↦ (T v).1)) w
  refine ⟨Option ι, inferInstance, e', w', ?_, ?_⟩
  · rintro (_ | i)
    · exact hξ
    · exact hle (hw i)
  have hπ : Tendsto (fun v ↦ (T v).2) (𝓝 0) (𝓝 0) := by
    have : Continuous fun v ↦ (T v).2 := continuous_snd.comp T.continuous
    simpa using this.tendsto 0
  let ζ : E → ℝ := fun v ↦ (T v).1
  have hζ : AnalyticAt ℝ ζ 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ F).comp T.toContinuousLinearMap).analyticAt 0
  have hπa : ∀ {f : F → ℝ}, AnalyticAt ℝ f 0 → AnalyticAt ℝ (fun v ↦ f (T v).2) 0 := by
    intro f hf
    refine AnalyticAt.fun_comp (g := f) (f := fun v ↦ (T v).2) (by simpa using hf) ?_
    exact ((ContinuousLinearMap.snd ℝ ℝ F).comp T.toContinuousLinearMap).analyticAt 0
  -- the functions for which the chain rule holds
  let G : (E → ℝ) → Prop := fun f ↦ AnalyticAt ℝ f 0 ∧ D (ev l x f) = chain x e' w' f
  have hGadd : ∀ {f g}, G f → G g → G (f + g) := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨hf.add hg, by rw [ev_add, map_add, chain_add hx _ _ hf hg, hf', hg']⟩
  have hGmul : ∀ {f g}, G f → G g → G (f * g) := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.mul hg, ?_⟩
    rw [ev_mul, Derivation.leibniz, chain_mul hx _ _ hf hg, hf', hg']
    rfl
  have hGπ : ∀ {f : F → ℝ}, AnalyticAt ℝ f 0 → G (fun v ↦ f (T v).2) := by
    intro f hf
    refine ⟨hπa hf, ?_⟩
    have h1 : D (ev l x fun v ↦ f (T v).2) = D (ev l (fun j ↦ (T (x j)).2) f) := rfl
    have h2 : ∀ u : E, pd u (fun v ↦ f (T v).2) =ᶠ[𝓝 0] fun v ↦ pd (T u).2 f (T v).2 := by
      intro u
      filter_upwards [hπ.eventually hf.eventually_analyticAt] with p hp
      have h3 := hp.differentiableAt.hasFDerivAt.comp p
        ((ContinuousLinearMap.snd ℝ ℝ F).comp T.toContinuousLinearMap).hasFDerivAt
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L u) h3.fderiv
    have h4 : pd (0 : F) f = 0 := by ext; simp [pd]
    rw [h1, h f hf, chain, chain, Fintype.sum_option]
    have h5 : ev l x (pd (e' none) fun v ↦ f (T v).2) = 0 := by
      rw [ev_congr hx (h2 _)]
      have : (T (e' none)).2 = 0 := by simp [e']
      rw [this, h4]; rfl
    rw [h5, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ev_congr hx (h2 _)]
    have : (T (e' (some i))).2 = e i := by simp [e']
    rw [this]; rfl
  have hGζ : G ζ := by
    refine ⟨hζ, ?_⟩
    have h2 : ∀ u : E, pd u ζ = fun _ ↦ (T u).1 := by
      intro u; ext p
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L u)
        ((ContinuousLinearMap.fst ℝ ℝ F).comp T.toContinuousLinearMap).hasFDerivAt.fderiv
    rw [chain, Fintype.sum_option, Finset.sum_eq_zero, add_zero]
    · have : pd (e' none) ζ = 1 := by rw [h2]; ext; simp [e']
      rw [this]
      exact (one_mul _).symm
    · intro i _
      have : pd (e' (some i)) ζ = 0 := by rw [h2]; ext; simp [e']
      rw [this]
      exact zero_mul _
  have hG1 : ∀ c : ℝ, G (fun _ ↦ c) := fun c ↦ hGπ (f := fun _ ↦ c) analyticAt_const
  have hGpow : ∀ i : ℕ, G (ζ ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero]; exact hG1 1
    | succ i ih => rw [pow_succ]; exact hGmul ih hGζ
  have hGsum : ∀ (N : ℕ) (r : ℕ → F → ℝ), (∀ i, AnalyticAt ℝ (r i) 0) →
      G (fun v ↦ ∑ i ∈ Finset.range N, r i (T v).2 * (T v).1 ^ i) := by
    intro N r hr
    induction N with
    | zero => simpa using hG1 0
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact hGadd ih (hGmul (hGπ (hr N)) (hGpow N))
  have hGW : G W := by
    have h1 := hGadd (hGpow m) (hGmul (hG1 (-1)) (hGsum m c hc))
    convert h1 using 1
    ext v
    rw [hW]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ζ]
    ring
  intro f hf
  obtain ⟨q, r, hq, hr, hfq⟩ := hdiv f hf
  have hS := hGsum M r hr
  have h1 : f =ᶠ[𝓝 0] W * q + fun v ↦ ∑ i ∈ Finset.range M, r i (T v).2 * (T v).1 ^ i := hfq
  rw [ev_congr hx h1, chain_congr hx _ _ h1, ev_add, map_add, chain_add hx _ _ (hGW.1.mul hq) hS.1,
    hS.2, ev_mul, Derivation.leibniz, chain_mul hx _ _ hGW.1 hq, ← hGW.2, hWx]
  have : D 0 = 0 := map_zero D
  simp [this]

lemma isIntegral_of_relation {K : Type} [Field K] (L : Subfield K) {ξ : K} (m : ℕ) (c : ℕ → L)
    (h : ξ ^ m = ∑ i ∈ Finset.range m, (c i : K) * ξ ^ i) : IsIntegral L ξ := by
  refine ⟨X ^ m - ∑ i : Fin m, C (c i) * X ^ (i : ℕ),
    monic_X_pow_sub (degree_sum_fin_lt fun i : Fin m ↦ c i), ?_⟩
  rw [Finset.sum_range] at h
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_finsetSum, h, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
  rfl

lemma const_of_minpoly (L : Subfield (Germ (l : Filter α) ℝ)) {a : Germ (l : Filter α) ℝ}
    (ha : IsIntegral L a)
    (hc : ∀ i, ∃ r, ((minpoly L a).coeff i : Germ (l : Filter α) ℝ) = constHom l r) :
    ∃ c, a = constHom l c := by
  choose r hr using hc
  have hPm : (minpoly L a).coeff (minpoly L a).natDegree = 1 := minpoly.monic ha
  have h1 : aeval a (minpoly L a) = 0 := minpoly.aeval _ _
  generalize minpoly L a = P at hr hPm h1
  let Q : ℝ[X] := X ^ P.natDegree + ∑ i : Fin P.natDegree, C (r i) * X ^ (i : ℕ)
  have hQ : Q.Monic := monic_X_pow_add (degree_sum_fin_lt fun i : Fin P.natDegree ↦ r i)
  refine const_of_root hQ.ne_zero ?_
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hPm, one_smul, Finset.sum_range] at h1
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, ← h1, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, ← hr i]
  rfl

/-- An element of the value field that is annihilated by all analytic derivations is a real
number. -/
theorem const_of_derivations (n : ℕ) : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E], Module.finrank ℝ E = n → ∀ {x : α → E}, Tendsto x l (𝓝 0) →
    ∀ {a : Germ (l : Filter α) ℝ}, a ∈ valueField l x →
    (∀ D, IsAnalyticDerivation x D → D a = 0) → ∃ c, a = constHom l c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ hn x hx a ha hD
  by_cases hinj : ∀ f : E → ℝ, AnalyticAt ℝ f 0 → ev l x f = 0 → ∀ᶠ v in 𝓝 0, f v = 0
  · exact const_of_injective hx hinj ha hD
  push Not at hinj
  obtain ⟨g, hg, hgx, hgne⟩ := hinj
  have hg0 : g 0 = 0 := by
    by_contra h
    have h1 : ∀ᶠ j in (l : Filter α), g (x j) ≠ 0 :=
      hx.eventually (hg.continuousAt.eventually_ne h)
    have h2 : ∀ᶠ j in (l : Filter α), g (x j) = 0 := Germ.coe_eq.1 hgx
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    exact hj1 hj2
  obtain ⟨F, T, hF, m, M, c, q₀, W, hc, hq₀, hW, hWg, hdiv⟩ :=
    exists_preparation hg hg0 (by simpa using hgne)
  set x' : α → F := fun j ↦ (T (x j)).2 with hx'def
  have hx' : Tendsto x' l (𝓝 0) := by
    have h1 : Continuous fun v ↦ (T v).2 := continuous_snd.comp T.continuous
    have h2 : Tendsto (fun v ↦ (T v).2) (𝓝 0) (𝓝 0) := by simpa using h1.tendsto 0
    exact h2.comp hx
  have hWx : ev l x W = 0 := by
    rw [ev_congr (g := g * q₀) hx hWg, ev_mul, hgx, zero_mul]
  let ξ : Germ (l : Filter α) ℝ := ev l x fun v ↦ (T v).1
  have hξm : ξ ∈ valueField l x := ev_mem x
    (((ContinuousLinearMap.fst ℝ ℝ F).comp T.toContinuousLinearMap).analyticAt 0)
  have hle : valueField l x' ≤ valueField l x := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    refine ev_mem x (f := fun v ↦ f (T v).2) ?_
    refine AnalyticAt.fun_comp (g := f) (f := fun v ↦ (T v).2) (by simpa using hf) ?_
    exact ((ContinuousLinearMap.snd ℝ ℝ F).comp T.toContinuousLinearMap).analyticAt 0
  have hsum : ∀ (N : ℕ) (r : ℕ → F → ℝ),
      ev l x (fun v ↦ ∑ i ∈ Finset.range N, r i (T v).2 * (T v).1 ^ i) =
        ∑ i ∈ Finset.range N, ev l x' (r i) * ξ ^ i := by
    intro N r
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; rfl
    | succ N ihN => rw [Finset.sum_range_succ, ← ihN]; simp only [Finset.sum_range_succ]; rfl
  have hξ : IsIntegral (valueField l x') ξ := by
    refine isIntegral_of_relation _ m (fun i ↦ ⟨ev l x' (c i), ev_mem x' (hc i)⟩) ?_
    have h1 : ev l x W = ξ ^ m - ∑ i ∈ Finset.range m, ev l x' (c i) * ξ ^ i := by
      rw [← hsum, funext hW]; rfl
    rw [hWx] at h1
    exact (sub_eq_zero.1 h1.symm)
  have hint : ∀ b ∈ valueField l x, IsIntegral (valueField l x') b := by
    intro b hb
    induction hb using Subfield.closure_induction with
    | mem b hb =>
      obtain ⟨f, hf, rfl⟩ := hb
      obtain ⟨q, r, hq, hr, hfq⟩ := hdiv f hf
      have h1 : f =ᶠ[𝓝 0] W * q + fun v ↦ ∑ i ∈ Finset.range M, r i (T v).2 * (T v).1 ^ i := hfq
      rw [ev_congr hx h1, ev_add, ev_mul, hWx, zero_mul, zero_add, hsum]
      refine IsIntegral.sum _ fun i _ ↦ IsIntegral.mul ?_ (hξ.pow i)
      exact isIntegral_algebraMap (R := valueField l x')
        (x := ⟨ev l x' (r i), ev_mem x' (hr i)⟩)
    | one => exact isIntegral_one
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | neg _ _ h1 => exact h1.neg
    | inv _ _ h1 => exact h1.inv
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  have haI := hint a ha
  have hcoef : ∀ i, ∃ r, ((minpoly (valueField l x') a).coeff i : Germ (l : Filter α) ℝ) =
      constHom l r := by
    intro i
    refine ih _ (hn ▸ hF) F rfl hx' (Subtype.prop _) fun D hD' ↦ ?_
    refine derivation_coeff_minpoly D _ hD'.mem haI (hD D ?_) i
    exact hD'.lift hc hW hdiv hx hWx hle (derivation_mem D _ _ hle hD'.mem hξm hξ)
  exact const_of_minpoly _ haI hcoef

end Germ

/-- **Critical values are locally isolated**: a real analytic function has the value `v q` at all
critical points close to `q`. -/
theorem eventually_eq_of_fderiv_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → ℝ} {q : E} (hv : AnalyticAt ℝ v q) :
    ∀ᶠ p in 𝓝 q, fderiv ℝ v p = 0 → v p = v q := by
  by_contra h
  rw [not_eventually] at h
  have : NeBot (𝓝 q ⊓ 𝓟 {p | ¬ (fderiv ℝ v p = 0 → v p = v q)}) :=
    frequently_mem_iff_neBot.1 h
  let l : Ultrafilter E := Ultrafilter.of (𝓝 q ⊓ 𝓟 {p | ¬ (fderiv ℝ v p = 0 → v p = v q)})
  have hl : (l : Filter E) ≤ 𝓝 q ⊓ 𝓟 {p | ¬ (fderiv ℝ v p = 0 → v p = v q)} :=
    Ultrafilter.of_le (𝓝 q ⊓ 𝓟 {p | ¬ (fderiv ℝ v p = 0 → v p = v q)})
  have hl1 : Tendsto (fun p ↦ p - q) l (𝓝 0) := by
    have h1 : Tendsto (fun p ↦ p - q) (𝓝 q) (𝓝 0) := by
      simpa using (continuous_sub_right q).tendsto q
    exact h1.mono_left (hl.trans inf_le_left)
  have hl2 : ∀ᶠ p in (l : Filter E), ¬ (fderiv ℝ v p = 0 → v p = v q) :=
    hl.trans inf_le_right (mem_principal_self _)
  let f : E → ℝ := fun p ↦ v (p + q)
  have hf : AnalyticAt ℝ f 0 := by
    refine AnalyticAt.fun_comp (g := v) (f := fun p ↦ p + q) (by simpa using hv) ?_
    exact analyticAt_id.add analyticAt_const
  have hfd : ∀ p, fderiv ℝ f p = fderiv ℝ v (p + q) := fun p ↦ fderiv_comp_add_right q
  obtain ⟨c, hc⟩ := const_of_derivations (l := l) _ E rfl hl1 (ev_mem _ hf) (by
    rintro D ⟨ι, _, e, w, -, hD⟩
    rw [hD f hf]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : ev l (fun p ↦ p - q) (pd (e i) f) = 0 := by
      refine Germ.coe_eq.2 ?_
      filter_upwards [hl2] with p hp
      push Not at hp
      simp [pd, hfd, hp.1]
    rw [this, zero_mul])
  have hc' : ∀ᶠ p in (l : Filter E), v p = c := by
    filter_upwards [Germ.coe_eq.1 hc] with p hp
    simpa [f] using hp
  have hlim : Tendsto v l (𝓝 (v q)) :=
    hv.continuousAt.tendsto.mono_left (hl.trans inf_le_left)
  have hcq : c = v q :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hc'.mono fun _ h ↦ h.symm)) hlim
  obtain ⟨p, hp1, hp2⟩ := (hc'.and hl2).exists
  exact hp2 fun _ ↦ hp1.trans hcq

end RubelLightOpenCriterion
