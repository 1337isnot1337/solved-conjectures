import Conjectures.SymmetricProjections.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Two uniqueness theorems for integrals over equators

* `radon_injective`: an even continuous function whose integrals over all equators vanish is zero.
  This is the injectivity of the spherical Radon transform, for functions that are homogeneous of
  degree 2.
* `even_constant`: an even continuous function is constant on the sphere if its matrix of second
  moments on every equator is a multiple of the identity. This is the case of continuous functions
  in Theorem 1.9 of Myroshnychenko, Ryabogin and Saroglou, *Star bodies with completely symmetric
  sections*.

Both proofs average over the orthogonal group. They express the integrals of
`f x * (1 - ⟪x, x₀⟫ ^ 2) ^ k` in terms of the integrals over equators.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable instance instMeasurableQ : MeasurableSpace (Q E) := borel _

instance instBorelQ : BorelSpace (Q E) := ⟨rfl⟩

/-- The mean of a function over the orthogonal group. The inverse turns the left invariance of the
Haar measure into right invariance. -/
noncomputable def av (F : Q E → ℝ) : ℝ := ∫ R, F R⁻¹ ∂(Measure.haar : Measure (Q E))

lemma av_mul (F : Q E → ℝ) (S : Q E) : av (fun R => F (R * S)) = av F := by
  have := integral_mul_left_eq_self (μ := (Measure.haar : Measure (Q E))) (fun R => F R⁻¹) S⁻¹
  unfold av
  rw [← this]
  simp

lemma av_integrable {F : Q E → ℝ} (hF : Continuous F) :
    Integrable (fun R => F R⁻¹) (Measure.haar : Measure (Q E)) :=
  (hF.comp continuous_inv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma av_add {F G : Q E → ℝ} (hF : Continuous F) (hG : Continuous G) :
    av (fun R => F R + G R) = av F + av G :=
  integral_add (av_integrable hF) (av_integrable hG)

lemma av_const_mul (c : ℝ) (F : Q E → ℝ) : av (fun R => c * F R) = c * av F :=
  integral_const_mul _ _

lemma av_mono {F G : Q E → ℝ} (hF : Continuous F) (hG : Continuous G) (h : ∀ R, F R ≤ G R) :
    av F ≤ av G :=
  integral_mono (av_integrable hF) (av_integrable hG) fun _ => h _

lemma av_pos {F : Q E → ℝ} (hF : Continuous F) (h0 : ∀ R, 0 ≤ F R) {S : Q E} (hS : 0 < F S) :
    0 < av F := by
  refine (hF.comp continuous_inv).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => h0 _) (x := S⁻¹) ?_
  simpa using hS.ne'

variable [MeasurableSpace E] [BorelSpace E]

lemma av_swap {F : Q E → E → ℝ} (hF : Continuous fun p : Q E × E => F p.1 p.2) :
    av (fun R => ∫ y, F R y ∂bm E) = ∫ y, av (fun R => F R y) ∂bm E := by
  unfold av
  refine integral_integral_swap ?_
  have h1 : Continuous fun p : Q E × E => F p.1⁻¹ p.2 :=
    hF.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)
  have h2 : (Measure.haar : Measure (Q E)).prod (bm E) =
      ((Measure.haar : Measure (Q E)).prod volume).restrict (univ ×ˢ Metric.closedBall 0 1) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]; rfl
  change Integrable (fun p : Q E × E => F p.1⁻¹ p.2) _
  rw [h2]
  exact h1.continuousOn.integrableOn_compact (isCompact_univ.prod (isCompact_closedBall _ _))

omit [MeasurableSpace E] [BorelSpace E] in
lemma av_pair (Φ : E → E → ℝ) {a b a' b' : E} (ha : ‖a‖ = ‖a'‖) (hb : ‖b‖ = ‖b'‖)
    (h : ⟪a, b⟫ = 0) (h' : ⟪a', b'⟫ = 0) :
    av (fun R : Q E => Φ (R a') (R b')) = av (fun R : Q E => Φ (R a) (R b)) := by
  obtain ⟨S, h1, h2⟩ := exists_Q_map₂ ha hb h h'
  rw [← av_mul (fun R : Q E => Φ (R a) (R b)) S]
  simp only [Q_mul, h1, h2]

/-- If all integrals of `Φ u` over the equator `u^⊥` vanish, then the mean of `Φ` over the
orthonormal pairs vanishes. -/
lemma av_incidence {Φ : E → E → ℝ} (hΦ : Continuous fun p : E × E => Φ p.1 p.2) (d : ℕ)
    (hom : ∀ u x, ∀ t : ℝ, 0 ≤ t → Φ u (t • x) = t ^ d * Φ u x)
    (h0 : ∀ u : E, ‖u‖ = 1 → ∫ y, Φ u (P u y) ∂bm E = 0) {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) : av (fun R : Q E => Φ (R a) (R b)) = 0 := by
  have hc : Continuous fun p : Q E × E => Φ (p.1 a) (p.1 (P a p.2)) := by
    refine hΦ.comp ((continuous_Q_apply.comp (continuous_fst.prodMk continuous_const)).prodMk
      (continuous_Q_apply.comp (continuous_fst.prodMk ((continuous_P a).comp continuous_snd))))
  have h1 : av (fun R : Q E => ∫ y, Φ (R a) (R (P a y)) ∂bm E) = 0 := by
    have : (fun R : Q E => ∫ y, Φ (R a) (R (P a y)) ∂bm E) = fun _ => 0 := by
      ext R
      rw [← h0 (R a) (by rw [Q_norm, ha]), ← bm_comp R fun y => Φ (R a) (P (R a) y)]
      simp_rw [P_map]
    rw [this]; simp [av]
  rw [av_swap hc] at h1
  have h2 : ∀ y : E, av (fun R : Q E => Φ (R a) (R (P a y))) =
      ‖P a y‖ ^ d * av (fun R : Q E => Φ (R a) (R b)) := by
    intro y
    rw [av_pair Φ (a := a) (b := ‖P a y‖ • b) rfl (by simp [norm_smul, hb])
      (by rw [inner_smul_right, hab, mul_zero]) (inner_P ha y), ← av_const_mul]
    congr 1; ext R
    rw [map_smul, hom _ _ _ (norm_nonneg _)]
  simp_rw [h2] at h1
  rw [integral_mul_const] at h1
  refine (mul_eq_zero.1 h1).resolve_left (ne_of_gt ?_)
  refine bm_pos (a := (1 / 2 : ℝ) • b) ((continuous_P a).norm.pow d) (fun x => by positivity) ?_ ?_
  · rw [norm_smul, hb]; norm_num
  · rw [P_smul, P_of_orth hab, norm_smul, hb]; norm_num

/-- The means of `φ (R b) * ⟪R a, x₀⟫ ^ (2 * k)` for a function `φ`, in terms of the means of
`φ x * (1 - ⟪x, x₀⟫ ^ 2) ^ k`. The factor does not depend on `φ`. -/
lemma av_dual (hE : 0 < Module.finrank ℝ E) {a b x₀ : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) (hx : ‖x₀‖ = 1) (k : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ φ : E → ℝ, Continuous φ →
      av (fun R : Q E => φ (R b) * ⟪R a, x₀⟫ ^ (2 * k)) =
        ρ * av (fun R : Q E => φ (R b) * (1 - ⟪R b, x₀⟫ ^ 2) ^ k) := by
  obtain ⟨c, hc, hm⟩ := moment (E := E) k hE
  have hd : 0 < ∫ y, ‖P b y‖ ^ (2 * k) ∂bm E := by
    refine bm_pos (a := (1 / 2 : ℝ) • a) ((continuous_P b).norm.pow _) (fun x => by positivity)
      ?_ ?_
    · rw [norm_smul, ha]; norm_num
    · rw [P_smul, P_of_orth (by rw [real_inner_comm, hab]), norm_smul, ha]; norm_num
  refine ⟨c / ∫ y, ‖P b y‖ ^ (2 * k) ∂bm E, div_pos hc hd, fun φ hφ => ?_⟩
  have hcont : Continuous fun p : Q E × E => φ (p.1 b) * ⟪p.1 (P b p.2), x₀⟫ ^ (2 * k) := by
    refine (hφ.comp (continuous_Q_apply.comp (continuous_fst.prodMk continuous_const))).mul
      (((continuous_Q_apply.comp (continuous_fst.prodMk
        ((continuous_P b).comp continuous_snd))).inner continuous_const).pow _)
  have h1 := av_swap (F := fun R y => φ (R b) * ⟪R (P b y), x₀⟫ ^ (2 * k)) hcont
  have h2 : ∀ y : E, av (fun R : Q E => φ (R b) * ⟪R (P b y), x₀⟫ ^ (2 * k)) =
      ‖P b y‖ ^ (2 * k) * av (fun R : Q E => φ (R b) * ⟪R a, x₀⟫ ^ (2 * k)) := by
    intro y
    rw [av_pair (fun u x => φ u * ⟪x, x₀⟫ ^ (2 * k)) (a := b) (b := ‖P b y‖ • a) rfl
      (by simp [norm_smul, ha]) (by rw [inner_smul_right, real_inner_comm, hab, mul_zero])
      (inner_P hb y), ← av_const_mul]
    congr 1; ext R
    rw [map_smul, inner_smul_left, mul_pow]
    simp only [conj_trivial]; ring
  have h3 : ∀ R : Q E, ∫ y, φ (R b) * ⟪R (P b y), x₀⟫ ^ (2 * k) ∂bm E =
      c * (φ (R b) * (1 - ⟪R b, x₀⟫ ^ 2) ^ k) := by
    intro R
    rw [integral_const_mul]
    simp_rw [Q_inner_left, inner_P_comm]
    rw [hm, P_norm_sq hb, Q_norm, hx]
    ring
  simp_rw [h2, h3] at h1
  rw [integral_mul_const, av_const_mul] at h1
  rw [div_mul_eq_mul_div, eq_div_iff hd.ne']
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- An even function is zero at `x₀` if its integrals against all powers of
`1 - ⟪x, x₀⟫ ^ 2` vanish. -/
lemma zero_of_moments {f : E → ℝ} (hf : Continuous f) (even : ∀ x, f (-x) = f x) {b x₀ : E}
    (hb : ‖b‖ = 1) (hx : ‖x₀‖ = 1)
    (h : ∀ k : ℕ, av (fun R : Q E => f (R b) * (1 - ⟪R b, x₀⟫ ^ 2) ^ k) = 0) : f x₀ = 0 := by
  have cb : Continuous fun R : Q E => R b :=
    continuous_Q_apply.comp (continuous_id.prodMk continuous_const)
  have cz : Continuous fun R : Q E => 1 - ⟪R b, x₀⟫ ^ 2 := by fun_prop
  have hz : ∀ R : Q E, 1 - ⟪R b, x₀⟫ ^ 2 ∈ Icc (0 : ℝ) 1 := fun R => by
    have := abs_real_inner_le_norm (R b) x₀
    rw [Q_norm, hb, hx, mul_one] at this
    have h2 := (sq_le_one_iff_abs_le_one _).2 this
    exact ⟨by linarith, by linarith [sq_nonneg ⟪R b, x₀⟫]⟩
  -- polynomials
  have hpoly : ∀ p : Polynomial ℝ,
      av (fun R : Q E => f (R b) * p.eval (1 - ⟪R b, x₀⟫ ^ 2)) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add, mul_add]
      rw [av_add ?_ ?_, hp, hq, add_zero] <;> fun_prop
    | monomial n a =>
      simp_rw [Polynomial.eval_monomial, mul_left_comm (f _) a]
      rw [av_const_mul, h, mul_zero]
  -- continuous functions
  have hcont : ∀ ψ : ℝ → ℝ, Continuous ψ →
      av (fun R : Q E => f (R b) * ψ (1 - ⟪R b, x₀⟫ ^ 2)) = 0 := by
    intro ψ hψ
    set A := av fun R : Q E => |f (R b)|
    have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
    have key : ∀ ε > 0, |av (fun R : Q E => f (R b) * ψ (1 - ⟪R b, x₀⟫ ^ 2))| ≤ ε * A := by
      intro ε hε
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 ψ hψ.continuousOn ε hε
      have e : av (fun R : Q E => f (R b) * ψ (1 - ⟪R b, x₀⟫ ^ 2)) =
          av (fun R : Q E => f (R b) * (ψ (1 - ⟪R b, x₀⟫ ^ 2) - p.eval (1 - ⟪R b, x₀⟫ ^ 2))) := by
        have : ∀ R : Q E, f (R b) * ψ (1 - ⟪R b, x₀⟫ ^ 2) =
            f (R b) * (ψ (1 - ⟪R b, x₀⟫ ^ 2) - p.eval (1 - ⟪R b, x₀⟫ ^ 2)) +
              f (R b) * p.eval (1 - ⟪R b, x₀⟫ ^ 2) := fun R => by ring
        simp_rw [this]
        rw [av_add ?_ ?_, hpoly, add_zero] <;> fun_prop
      rw [e, ← av_const_mul]
      refine (abs_integral_le_integral_abs).trans (av_mono (F := fun R : Q E =>
        |f (R b) * (ψ (1 - ⟪R b, x₀⟫ ^ 2) - p.eval (1 - ⟪R b, x₀⟫ ^ 2))|)
        (by fun_prop) (by fun_prop) fun R => ?_)
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_sub_comm]
      exact (hp _ (hz R)).le
    by_contra hne
    have h1 := abs_pos.2 hne
    have h2 := key (|av (fun R : Q E => f (R b) * ψ (1 - ⟪R b, x₀⟫ ^ 2))| / (2 * (A + 1)))
      (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
    nlinarith
  -- positivity
  have key : ∀ g : E → ℝ, Continuous g → (∀ x, g (-x) = g x) →
      (∀ ψ : ℝ → ℝ, Continuous ψ → av (fun R : Q E => g (R b) * ψ (1 - ⟪R b, x₀⟫ ^ 2)) = 0) →
      g x₀ ≤ 0 := by
    intro g hg heven hψ
    by_contra! hpos
    obtain ⟨η, hη, hη2⟩ := Metric.eventually_nhds_iff.1 
      ((continuousAt_const (y := (0 : ℝ))).eventually_lt (hg.continuousAt (x := x₀)) hpos)
    have hgp : ∀ x : E, ‖x‖ = 1 → 1 - ⟪x, x₀⟫ ^ 2 < η ^ 2 / 2 → 0 < g x := by
      have main : ∀ x : E, ‖x‖ = 1 → 0 ≤ ⟪x, x₀⟫ → 1 - ⟪x, x₀⟫ ^ 2 < η ^ 2 / 2 → 0 < g x := by
        intro x hx1 h0 h1
        refine hη2 ?_
        rw [dist_eq_norm]
        refine lt_of_pow_lt_pow_left₀ 2 hη.le ?_
        rw [norm_sub_sq_real, hx1, hx]
        have : ⟪x, x₀⟫ ≤ 1 := by simpa [hx1, hx] using real_inner_le_norm x x₀
        nlinarith
      intro x hx1 h1
      rcases le_total 0 ⟪x, x₀⟫ with h0 | h0
      · exact main x hx1 h0 h1
      · rw [← heven]
        exact main (-x) (by rwa [norm_neg]) (by rw [inner_neg_left]; linarith)
          (by rwa [inner_neg_left, neg_sq])
    have h1 := hψ (fun z => max 0 (η ^ 2 / 2 - z)) (by fun_prop)
    obtain ⟨S, hS, -⟩ := exists_Q_map (a := b) (b := x₀) (by rw [hb, hx])
    refine absurd h1 (ne_of_gt (av_pos (S := S) (by fun_prop) (fun R => ?_) ?_))
    · rcases lt_or_ge (1 - ⟪R b, x₀⟫ ^ 2) (η ^ 2 / 2) with h2 | h2
      · exact mul_nonneg (hgp _ (by rw [Q_norm, hb]) h2).le (le_max_left _ _)
      · rw [max_eq_left (by linarith), mul_zero]
    · rw [hS, real_inner_self_eq_norm_sq, hx]
      refine mul_pos hpos (lt_max_of_lt_right ?_)
      norm_num; positivity
  refine le_antisymm (key f hf even hcont) ?_
  have := key (fun x => -f x) hf.neg (fun x => by rw [even]) fun ψ hψ => by
    simp_rw [neg_mul, ← neg_one_mul (f _ * _)]
    rw [av_const_mul, hcont ψ hψ, mul_zero]
  linarith

/-- Injectivity of the spherical Radon transform on even continuous functions. -/
theorem radon_injective (hE : 2 ≤ Module.finrank ℝ E) {f : E → ℝ} (hf : Continuous f)
    (hom : ∀ (t : ℝ) x, f (t • x) = t ^ 2 * f x)
    (h0 : ∀ u : E, ‖u‖ = 1 → ∫ y, f (P u y) ∂bm E = 0) (x : E) : f x = 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_pair hE
  have unit : ∀ x₀ : E, ‖x₀‖ = 1 → f x₀ = 0 := by
    intro x₀ hx
    refine zero_of_moments hf (fun x => by simpa using hom (-1) x) hb hx fun k => ?_
    obtain ⟨ρ, hρ, h⟩ := av_dual (by omega) ha hb hab hx k
    have h1 := av_incidence (Φ := fun u x => f x * ⟪u, x₀⟫ ^ (2 * k)) (by fun_prop) 2
      (fun u x t _ => by rw [hom]; ring)
      (fun u hu => by rw [integral_mul_const, h0 u hu, zero_mul]) ha hb hab
    rw [h f hf] at h1
    exact (mul_eq_zero.1 h1).resolve_left hρ.ne'
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hom 0 0
  · have h1 := unit (‖x‖⁻¹ • x) (norm_normalize hx)
    rw [hom] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by simpa using hx)

/-- The second moments of a radial function on an equator. -/
lemma radial_moment (u : E) :
    ∃ l : ℝ, ∀ a : E, ⟪u, a⟫ = 0 →
      ∫ y, ‖P u y‖ * ⟪P u y, a⟫ ^ 2 ∂bm E = l * ‖a‖ ^ 2 := by
  by_cases h : ∃ e : E, ‖e‖ = 1 ∧ ⟪u, e⟫ = 0
  · obtain ⟨e, he, hue⟩ := h
    refine ⟨∫ y, ‖P u y‖ * ⟪P u y, e⟫ ^ 2 ∂bm E, fun a ha => ?_⟩
    obtain ⟨φ, h1, h2⟩ := exists_Q_map (a := ‖a‖ • e) (b := a) (by simp [norm_smul, he])
    have hφ : φ u = u := h2 u (by
      rw [real_inner_comm, inner_sub_right, inner_smul_right, hue, ha]; ring)
    rw [← bm_comp φ fun y => ‖P u y‖ * ⟪P u y, a⟫ ^ 2, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y => ?_)
    beta_reduce
    rw [P_map' hφ, Q_norm, ← h1, Q_inner, Q_norm, norm_smul, norm_norm, he, inner_smul_right]
    ring
  · refine ⟨0, fun a ha => ?_⟩
    rcases eq_or_ne a 0 with rfl | h0
    · simp
    · exact absurd ⟨‖a‖⁻¹ • a, norm_normalize h0, by rw [inner_smul_right, ha, mul_zero]⟩ h

/-- An even continuous function, homogeneous of degree 1, is a multiple of the norm if its second
moments on every equator are multiples of the identity. -/
theorem even_constant (hE : 3 ≤ Module.finrank ℝ E) {f : E → ℝ} (hf : Continuous f)
    (hom : ∀ (t : ℝ) x, f (t • x) = |t| * f x)
    (h0 : ∀ u : E, ‖u‖ = 1 → ∃ l : ℝ, ∀ a : E, ⟪u, a⟫ = 0 →
      ∫ y, f (P u y) * ⟪P u y, a⟫ ^ 2 ∂bm E = l * ‖a‖ ^ 2) : ∃ r : ℝ, ∀ x, f x = r * ‖x‖ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_pair (E := E) (by omega)
  have cb : Continuous fun R : Q E => R b :=
    continuous_Q_apply.comp (continuous_id.prodMk continuous_const)
  set T := av fun _ : Q E => (1 : ℝ)
  have hT : 0 < T := av_pos continuous_const (fun _ => zero_le_one) (S := 1) one_pos
  set r := av (fun R : Q E => f (R b)) / T
  -- subtract a multiple of the norm
  set g : E → ℝ := fun x => f x - r * ‖x‖ with hg
  have cg : Continuous g := by fun_prop
  have gom : ∀ (t : ℝ) x, g (t • x) = |t| * g x := fun t x => by
    simp only [hg, hom, norm_smul, Real.norm_eq_abs]; ring
  have hg0 : ∀ u : E, ‖u‖ = 1 → ∃ l : ℝ, ∀ a : E, ⟪u, a⟫ = 0 →
      ∫ y, g (P u y) * ⟪P u y, a⟫ ^ 2 ∂bm E = l * ‖a‖ ^ 2 := by
    intro u hu
    obtain ⟨l, hl⟩ := h0 u hu
    obtain ⟨l', hl'⟩ := radial_moment u
    have cP := continuous_P u
    refine ⟨l - r * l', fun a ha => ?_⟩
    have : ∀ y, g (P u y) * ⟪P u y, a⟫ ^ 2 =
        f (P u y) * ⟪P u y, a⟫ ^ 2 - r * (‖P u y‖ * ⟪P u y, a⟫ ^ 2) := fun y => by
      simp only [hg]; ring
    simp_rw [this]
    rw [integral_sub (bm_integrable (by fun_prop)) (bm_integrable (by fun_prop)),
      integral_const_mul, hl a ha, hl' a ha]
    ring
  have hM0 : av (fun R : Q E => g (R b)) = 0 := by
    have : ∀ R : Q E, g (R b) = f (R b) + (-r) * 1 := fun R => by
      simp only [hg, Q_norm, hb]; ring
    simp_rw [this]
    rw [av_add (by fun_prop) continuous_const, av_const_mul (-r) fun _ => 1]
    have : r * T = av fun R : Q E => f (R b) := div_mul_cancel₀ _ hT.ne'
    linarith
  -- the trace
  set m : ℝ := (Module.finrank ℝ E : ℝ) - 1
  have hm : 2 ≤ m := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hE
    simp only [m]; linarith
  have hinc : ∀ x₀ u : E, ‖u‖ = 1 → ‖x₀‖ = 1 →
      ∫ y, g (P u y) * (m * ⟪P u y, x₀⟫ ^ 2 - ‖P u y‖ ^ 2 * (1 - ⟪u, x₀⟫ ^ 2)) ∂bm E = 0 := by
    intro x₀ u hu hx
    obtain ⟨l, hl⟩ := hg0 u hu
    have cP := continuous_P u
    have e1 : ∀ x : E, ∫ y, g (P u y) * ⟪P u y, x⟫ ^ 2 ∂bm E = l * ‖P u x‖ ^ 2 := by
      intro x
      rw [← hl (P u x) (inner_P hu x)]
      refine integral_congr_ae (.of_forall fun y => ?_)
      beta_reduce
      rw [← inner_P_comm, P_of_orth (inner_P hu y)]
    have e2 : ∫ y, g (P u y) * ‖P u y‖ ^ 2 ∂bm E = l * m := by
      set o := stdOrthonormalBasis ℝ E
      have : ∀ y, g (P u y) * ‖P u y‖ ^ 2 = ∑ i, g (P u y) * ⟪P u y, o i⟫ ^ 2 := fun y => by
        rw [← Finset.mul_sum, ← o.sum_sq_norm_inner_left (P u y)]
        simp
      simp_rw [this]
      rw [integral_finsetSum _ fun i _ => bm_integrable (by fun_prop)]
      simp_rw [e1, P_norm_sq hu]
      have h1 := o.sum_sq_norm_inner_left u
      simp only [Real.norm_eq_abs, sq_abs, hu] at h1
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, h1]
      simp [o.norm_eq_one, m]
    have : ∀ y, g (P u y) * (m * ⟪P u y, x₀⟫ ^ 2 - ‖P u y‖ ^ 2 * (1 - ⟪u, x₀⟫ ^ 2)) =
        m * (g (P u y) * ⟪P u y, x₀⟫ ^ 2) - (1 - ⟪u, x₀⟫ ^ 2) * (g (P u y) * ‖P u y‖ ^ 2) :=
      fun y => by ring
    simp_rw [this]
    rw [integral_sub (bm_integrable (by fun_prop)) (bm_integrable (by fun_prop)),
      integral_const_mul, integral_const_mul, e1, e2, P_norm_sq hu, hx]
    ring
  have unit : ∀ x₀ : E, ‖x₀‖ = 1 → g x₀ = 0 := by
    intro x₀ hx
    refine zero_of_moments cg (fun x => by simpa using gom (-1) x) hb hx fun k => ?_
    have cz : Continuous fun R : Q E => ⟪R b, x₀⟫ := by fun_prop
    have ca : Continuous fun R : Q E => R a :=
      continuous_Q_apply.comp (continuous_id.prodMk continuous_const)
    have hz : ∀ R : Q E, ⟪R b, x₀⟫ ^ 2 ≤ 1 := fun R => by
      have := abs_real_inner_le_norm (R b) x₀
      rw [Q_norm, hb, hx, mul_one] at this
      exact (sq_le_one_iff_abs_le_one _).2 this
    induction k with
    | zero => simpa using hM0
    | succ k ih =>
      obtain ⟨ρ, hρ, h⟩ := av_dual (by omega) ha hb hab hx k
      obtain ⟨ρ', hρ', h'⟩ := av_dual (by omega) ha hb hab hx (k + 1)
      -- comparison of the two factors
      have hcomp : 2 * ρ' ≤ 3 * ρ := by
        set ψ : E → ℝ := fun x => max 0 (1 / 3 - ⟪x, x₀⟫ ^ 2) with hψ
        have cψ : Continuous ψ := by fun_prop
        have p0 : ∀ x, 0 ≤ ψ x := fun x => le_max_left _ _
        obtain ⟨w, hw, hw0, -⟩ := exists_unit_orth hE x₀ x₀
        obtain ⟨S, hS, -⟩ := exists_Q_map (a := b) (b := w) (by rw [hb, hw])
        have M0 : 0 < av fun R : Q E => ψ (R b) * (1 - ⟪R b, x₀⟫ ^ 2) ^ k := by
          refine av_pos (S := S) (by fun_prop) (fun R => ?_) ?_
          · exact mul_nonneg (p0 _) (pow_nonneg (by linarith [hz R]) _)
          · rw [hS]; simp [hψ, real_inner_comm, hw0]
        have h1 : av (fun R : Q E => ψ (R b) * ⟪R a, x₀⟫ ^ (2 * (k + 1))) ≤
            av (fun R : Q E => ψ (R b) * ⟪R a, x₀⟫ ^ (2 * k)) := by
          refine av_mono (by fun_prop) (by fun_prop) fun R => ?_
          refine mul_le_mul_of_nonneg_left ?_ (p0 _)
          have := abs_real_inner_le_norm (R a) x₀
          rw [Q_norm, ha, hx, mul_one] at this
          have h2 := (sq_le_one_iff_abs_le_one _).2 this
          rw [mul_add, pow_add, mul_one]
          exact mul_le_of_le_one_right (by rw [pow_mul]; positivity) h2
        have h2 : (2 / 3) * av (fun R : Q E => ψ (R b) * (1 - ⟪R b, x₀⟫ ^ 2) ^ k) ≤
            av (fun R : Q E => ψ (R b) * (1 - ⟪R b, x₀⟫ ^ 2) ^ (k + 1)) := by
          rw [← av_const_mul]
          refine av_mono (by fun_prop) (by fun_prop) fun R => ?_
          have h3 := pow_nonneg (by linarith [hz R] : 0 ≤ 1 - ⟪R b, x₀⟫ ^ 2) k
          rcases le_total (1 / 3 - ⟪R b, x₀⟫ ^ 2) 0 with h4 | h4
          · have h5 : ψ (R b) = 0 := max_eq_left h4
            simp [h5]
          · have := mul_nonneg (mul_nonneg (p0 (R b)) h3) h4
            have e : ψ (R b) * (1 - ⟪R b, x₀⟫ ^ 2) ^ (k + 1) -
                2 / 3 * (ψ (R b) * (1 - ⟪R b, x₀⟫ ^ 2) ^ k) =
                ψ (R b) * (1 - ⟪R b, x₀⟫ ^ 2) ^ k * (1 / 3 - ⟪R b, x₀⟫ ^ 2) := by ring
            linarith
        rw [h ψ cψ, h' ψ cψ] at h1
        by_contra! hlt
        have h5 := mul_le_mul_of_nonneg_left h2 hρ'.le
        nlinarith
      have h1 := av_incidence (Φ := fun u x => (g x * (m * ⟪x, x₀⟫ ^ 2 -
          ‖x‖ ^ 2 * (1 - ⟪u, x₀⟫ ^ 2))) * ⟪u, x₀⟫ ^ (2 * k)) (by fun_prop) 3
        (fun u x t ht => by
          simp only [gom, norm_smul, inner_smul_left, abs_of_nonneg ht, conj_trivial,
            Real.norm_eq_abs]; ring)
        (fun u hu => by rw [integral_mul_const, hinc x₀ u hu hx, zero_mul]) ha hb hab
      have e : ∀ R : Q E, g (R b) * (m * ⟪R b, x₀⟫ ^ 2 - ‖R b‖ ^ 2 * (1 - ⟪R a, x₀⟫ ^ 2)) *
          ⟪R a, x₀⟫ ^ (2 * k) =
          ((m - 1) * (g (R b) * ⟪R a, x₀⟫ ^ (2 * k)) +
            (-m) * ((g (R b) * (1 - ⟪R b, x₀⟫ ^ 2)) * ⟪R a, x₀⟫ ^ (2 * k))) +
            g (R b) * ⟪R a, x₀⟫ ^ (2 * (k + 1)) := fun R => by
        rw [Q_norm, hb]; ring
      simp_rw [e] at h1
      rw [av_add (by fun_prop) (by fun_prop), av_add (by fun_prop) (by fun_prop), av_const_mul,
        av_const_mul, h g cg, h' g cg, h (fun x => g x * (1 - ⟪x, x₀⟫ ^ 2)) (by fun_prop), ih] at h1
      have e' : ∀ R : Q E, g (R b) * (1 - ⟪R b, x₀⟫ ^ 2) * (1 - ⟪R b, x₀⟫ ^ 2) ^ k =
          g (R b) * (1 - ⟪R b, x₀⟫ ^ 2) ^ (k + 1) := fun R => by ring
      simp_rw [e'] at h1
      have h6 : (ρ' - m * ρ) * av (fun R : Q E => g (R b) * (1 - ⟪R b, x₀⟫ ^ 2) ^ (k + 1)) = 0 := by
        linarith
      refine (mul_eq_zero.1 h6).resolve_left (ne_of_lt ?_)
      nlinarith
  refine ⟨r, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hom 0 0
  · have h1 := unit (‖x‖⁻¹ • x) (norm_normalize hx)
    rw [gom] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (by simpa using hx)
    simp only [hg] at h2
    linarith

end SymmetricProjections
