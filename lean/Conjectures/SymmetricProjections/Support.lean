import Conjectures.SymmetricProjections.Core
import Conjectures.SymmetricProjections.Radon

/-!
# Support functions with symmetric restrictions to hyperplanes

`Supp h p M` says that `h` is the support function of a set in the ball of radius `M` and that `p x`
is a point of the set where the maximum of `⟪·, x⟫` is attained. The theorem `Supp.ball` is
Theorem 1 for projections to hyperplanes in a space of dimension at least 4, in terms of the support
function.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `h` is a support function, and `p x` is a point in the direction `x`. -/
structure Supp (h : E → ℝ) (p : E → E) (M : ℝ) : Prop where
  le : ∀ x y, ⟪p x, y⟫ ≤ h y
  eq : ∀ x, ⟪p x, x⟫ = h x
  bdd : ∀ x, ‖p x‖ ≤ M

namespace Supp

variable {h : E → ℝ} {p : E → E} {M : ℝ} (hs : Supp h p M)
include hs

lemma hom {t : ℝ} (ht : 0 ≤ t) (x : E) : h (t • x) = t * h x := by
  refine le_antisymm ?_ ?_
  · rw [← hs.eq (t • x), inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hs.le _ _) ht
  · have := hs.le x (t • x)
    rwa [inner_smul_right, hs.eq] at this

lemma lipschitz (x y : E) : |h x - h y| ≤ M * ‖x - y‖ := by
  have key : ∀ x y, h x - h y ≤ M * ‖x - y‖ := by
    intro x y
    have h1 := hs.le x y
    have h2 := (real_inner_le_norm (p x) (x - y)).trans
      (mul_le_mul_of_nonneg_right (hs.bdd x) (norm_nonneg _))
    rw [inner_sub_right, hs.eq] at h2
    linarith
  rw [abs_le]
  have := key y x
  rw [norm_sub_rev] at this
  exact ⟨by linarith, key x y⟩

lemma continuous : Continuous h := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hs.bdd 0)
  refine (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hM]
  exact hs.lipschitz x y

open Classical in
/-- If the width is constant, then `h - r ‖·‖` is an odd function of class `C^{1,1}`. -/
lemma data {r : ℝ} (hr : 0 ≤ r) (hw : ∀ x, h x + h (-x) = 2 * r * ‖x‖) :
    Data (fun x => h x - r * ‖x‖)
      (fun x => if x = 0 then 0 else p (‖x‖⁻¹ • x) - r • (‖x‖⁻¹ • x)) r := by
  have hp : ∀ x : E, ‖x‖ = 1 → p x - p (-x) = (2 * r) • x := by
    intro x hx
    set d := p x - p (-x) with hd
    have h1 : ⟪d, x⟫ = 2 * r := by
      have h2 := hs.eq x
      have h3 := hs.eq (-x)
      have h4 := hw x
      rw [inner_neg_right] at h3
      rw [hx, mul_one] at h4
      rw [hd, inner_sub_left]; linarith
    have h2 : ‖d‖ * ‖d‖ ≤ 2 * r * ‖d‖ := by
      have h3 := hs.le x d
      have h4 := hs.le (-x) (-d)
      have h5 := hw d
      rw [inner_neg_right] at h4
      rw [← real_inner_self_eq_norm_mul_norm]
      nth_rw 1 [hd]
      rw [inner_sub_left]; linarith
    have h3 : ‖d‖ ≤ 2 * r := by
      rcases (norm_nonneg d).eq_or_lt with h4 | h4
      · rw [← h4]; linarith
      · exact le_of_mul_le_mul_right h2 h4
    have h4 := norm_sub_sq_real d ((2 * r) • x)
    rw [inner_smul_right, h1, norm_smul, hx, Real.norm_of_nonneg (by linarith : 0 ≤ 2 * r)] at h4
    have h5 : ‖d‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h6 : ‖d - (2 * r) • x‖ ^ 2 ≤ 0 := by rw [h4]; linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h6 (sq_nonneg _))))
  have hneg : ∀ x, h (-x) - r * ‖-x‖ = -(h x - r * ‖x‖) := fun x => by
    have := hw x
    rw [norm_neg]; linarith
  refine ⟨fun t x => ?_, fun t ht x => ?_, by simp, hr, fun x y hx => ?_⟩
  · rcases le_total 0 t with ht | ht
    · rw [hs.hom ht, norm_smul, Real.norm_of_nonneg ht]; ring
    · have e : t • x = -((-t) • x) := by rw [neg_smul, neg_neg]
      rw [e, hneg, hs.hom (neg_nonneg.2 ht), norm_smul, Real.norm_of_nonneg (neg_nonneg.2 ht)]
      ring
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    simp only [smul_eq_zero, ht, hx, or_self, ite_false]
    rcases lt_or_gt_of_ne ht with h0 | h0
    · have e : ‖t • x‖⁻¹ • t • x = -(‖x‖⁻¹ • x) := by
        rw [norm_smul, Real.norm_of_nonpos h0.le, smul_smul, ← neg_smul]
        congr 1; field_simp
      have h1 := hp _ (norm_normalize hx)
      rw [e, ← sub_eq_zero]
      have h2 : p (-(‖x‖⁻¹ • x)) = p (‖x‖⁻¹ • x) - (2 * r) • (‖x‖⁻¹ • x) := by
        rw [← h1]; abel
      rw [h2]; module
    · have e : ‖t • x‖⁻¹ • t • x = ‖x‖⁻¹ • x := by
        rw [norm_smul, Real.norm_of_nonneg h0.le, smul_smul]
        congr 1; field_simp
      rw [e]
  · have hx0 : x ≠ 0 := by rw [← norm_ne_zero_iff, hx]; exact one_ne_zero
    simp only [hx0, ite_false]
    rw [hx, inv_one, one_smul, inner_sub_left, inner_smul_left, conj_trivial]
    have h1 := hs.le x y
    have h2 := hs.le (-x) (-y)
    have h3 := hw y
    have h4 : p (-x) = p x - (2 * r) • x := by rw [← hp x hx]; abel
    rw [h4, inner_neg_right, inner_sub_left, inner_smul_left, conj_trivial] at h2
    rw [abs_le]
    constructor <;> linarith

end Supp

lemma Irr.mono {H H' : Subgroup (Q E)} {u : E} (hH : Irr H u) (hle : H ≤ H')
    (hfix : ∀ φ ∈ H', φ u = u) : Irr H' u :=
  ⟨hfix, fun W h1 h2 => hH.irr W h1 fun φ hφ => h2 φ (hle hφ)⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- The centroid makes a function that is invariant up to linear functions invariant. -/
lemma mem_Gam_of_translate {g : E → ℝ} (hg : Continuous g) {u : E} (hu : ‖u‖ = 1) {φ : Q E}
    (hφ : φ u = u) {a : E} (h : ∀ x, ⟪u, x⟫ = 0 → g (φ x) = g x + ⟪a, x⟫) : φ ∈ Gam g u := by
  refine ⟨hφ, fun x hx => ?_⟩
  have hP := continuous_P u
  have h1 := cen_map hg φ u x
  rw [hφ] at h1
  have e : ∀ y, g (φ (P u y)) * ⟪P u y, x⟫ = g (P u y) * ⟪P u y, x⟫ + ⟪y, P u a⟫ * ⟪y, x⟫ := by
    intro y
    rw [h _ (inner_P hu y), ← inner_P_comm u y a, inner_P_of_orth y hx, real_inner_comm a]
    ring
  simp_rw [e] at h1
  rw [integral_add (bm_integrable (by fun_prop)) (bm_integrable (by fun_prop)), mc_spec, mul_add,
    inv_mul_cancel_left₀ mc_pos.ne', ← cen_inner hg, inner_P_of_orth a hx] at h1
  rw [Gf, Gf, h x hx, h1]; ring

/-- Theorem 1 for hyperplanes in a space of dimension at least 4, for support functions. -/
theorem Supp.ball (hE : 4 ≤ Module.finrank ℝ E) {h : E → ℝ} {p : E → E} {M : ℝ} (hs : Supp h p M)
    (hsym : ∀ u : E, ‖u‖ = 1 → ∃ H : Subgroup (Q E), Irr H u ∧ ∀ φ ∈ H, ∃ a : E,
      ∀ x, ⟪u, x⟫ = 0 → h (φ x) = h x + ⟪a, x⟫) :
    ∃ (r : ℝ) (b : E), 0 ≤ r ∧ ∀ x, h x = r * ‖x‖ + ⟪b, x⟫ := by
  have hc := hs.continuous
  -- the even part is constant on the sphere
  obtain ⟨r, hr⟩ := even_constant (by omega) (f := fun x => (h x + h (-x)) / 2) (by fun_prop)
    (fun t x => by
      rcases le_total 0 t with ht | ht
      · rw [← smul_neg, hs.hom ht, hs.hom ht, abs_of_nonneg ht]; ring
      · have e1 : t • x = (-t) • (-x) := by rw [smul_neg, neg_smul, neg_neg]
        have e2 : -(t • x) = (-t) • x := by rw [neg_smul]
        rw [e2, e1, hs.hom (neg_nonneg.2 ht), hs.hom (neg_nonneg.2 ht), abs_of_nonpos ht]; ring)
    (fun u hu => by
      obtain ⟨H, hH, hinv⟩ := hsym u hu
      set f := fun x => (h x + h (-x)) / 2 with hf
      have hfc : Continuous f := by simp only [hf]; fun_prop
      have hP := continuous_P u
      have hfinv : ∀ φ ∈ H, ∀ x, ⟪u, x⟫ = 0 → f (φ x) = f x := by
        intro φ hφ x hx
        obtain ⟨a, ha⟩ := hinv φ hφ
        simp only [hf]
        rw [← map_neg, ha x hx, ha (-x) (by rw [inner_neg_right, hx, neg_zero]), inner_neg_right]
        ring
      let A : E →ₗ[ℝ] E := (∫ y, f (P u y) • (innerSL ℝ (P u y)).smulRight (P u y) ∂bm E :
        E →L[ℝ] E).toLinearMap
      have hint : Integrable (fun y => f (P u y) • (innerSL ℝ (P u y)).smulRight (P u y))
          (bm E) := bm_integrable ((hfc.comp hP).smul (continuous_dyad.comp hP))
      have hA : ∀ a b, ⟪A a, b⟫ = ∫ y, f (P u y) * ⟪P u y, a⟫ * ⟪P u y, b⟫ ∂bm E := by
        intro a b
        change ⟪(∫ y, f (P u y) • (innerSL ℝ (P u y)).smulRight (P u y) ∂bm E : E →L[ℝ] E) a, b⟫ = _
        rw [ContinuousLinearMap.integral_apply hint, real_inner_comm,
          ← integral_inner (hint.apply_continuousLinearMap a)]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          inner_smul_right]
        rw [real_inner_comm b]; ring
      obtain ⟨l, hl⟩ := hH.scalar (by omega) (A := A)
        (fun a b => by
          rw [real_inner_comm (A b), hA, hA]
          exact integral_congr_ae (.of_forall fun y => by simp only; ring))
        (fun a => by
          rw [real_inner_comm, hA]
          simp [real_inner_comm u, inner_P hu])
        (fun φ hφ a => by
          refine ext_inner_right ℝ fun b => ?_
          rw [Q_inner_left, hA, hA, ← bm_comp φ]
          refine integral_congr_ae (.of_forall fun y => ?_)
          simp only
          rw [P_map' (hH.fix φ hφ), hfinv φ hφ _ (inner_P hu y), Q_inner, Q_inner_left])
      refine ⟨l, fun a ha => ?_⟩
      have h1 := hA a a
      rw [hl a ha, inner_smul_left, real_inner_self_eq_norm_sq] at h1
      rw [show l * ‖a‖ ^ 2 = _ from h1]
      exact integral_congr_ae (.of_forall fun y => by simp only; ring))
  have hw : ∀ x, h x + h (-x) = 2 * r * ‖x‖ := fun x => by
    have : (h x + h (-x)) / 2 = r * ‖x‖ := hr x
    linarith
  have hr0 : 0 ≤ r := by
    obtain ⟨a, b, ha, -, -⟩ := exists_pair (E := E) (by omega)
    have h1 := hw a
    have h2 := hs.le a (-a)
    rw [inner_neg_right, hs.eq] at h2
    rw [ha] at h1
    linarith
  have hd := hs.data hr0 hw
  obtain ⟨b, hb⟩ := hd.linear hE fun u hu => by
    obtain ⟨H, hH, hinv⟩ := hsym u hu
    refine hH.mono (fun φ hφ => ?_) fun φ hφ => hφ.1
    obtain ⟨a, ha⟩ := hinv φ hφ
    exact mem_Gam_of_translate hd.g_continuous hu (hH.fix φ hφ) fun x hx => by
      rw [ha x hx, Q_norm]; ring
  exact ⟨r, b, hr0, fun x => by have := hb x; linarith⟩

end SymmetricProjections
