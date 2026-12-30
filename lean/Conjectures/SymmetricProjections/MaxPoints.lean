import Conjectures.SymmetricProjections.Flow
import Mathlib.Analysis.Convex.Topology

/-!
# Symmetry groups and maximum points

`Gam g u` is the group of all orthogonal maps that fix `u` and preserve the function
`g - ⟪cen g u, ·⟫` on `u^⊥`. The predicate `Irr H u` says that `H` fixes `u` and acts irreducibly on
`u^⊥`, and `MaxPt g u x` says that `x` is a maximum point of `g - ⟪cen g u, ·⟫` on the equator. The
lemma `Irr.cone` replaces the averages over the group in the written proof: a vector of `u^⊥` that
has nonnegative inner products with an invariant set of nonzero vectors is zero.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The group `H` fixes `u` and acts irreducibly on `u^⊥`. -/
structure Irr (H : Subgroup (Q E)) (u : E) : Prop where
  fix : ∀ φ ∈ H, φ u = u
  irr : ∀ W : Submodule ℝ E, (∀ x ∈ W, ⟪u, x⟫ = 0) → (∀ φ ∈ H, ∀ x ∈ W, φ x ∈ W) →
    W = ⊥ ∨ ∀ x, ⟪u, x⟫ = 0 → x ∈ W

namespace Irr

variable {H : Subgroup (Q E)} {u : E} (hH : Irr H u)
include hH

/-- An irreducible group has no nonzero fixed vector in a space of dimension at least 2. -/
lemma fixed_eq_zero (hE : 3 ≤ Module.finrank ℝ E) {w : E} (hw : ⟪u, w⟫ = 0)
    (h : ∀ φ ∈ H, φ w = w) : w = 0 := by
  have a1 : ∀ x ∈ Submodule.span ℝ {w}, ⟪u, x⟫ = 0 := fun x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [inner_smul_right, hw, mul_zero]
  have a2 : ∀ φ ∈ H, ∀ x ∈ Submodule.span ℝ {w}, φ x ∈ Submodule.span ℝ {w} := fun φ hφ x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, h φ hφ]; exact hx
  rcases hH.irr _ a1 a2 with h1 | h1
  · exact Submodule.span_singleton_eq_bot.1 h1
  · obtain ⟨x, hx, hux, hwx⟩ := exists_unit_orth hE u w
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h1 x hux)
    have h2 : ⟪c • w, c • w⟫ = 0 := by rw [inner_smul_left, hwx, mul_zero]
    rw [real_inner_self_eq_norm_sq, hx] at h2
    norm_num at h2

/-- The orbit of a nonzero vector of `u^⊥` spans `u^⊥`. -/
lemma orbit_total {z w : E} (hz : z ≠ 0) (huz : ⟪u, z⟫ = 0) (hw : ⟪u, w⟫ = 0)
    (h : ∀ φ ∈ H, ⟪w, φ z⟫ = 0) : w = 0 := by
  let W : Submodule ℝ E :=
    { carrier := {x | ⟪u, x⟫ = 0 ∧ ∀ φ ∈ H, ⟪x, φ z⟫ = 0}
      add_mem' := fun {a b} ha hb => ⟨by rw [inner_add_right, ha.1, hb.1, add_zero],
        fun φ hφ => by rw [inner_add_left, ha.2 φ hφ, hb.2 φ hφ, add_zero]⟩
      zero_mem' := ⟨inner_zero_right _, fun _ _ => inner_zero_left _⟩
      smul_mem' := fun c a ha => ⟨by rw [inner_smul_right, ha.1, mul_zero],
        fun φ hφ => by rw [inner_smul_left, ha.2 φ hφ, mul_zero]⟩ }
  have a2 : ∀ φ ∈ H, ∀ x ∈ W, φ x ∈ W := fun φ hφ x hx =>
    ⟨by rw [inner_inv_fix (hH.fix φ hφ)]; exact hx.1, fun ψ hψ => by
      rw [Q_inner_left, ← Q_mul]; exact hx.2 _ (H.mul_mem (H.inv_mem hφ) hψ)⟩
  rcases hH.irr W (fun x hx => hx.1) a2 with h1 | h1
  · have : w ∈ W := ⟨hw, h⟩
    rw [h1] at this; simpa using this
  · have := (h1 z huz).2 1 H.one_mem
    rw [Q_one] at this
    exact absurd (inner_self_eq_zero.1 this) hz

/-- A vector of `u^⊥` with nonnegative inner products with all points of an invariant set is zero.
The set has to contain a nonzero vector. -/
lemma cone (hE : 3 ≤ Module.finrank ℝ E) {X : Set E} (hX : ∀ φ ∈ H, ∀ x ∈ X, φ x ∈ X)
    {x₀ : E} (hx₀ : x₀ ∈ X) (h0 : x₀ ≠ 0) (hu0 : ⟪u, x₀⟫ = 0) {w : E} (hw : ⟪u, w⟫ = 0)
    (h : ∀ x ∈ X, 0 ≤ ⟪w, x⟫) : w = 0 := by
  -- the closure of the orbit of `w`
  set O : Set E := {y | ∃ φ ∈ H, φ w = y}
  have hO1 : closure O ⊆ {y | ‖y‖ = ‖w‖ ∧ ⟪u, y⟫ = 0 ∧ ∀ x ∈ X, 0 ≤ ⟪y, x⟫} := by
    refine closure_minimal ?_ ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      refine ⟨Q_norm _ _, by rw [inner_inv_fix (hH.fix φ hφ), hw], fun x hx => ?_⟩
      rw [Q_inner_left]
      exact h _ (hX _ (H.inv_mem hφ) x hx)
    · simp only [ofPred_and, ofPred_forall]
      exact (isClosed_eq continuous_norm continuous_const).inter
        ((isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_biInter fun x _ => isClosed_le continuous_const (by fun_prop)))
  have hOc : IsCompact (closure O) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((Metric.isBounded_closedBall (x := (0 : E)) (r := ‖w‖)).subset fun y hy => by
        rw [mem_closedBall_zero_iff]; exact (hO1 hy).1.le)
  have hwO : w ∈ O := ⟨1, H.one_mem, rfl⟩
  set K := closure (convexHull ℝ O)
  have hKb : K ⊆ Metric.closedBall 0 ‖w‖ :=
    closure_minimal (convexHull_min (fun y hy => by
      rw [mem_closedBall_zero_iff]; exact (hO1 (subset_closure hy)).1.le) (convex_closedBall _ _))
      Metric.isClosed_closedBall
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (Metric.isBounded_closedBall.subset hKb)
  have hKconv : Convex ℝ K := (convex_convexHull ℝ O).closure
  have hwK : w ∈ K := subset_closure (subset_convexHull ℝ _ hwO)
  have hKinv : ∀ φ ∈ H, ∀ y ∈ K, φ y ∈ K := by
    intro φ hφ y hy
    have h1 : φ '' convexHull ℝ O = convexHull ℝ (φ '' O) :=
      (φ : E →L[ℝ] E).toLinearMap.image_convexHull _
    have h2 : φ '' O ⊆ O := by
      rintro _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
      exact ⟨φ * ψ, H.mul_mem hφ hψ, rfl⟩
    have h3 : φ '' K ⊆ K := by
      refine (image_closure_subset_closure_image (φ : E →L[ℝ] E).continuous).trans
        (closure_mono ?_)
      rw [h1]; exact convexHull_mono h2
    exact h3 (mem_image_of_mem _ hy)
  obtain ⟨p, hpK, hp⟩ := hKc.exists_isMinOn ⟨w, hwK⟩ continuous_norm.continuousOn
  have hpfix : ∀ φ ∈ H, φ p = p := by
    intro φ hφ
    have h1 : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • φ p ∈ K :=
      hKconv hpK (hKinv φ hφ p hpK) (by norm_num) (by norm_num) (by norm_num)
    have h2 : ‖p‖ ≤ ‖(1 / 2 : ℝ) • p + (1 / 2 : ℝ) • φ p‖ := hp h1
    rw [← smul_add, norm_smul] at h2
    have h3 := parallelogram_law_with_norm ℝ p (φ p)
    rw [Q_norm] at h3
    have h4 : 2 * ‖p‖ ≤ ‖p + φ p‖ := by norm_num at h2; linarith
    have h5 : ‖p - φ p‖ = 0 := by
      have := norm_nonneg p
      have := norm_nonneg (p - φ p)
      nlinarith
    exact (sub_eq_zero.1 (norm_eq_zero.1 h5)).symm
  have hup : ⟪u, p⟫ = 0 := by
    have : K ⊆ {y | ⟪u, y⟫ = 0} := by
      refine closure_minimal (convexHull_min (fun y hy => (hO1 (subset_closure hy)).2.1) ?_)
        (isClosed_eq (by fun_prop) continuous_const)
      intro a ha b hb s t _ _ _
      simp only [mem_ofPred_eq] at *
      rw [inner_add_right, inner_smul_right, inner_smul_right, ha, hb]; ring
    exact this hpK
  have hp0 : p = 0 := hH.fixed_eq_zero hE hup hpfix
  rw [hp0] at hpK
  -- a finite spanning subset of `X` gives a linear function that is positive on the orbit
  obtain ⟨t, htX, ht⟩ := Submodule.fg_span_iff_fg_span_finset_subset X |>.1
    (IsNoetherian.noetherian (Submodule.span ℝ X))
  by_contra hw0
  have hpos : ∀ y ∈ closure O, 0 < ⟪y, ∑ x ∈ t, x⟫ := by
    intro y hy
    rw [inner_sum]
    have h0' : ∀ x ∈ t, 0 ≤ ⟪y, x⟫ := fun x hx => (hO1 hy).2.2 x (htX hx)
    refine lt_of_le_of_ne (Finset.sum_nonneg h0') fun h1 => ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg h0').1 h1.symm
    have h3 : ∀ x ∈ Submodule.span ℝ X, ⟪y, x⟫ = 0 := by
      intro x hx
      rw [ht] at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact h2 x hx
      | zero => exact inner_zero_right _
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
    have h4 : y = 0 := hH.orbit_total h0 hu0 (hO1 hy).2.1 fun φ hφ =>
      h3 _ (Submodule.subset_span (hX φ hφ x₀ hx₀))
    have h5 := (hO1 hy).1
    rw [h4, norm_zero] at h5
    exact hw0 (norm_eq_zero.1 h5.symm)
  obtain ⟨y, hy, hmin⟩ := hOc.exists_isMinOn ⟨w, subset_closure hwO⟩
    (f := fun y => ⟪y, ∑ x ∈ t, x⟫) (by fun_prop)
  have hK : K ⊆ {z | ⟪y, ∑ x ∈ t, x⟫ ≤ ⟪z, ∑ x ∈ t, x⟫} := by
    refine closure_minimal (convexHull_min (fun z hz => hmin (subset_closure hz)) ?_)
      (isClosed_le continuous_const (by fun_prop))
    intro a ha b hb s s' hs hs' h1
    simp only [mem_ofPred_eq] at *
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have := mul_le_mul_of_nonneg_left ha hs
    have := mul_le_mul_of_nonneg_left hb hs'
    have h2 : ⟪y, ∑ x ∈ t, x⟫ = s * ⟪y, ∑ x ∈ t, x⟫ + s' * ⟪y, ∑ x ∈ t, x⟫ := by
      rw [← add_mul, h1, one_mul]
    linarith
  have h1 := hK hpK
  simp only [mem_ofPred_eq, inner_zero_left] at h1
  exact absurd (hpos y hy) (not_lt.2 h1)

end Irr

/-- If a linear function is at most quadratic near the origin, then it is zero. -/
lemma lin_zero {a b : ℝ} (h : ∀ s : ℝ, s * a ≤ s ^ 2 * b) : a = 0 := by
  by_contra ha
  have h1 := h (a / (|b| + 1))
  have hb : 0 < |b| + 1 := by positivity
  have ha2 : 0 < a ^ 2 := by positivity
  have h2 : a / (|b| + 1) * a = a ^ 2 / (|b| + 1) := by ring
  have h3 : (a / (|b| + 1)) ^ 2 * b = a ^ 2 / (|b| + 1) * (b / (|b| + 1)) := by
    field_simp
  rw [h2, h3] at h1
  have h4 : b / (|b| + 1) < 1 := by rw [div_lt_one hb]; linarith [le_abs_self b]
  have h5 : 0 < a ^ 2 / (|b| + 1) := by positivity
  nlinarith

variable [MeasurableSpace E] [BorelSpace E]

lemma Gf_continuous {g : E → ℝ} (hg : Continuous g) (u : E) : Continuous (Gf g u) := by
  unfold Gf; fun_prop

/-- The group of all orthogonal maps that fix `u` and preserve `Gf g u` on `u^⊥`. -/
def Gam (g : E → ℝ) (u : E) : Subgroup (Q E) where
  carrier := {φ | φ u = u ∧ ∀ x, ⟪u, x⟫ = 0 → Gf g u (φ x) = Gf g u x}
  mul_mem' := fun {a b} ha hb => ⟨by rw [Q_mul, hb.1, ha.1], fun x hx => by
    rw [Q_mul, ha.2 _ (by rw [inner_inv_fix hb.1, hx]), hb.2 x hx]⟩
  one_mem' := ⟨rfl, fun _ _ => rfl⟩
  inv_mem' := fun {a} ha => ⟨inv_fix ha.1, fun x hx => by
    rw [← ha.2 _ (by rw [inner_inv_fix (inv_fix ha.1), hx]), Q_apply_inv]⟩

/-- The unit vector `x` is a maximum point of `Gf g u` on the equator `u^⊥`. The inequality is
stated in the homogeneous form, for all vectors of `u^⊥`. -/
structure MaxPt (g : E → ℝ) (u x : E) : Prop where
  hx : ‖x‖ = 1
  hux : ⟪u, x⟫ = 0
  le : ∀ z, ⟪u, z⟫ = 0 → Gf g u z ≤ Gf g u x * ‖z‖

lemma MaxPt.map {g : E → ℝ} {u x : E} (h : MaxPt g u x) {φ : Q E} (hφ : φ ∈ Gam g u) :
    MaxPt g u (φ x) :=
  ⟨by rw [Q_norm, h.hx], by rw [inner_inv_fix hφ.1, h.hux], fun z hz => by
    rw [hφ.2 x h.hux]; exact h.le z hz⟩

namespace Data

variable {g : E → ℝ} {q : E → E} {r : ℝ} (hd : Data g q r)
include hd

lemma Gf_hom (u : E) (t : ℝ) (x : E) : Gf g u (t • x) = t * Gf g u x := by
  rw [Gf, Gf, hd.hom, inner_smul_right]; ring

lemma exists_maxPt (hE : 3 ≤ Module.finrank ℝ E) (u : E) : ∃ x, MaxPt g u x := by
  obtain ⟨a, ha, hua, -⟩ := exists_unit_orth hE u u
  have hc : IsCompact (Metric.sphere (0 : E) 1 ∩ {x | ⟪u, x⟫ = 0}) :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨x, ⟨hx, hux⟩, h⟩ := hc.exists_isMaxOn ⟨a, by simpa using ha, hua⟩
    (Gf_continuous hd.g_continuous u).continuousOn
  refine ⟨x, by simpa using hx, hux, fun z hz => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · have := hd.Gf_hom u 0 0
    simp only [zero_smul, zero_mul] at this
    rw [this, norm_zero, mul_zero]
  · have h1 : Gf g u (‖z‖⁻¹ • z) ≤ Gf g u x :=
      h ⟨by simpa using norm_normalize hz0, by
        simp only [mem_ofPred_eq]; rw [inner_smul_right, hz, mul_zero]⟩
    rw [hd.Gf_hom, inv_mul_le_iff₀ (norm_pos_iff.2 hz0)] at h1
    linarith

lemma maxPt_nonneg {u x : E} (h : MaxPt g u x) : 0 ≤ Gf g u x := by
  have h1 := h.le ((-1 : ℝ) • x) (by rw [inner_smul_right, h.hux, mul_zero])
  rw [hd.Gf_hom, norm_smul, h.hx] at h1
  norm_num at h1
  linarith

/-- The gradient at a maximum point. -/
lemma maxPt_grad {u x : E} (h : MaxPt g u x) {y : E} (hy : ⟪u, y⟫ = 0) :
    ⟪q x, y⟫ - ⟪cen g u, y⟫ = Gf g u x * ⟪x, y⟫ := by
  have h0 := hd.maxPt_nonneg h
  have hr := hd.r0
  rw [← sub_eq_zero]
  refine lin_zero (b := (Gf g u x + r) * ‖y‖ ^ 2 / 2) fun s => ?_
  have h1 := h.le (x + s • y) (by rw [inner_add_right, inner_smul_right, h.hux, hy]; ring)
  have h2 := (abs_le.1 (hd.est x (x + s • y) h.hx)).1
  have h3 := defect_le h.hx (x + s • y)
  have h4 := mul_le_mul_of_nonneg_left h3 (add_nonneg h0 hr)
  rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h4
  have h5 : Gf g u x = ⟪q x, x⟫ - ⟪cen g u, x⟫ := by rw [Gf, hd.g_eq]
  have h6 : Gf g u (x + s • y) = g (x + s • y) - ⟪cen g u, x + s • y⟫ := rfl
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h.hx] at h2 h4 h6
  nlinarith

/-- The lower bound for the function near a maximum point. -/
lemma maxPt_lower {u x : E} (h : MaxPt g u x) {z : E} (hz : ⟪u, z⟫ = 0) :
    Gf g u x * ⟪x, z⟫ - r * (‖z‖ - ⟪x, z⟫) ≤ Gf g u z := by
  have h1 := hd.maxPt_grad h hz
  have h2 := (abs_le.1 (hd.est x z h.hx)).1
  have h3 : Gf g u z = g z - ⟪cen g u, z⟫ := rfl
  linarith

/-- If a differentiable function touches the maximum from above, then its derivative is given by
the values of `q` and `Cop` at any maximum point (Lemma 4 of the written proof). -/
lemma touch (hE : 3 ≤ Module.finrank ℝ E) {u v x : E} (h : ON u v) (hx : MaxPt g u x) {ψ : ℝ → ℝ}
    {ψ' : ℝ} (h0 : ψ 0 = Gf g u x) (hψ : HasDerivAt ψ ψ' 0)
    (hle : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x', MaxPt g (ut u v t) x' → Gf g (ut u v t) x' ≤ ψ t) :
    -⟪⟪q x, u⟫ • x + Cop q u x, v⟫ = ψ' := by
  have h1 := hd.hasDerivAt_Phi h 0 hx.hux
  have h2 : Dphi q u v 0 x = -⟪⟪q x, u⟫ • x + Cop q u x, v⟫ := by
    rw [Dphi, ut_zero, rot_zero h, rot_zero h, inner_add_left, inner_smul_left, conj_trivial,
      hd.Cop_symm u v x, real_inner_comm x v, real_inner_comm _ v]
    ring
  rw [← h2]
  have h3 : IsLocalMin (fun t => ψ t - Phi g u v t x) 0 := by
    filter_upwards [hle] with t ht
    have e : Phi g u v 0 x = Gf g u x := by rw [Phi, ut_zero, rot_zero h]
    rw [h0, e, sub_self]
    obtain ⟨x', hx'⟩ := hd.exists_maxPt hE (ut u v t)
    have h4 := hx'.le (rot u v t x) (rot_ut_orth h t hx.hux)
    rw [Q_norm, hx.hx, mul_one] at h4
    exact sub_nonneg.2 (h4.trans (ht x' hx'))
  have := h3.hasDerivAt_eq_zero (hψ.sub h1)
  linarith

end Data

end SymmetricProjections
