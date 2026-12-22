import Conjectures.KMMInverse
import Conjectures.KMMLocal

/-!
# Spectrum of the parts and spectrum of the resolvent

The map `w = (z-m)⁻¹` takes the spectrum of a part of the operator to the
nonzero spectrum of the corresponding part of the resolvent.
-/

namespace KMM

open Complex ContinuousLinearMap Filter Set
open scoped InnerProductSpace LinearPMap Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {m : ℝ} {R P : H →L[ℂ] H}

/-- Points `w` that are zero or have `m+w⁻¹` in `U`. -/
def image (m : ℝ) (U : Set ℝ) : Set ℝ := {w | w = 0 ∨ m+w⁻¹ ∈ U}

theorem image_union (m : ℝ) (U V : Set ℝ) : image m (U ∪ V) = image m U ∪ image m V := by
  ext w; simp only [image, mem_union, mem_ofPred_eq]; tauto

theorem image_closed (m : ℝ) {U : Set ℝ} (hU : IsClosed U) : IsClosed (image m U) := by
  have h : ContinuousOn (fun w : ℝ => m+w⁻¹) {w | w ≠ 0} :=
    continuousOn_const.add (continuousOn_inv₀)
  have := h.isOpen_inter_preimage isOpen_ne hU.isOpen_compl
  rw [← isOpen_compl_iff]
  convert this using 1
  ext w; simp [image]

theorem image_compact {m e : ℝ} (he : 0 < e) {U : Set ℝ} (hU : IsClosed U)
    (hd : ∀ s ∈ U, e ≤ |s-m|) : IsCompact (image m U) := by
  refine (isCompact_closedBall (0:ℝ) e⁻¹).of_isClosed_subset (image_closed m hU) fun w hw => ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  rcases hw with rfl | hw
  · simp [he.le]
  · have h := hd _ hw
    rw [add_sub_cancel_left, abs_inv] at h
    exact (le_inv_comm₀ he (abs_pos.mpr fun h0 => by simp [h0] at h; linarith)).mp h

/-- A bounded self-adjoint operator bounded below at a real point is
invertible there. -/
theorem not_mem_of_bound {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) {w c : ℝ} (hc : 0 < c)
    (h : ∀ x, c*‖x‖ ≤ ‖B x-w • x‖) : w ∉ spectrum ℝ B := by
  rw [spectrum.notMem_iff, ← neg_sub, IsUnit.neg_iff]
  have hT : IsSelfAdjoint (B-algebraMap ℝ (H →L[ℂ] H) w) :=
    hB.sub (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all w))
  refine (isUnit_pow_iff two_ne_zero).mp ?_
  refine isUnit_of_forall_le_norm_inner_map _ (c := (⟨c^2, sq_nonneg c⟩ : NNReal)) (pow_pos hc 2) fun x => ?_
  have e : (B-algebraMap ℝ (H →L[ℂ] H) w) x = B x-w • x := by
    simp [Algebra.algebraMap_eq_smul_one]
  have e2 : ‖⟪((B-algebraMap ℝ (H →L[ℂ] H) w)^2) x, x⟫_ℂ‖ = ‖B x-w • x‖^2 := by
    rw [pow_two (B-algebraMap ℝ (H →L[ℂ] H) w), mul_at, sa_inner hT, inner_self_eq_norm_sq_to_K, e]
    simp
  rw [e2]
  calc
    ‖x‖^2*c^2 = (c*‖x‖)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (h x) 2

omit [CompleteSpace H] in
/-- An invertible shift is bounded below. -/
theorem bound_of_not_mem {B : H →L[ℂ] H} {w : ℝ} (h : w ∉ spectrum ℝ B) :
    (∃ c > 0, ∀ x, c*‖x‖ ≤ ‖B x-w • x‖) ∧ ∀ y, ∃ x, B x-w • x = y := by
  rw [spectrum.notMem_iff, ← neg_sub, IsUnit.neg_iff] at h
  obtain ⟨u, hu⟩ := h
  have e (x : H) : (u : H →L[ℂ] H) x = B x-w • x := by
    rw [hu]; simp [Algebra.algebraMap_eq_smul_one]
  refine ⟨⟨(‖(↑u⁻¹ : H →L[ℂ] H)‖+1)⁻¹, by positivity, fun x => ?_⟩, fun y =>
    ⟨(↑u⁻¹ : H →L[ℂ] H) y, ?_⟩⟩
  · rw [inv_mul_le_iff₀ (by positivity), ← e]
    calc
      ‖x‖ = ‖(↑u⁻¹ : H →L[ℂ] H) ((u : H →L[ℂ] H) x)‖ := by
        rw [← mul_at, u.inv_mul, one_at]
      _ ≤ ‖(↑u⁻¹ : H →L[ℂ] H)‖*‖(u : H →L[ℂ] H) x‖ := le_opNorm _ _
      _ ≤ _ := by gcongr; linarith
  · rw [← e, ← mul_at, u.mul_inv, one_at]

theorem proj_idem (hP : IsStarProjection P) (x : H) : P (P x) = P x :=
  congr($hP.isIdempotentElem x)

theorem proj_norm (hP : IsStarProjection P) (x : H) : ‖P x‖ ≤ ‖x‖ := by
  have h : ‖P x‖^2 = (⟪P x, x⟫_ℂ).re := by
    rw [← proj_idem hP, sa_inner hP.isSelfAdjoint, inner_self_eq_norm_sq_to_K,
      proj_idem hP]
    simp [← ofReal_pow]
  have h2 := (re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (P x) x)
  rcases (norm_nonneg (P x)).eq_or_lt with h3 | h3
  · rw [← h3]; exact norm_nonneg _
  · nlinarith

/-- Lower bounds on the two ranges of a projection combine. -/
theorem join_bound (hP : IsStarProjection P) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x u : H}
    (h1 : a*‖P x‖ ≤ ‖P u‖) (h2 : b*‖x-P x‖ ≤ ‖u-P u‖) : (a⁻¹+b⁻¹)⁻¹*‖x‖ ≤ ‖u‖ := by
  rw [inv_mul_le_iff₀ (by positivity)]
  have e1 : ‖P x‖ ≤ a⁻¹*‖u‖ := by
    rw [le_inv_mul_iff₀ ha]; exact h1.trans (proj_norm hP u)
  have e2 : ‖x-P x‖ ≤ b⁻¹*‖u‖ := by
    rw [le_inv_mul_iff₀ hb]; exact h2.trans (proj_norm hP.one_sub u)
  calc
    ‖x‖ = ‖P x+(x-P x)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith [add_le_add e1 e2])

/-- Points regular for the operator are regular for each reducing part. -/
theorem regular_part (hP : IsStarProjection P)
    (hr : ∀ x : A.domain, ∃ y : A.domain, (y : H) = P x ∧ A y = P (A x)) {z : ℂ}
    (hz : z ∉ spec A) : RegularOn A P z := by
  obtain ⟨⟨c, hc, hb⟩, hs⟩ := regular_iff.mp hz
  refine ⟨⟨c, hc, fun x _ => hb x⟩, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := hs y
  obtain ⟨x', h1, h2⟩ := hr x
  exact ⟨x', by rw [h1, proj_idem hP], by rw [h1, h2, ← map_smul, ← map_sub, hx, hy]⟩

section Resolvent

variable (hR : IsResolvent A m R)
include hR

/-- The shift of the operator in terms of the resolvent. -/
theorem shift_resolvent {w : ℝ} (hw : w ≠ 0) (x : A.domain) (y : H) (h : (x : H) = R y) :
    A x-((m+w⁻¹ : ℝ) : ℂ) • (x : H) = -(w⁻¹ • (R y-w • y)) := by
  rw [hR.apply x y h, h, Complex.coe_smul, add_smul, smul_sub, smul_smul, inv_mul_cancel₀ hw,
    one_smul]
  abel

theorem part_not_mem (hP : IsStarProjection P) (hc : ∀ x, P (R x) = R (P x)) {w : ℝ} (hw : w ≠ 0)
    (h : RegularOn A P ((m+w⁻¹ : ℝ) : ℂ)) : w ∉ spectrum ℝ (R*P) := by
  obtain ⟨⟨c, hc0, hb⟩, -⟩ := h
  have hN : IsSelfAdjoint (R*P) := by
    rw [isSelfAdjoint_iff, star_mul, hP.isSelfAdjoint.star_eq, hR.selfAdjoint.star_eq]
    ext x; exact hc x
  have hw' : 0 < |w| := abs_pos.mpr hw
  -- on the range of the projection
  have h1 (y : H) (hy : P y = y) : (|w| * (|w| * c)/(|w| * c+1))*‖y‖ ≤ ‖R y-w • y‖ := by
    obtain ⟨x, hx, _⟩ := hR.right y
    have h2 := hb x (by rw [hx, hc, hy])
    rw [shift_resolvent hR hw x y hx, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs, hx,
      le_inv_mul_iff₀ hw'] at h2
    have h3 : |w| * ‖y‖ ≤ ‖R y-w • y‖+‖R y‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul]
      calc
        ‖w • y‖ = ‖R y-(R y-w • y)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := by rw [add_comm]; exact norm_sub_le _ _
    have hwc : 0 < |w| * c := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  let a := |w| * (|w| * c)/(|w| * c+1)
  have ha : 0 < a := by positivity
  refine not_mem_of_bound hN (c := (a⁻¹+|w|⁻¹)⁻¹) (by positivity) fun x =>
    join_bound hP ha hw' ?_ (le_of_eq ?_)
  · have u1 : P ((R*P) x-w • x) = R (P x)-w • P x := by
      rw [map_sub, mul_at, hc, proj_idem hP, map_smul_of_tower]
    rw [u1]
    exact h1 _ (proj_idem hP x)
  · rw [map_sub, mul_at, hc, proj_idem hP, map_smul_of_tower, sub_sub_sub_cancel_left,
      ← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]

theorem part_regular (hP : IsStarProjection P) (hc : ∀ x, P (R x) = R (P x)) {w : ℝ} (hw : w ≠ 0)
    (h : w ∉ spectrum ℝ (R*P)) : RegularOn A P ((m+w⁻¹ : ℝ) : ℂ) := by
  obtain ⟨⟨c, hc0, hb⟩, hs⟩ := bound_of_not_mem h
  have hw' : 0 < |w| := abs_pos.mpr hw
  refine ⟨⟨|w|⁻¹ * (c*(‖R‖+1)⁻¹), by positivity, fun x hx => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := hR.mem_iff.mp x.2
    have hPy : P y = y := hR.injective (by rw [← hc, hy, hx])
    rw [shift_resolvent hR hw x y hy.symm, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := hb y
    rw [mul_at, hPy] at h1
    refine le_trans ?_ h1
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    rw [inv_mul_le_iff₀ (by positivity), ← hy]
    exact (le_opNorm _ _).trans (by gcongr; linarith)
  · obtain ⟨u, hu⟩ := hs (-(w • y))
    have h1 : R (P u)-w • P u = -(w • y) := by
      have := congr(P $hu)
      rwa [map_sub, mul_at, hc, proj_idem hP, map_smul_of_tower, map_neg, map_smul_of_tower,
        hy] at this
    obtain ⟨x, hx, _⟩ := hR.right (P u)
    refine ⟨x, by rw [hx, hc, proj_idem hP], ?_⟩
    rw [shift_resolvent hR hw x _ hx, h1, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hw,
      one_smul]

end Resolvent

end KMM
