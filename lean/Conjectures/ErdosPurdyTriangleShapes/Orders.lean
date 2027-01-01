import Conjectures.ErdosPurdyTriangleShapes.UnevenLevels

/-!
# Angles generating a level group of order `4 p`

With the quarter turn the angle `2 π a / (4 p)` generates a group of order `4 p` exactly when `a`
is prime to `p`, and every angle with such a group has this form up to sign.
-/

namespace ErdosPurdyTriangleShapes

open Finset
open scoped Classical Real

/-- The basic step of order `4 p`. -/
noncomputable def step (p : ℕ) : Real.Angle := ((2 * π / (4 * p) : ℝ) : Real.Angle)

/-- The angle `2 π a / (4 p)`. -/
noncomputable def angP (p a : ℕ) : Real.Angle := ((2 * π * a / (4 * p) : ℝ) : Real.Angle)

lemma angP_eq (p a : ℕ) : angP p a = a • step p := by
  unfold angP step
  rw [← Real.Angle.natCast_mul_eq_nsmul]
  congr 1; ring

lemma step_order {p : ℕ} (hp : 0 < p) : addOrderOf (step p) = 4 * p := by
  have h := order_angle (c := 1) (l := 4 * p) (by omega) (Nat.gcd_one_left _)
  unfold step
  rw [← h]; congr 2; push_cast; ring

lemma qt_eq {p : ℕ} (hp : 0 < p) : qt = p • step p := by
  unfold qt step
  rw [← Real.Angle.natCast_mul_eq_nsmul]
  congr 1
  have : (p : ℝ) ≠ 0 := by positivity
  field_simp; ring

lemma lev_eq {p a : ℕ} (hp : 0 < p) (h : Nat.Coprime p a) :
    lev qt (angP p a) = AddSubgroup.zmultiples (step p) := by
  refine le_antisymm ?_ ?_
  · unfold lev
    rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    · rw [qt_eq hp]; exact AddSubgroup.nsmul_mem_zmultiples _ _
    · rw [angP_eq]; exact AddSubgroup.nsmul_mem_zmultiples _ _
  · rw [AddSubgroup.zmultiples_le]
    have h1 := Nat.gcd_eq_gcd_ab p a
    rw [Nat.Coprime.gcd_eq_one h] at h1
    have h2 : step p = (p.gcdA a) • qt + (p.gcdB a) • angP p a := by
      rw [angP_eq, qt_eq hp, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul,
        mul_comm (p.gcdA a), mul_comm (p.gcdB a), ← h1, Nat.cast_one, one_zsmul]
    rw [h2]
    exact add_mem (AddSubgroup.zsmul_mem _ (q_mem _ _) _) (AddSubgroup.zsmul_mem _ (a_mem _ _) _)

lemma lev_card_angP {p a : ℕ} (hp : 0 < p) (h : Nat.Coprime p a) :
    Nat.card (lev qt (angP p a)) = 4 * p := by
  rw [lev_eq hp h, Nat.card_zmultiples, step_order hp]

lemma angP_finite {p a : ℕ} (hp : 0 < p) : 0 < addOrderOf (angP p a) := by
  rw [addOrderOf_pos_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨4 * p, by omega, ?_⟩
  rw [angP_eq, smul_comm, ← step_order hp, addOrderOf_nsmul_eq_zero, smul_zero]

/-- An angle killed by `4 p` is a multiple of the basic step. -/
lemma exists_multiple {p : ℕ} (hp : 0 < p) {α : Real.Angle} (h : (4 * p) • α = 0) :
    ∃ c : ℕ, c < 4 * p ∧ α = c • step p := by
  induction α using Real.Angle.induction_on with
  | _ x =>
    rw [← Real.Angle.natCast_mul_eq_nsmul, Real.Angle.coe_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    have hp' : (p : ℝ) ≠ 0 := by positivity
    have h1 : (x : Real.Angle) = m • step p := by
      unfold step
      rw [← Real.Angle.intCast_mul_eq_zsmul]
      congr 1
      rw [zsmul_eq_mul] at hm
      push_cast at hm
      field_simp; linarith
    refine ⟨(m % (4 * p : ℕ)).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos m (show (0 : ℤ) < (4 * p : ℕ) by omega)
      have := Int.emod_nonneg m (show ((4 * p : ℕ) : ℤ) ≠ 0 by omega)
      omega
    · rw [h1, ← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega)),
        ← step_order hp, mod_addOrderOf_zsmul]

/-- Up to sign the angles with a level group of order `4 p` are `2 π a / (4 p)`. -/
theorem exists_angP {p : ℕ} (hp : p.Prime) {α : Real.Angle} (h1 : α.cos ≠ 1) (h0 : α.cos ≠ 0)
    (hm : α.cos ≠ -1) (hcard : Nat.card (lev qt α) = 4 * p) :
    ∃ a : ℕ, 0 < a ∧ a < 2 * p ∧ a ≠ p ∧ α.cos = (angP p a).cos := by
  have hfin : Finite (lev qt α) := Nat.finite_of_card_ne_zero (by have := hp.pos; omega)
  have h2 : (4 * p) • α = 0 := by
    have := card_nsmul_eq_zero' (G := lev qt α) (x := ⟨α, a_mem qt α⟩)
    rw [hcard] at this
    exact congrArg Subtype.val this
  obtain ⟨c, hc, hα⟩ := exists_multiple hp.pos h2
  have h4 : (4 * p) • step p = 0 := by rw [← step_order hp.pos]; exact addOrderOf_nsmul_eq_zero _
  have hpi : (2 * p) • step p = (π : Real.Angle) := by
    rw [← two_qt, qt_eq hp.pos, mul_smul]
  have c0 : c ≠ 0 := by rintro rfl; rw [hα, zero_nsmul, Real.Angle.cos_zero] at h1; exact h1 rfl
  have c2 : c ≠ 2 * p := by
    rintro rfl; rw [hα, hpi, Real.Angle.cos_coe_pi] at hm; exact hm rfl
  have cp : ∀ b, α.cos = (b • step p).cos → b ≠ p := by
    rintro b hb rfl; rw [← qt_eq hp.pos, cos_qt] at hb; exact h0 hb
  by_cases hlt : c < 2 * p
  · exact ⟨c, by omega, hlt, cp c (by rw [hα]), by rw [angP_eq, hα]⟩
  · have h5 : α.cos = ((4 * p - c) • step p).cos := by
      have : (4 * p - c) • step p = -(c • step p) := by
        rw [eq_neg_iff_add_eq_zero, ← add_nsmul, Nat.sub_add_cancel hc.le, h4]
      rw [this, Real.Angle.cos_neg, hα]
    exact ⟨4 * p - c, by omega, by omega, cp _ h5, by rw [angP_eq, h5]⟩

end ErdosPurdyTriangleShapes
