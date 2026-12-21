import Conjectures.OddEquationAmplitude

namespace OddEquation.Design
open Finset
noncomputable section

variable {B : Type} [Fintype B] {E : B → Law} (P : Design E)

abbrev Site := Slot (Center E) × Arm P.k

def unitWeight : ℝ := (Fintype.card (Arm P.k) : ℝ)⁻¹

def location (u : P.Site) : ℝ :=
  base P.center u.1 + if marked u.1 then P.ρ * node u.2 else 0

def jump (θ : B → ℝ) (u : P.Site) : ℝ :=
  front E θ u.1 * (if marked u.1 then alt u.2 else 1) * P.unitWeight

omit [Fintype B] in
theorem unit_pos : 0 < P.unitWeight := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

omit [Fintype B] in
theorem unit_mass : (Fintype.card (Arm P.k) : ℝ) * P.unitWeight = 1 :=
  mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne'

omit [Fintype B] in
theorem location_in : InUnit P.location := by
  rintro ⟨u,x⟩
  cases u with
  | inl b => cases b <;> simp [location,base,marked]
  | inr j =>
    have h := P.stable.1 j x
    exact ⟨h.1.le,h.2.le⟩

omit [Fintype B] in
theorem location_Q : RationalVec P.location := by
  rintro ⟨u,x⟩
  cases u with
  | inl b => cases b <;> simp [location,base,marked,Q.zero,Q.one]
  | inr j =>
    have h : Q (node x) := Q.sum fun _ => Q.one.ite Q.one.neg
    have ha : Q (align (E j.1).a (E j.1).pivot j.2.val) :=
      (rational_dir _).mul (rational_dir _)
    exact ((P.reg.1.1 j).add (P.radiusQ.mul (ha.neg.mul ((Q.nat _).sub P.etaQ)))).add
      (P.radiusQ.mul h)

omit [Fintype B] in
theorem jump_Q {θ : B → ℝ} (hθ : RationalVec θ) : RationalVec (P.jump θ) := by
  rintro ⟨u,x⟩
  have ha : Q (alt x) := Q.prod fun _ => (Q.one.ite Q.one.neg).neg
  refine Q.mul (Q.mul ?_ (ha.ite Q.one)) (Q.nat _).inv
  cases u with
  | inl b => exact (Q.one.ite Q.one.neg).neg
  | inr j => exact (Q.one.neg.ite Q.one).mul (hθ _)

theorem site_sum (f : P.Site → ℝ) :
    ∑ u, f u = (∑ x, f (.inl true,x)) + (∑ x, f (.inl false,x)) +
      ∑ j, ∑ x, f (.inr j,x) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_bool]

end
end OddEquation.Design
