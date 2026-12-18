import Conjectures.CostelloForms

namespace Costello
open Finset
noncomputable section

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]
  {a : I → ℤ}

def InvertibleAt (a : I → ℤ) (q : ℕ) : Prop :=
  ∀ i, a i ≠ 0 → IsUnit (a i : ZMod q)

def Rich (a : I → ℤ) : Prop :=
  ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ a i ≠ 0 ∧ a j ≠ 0 ∧ a k ≠ 0

theorem Rich.spare (h : Rich a) (i j : I) : ∃ k, k ≠ i ∧ k ≠ j ∧ a k ≠ 0 := by
  classical
  obtain ⟨u,v,w,huv,hvw,huw,hu,hv,hw⟩ := h
  by_contra! hh
  have hu' : u = i ∨ u = j := or_iff_not_imp_left.mpr fun hi => by
    by_contra hj;exact hu (hh u hi hj)
  have hv' : v = i ∨ v = j := or_iff_not_imp_left.mpr fun hi => by
    by_contra hj;exact hv (hh v hi hj)
  have hw' : w = i ∨ w = j := or_iff_not_imp_left.mpr fun hi => by
    by_contra hj;exact hw (hh w hi hj)
  grind

theorem Rich.others (h : Rich a) (i : I) :
    ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ a j ≠ 0 ∧ a k ≠ 0 := by
  obtain ⟨j,hj,_,haj⟩ := h.spare i i
  obtain ⟨k,hk,hkj,hak⟩ := h.spare i j
  exact ⟨j,k,hj,hk,hkj,haj,hak⟩

theorem energy_mul {z : ZMod q} (hz : IsUnit z) {f : ZMod q → ℝ}
    (h : UnitRange f) : ∑ t, ‖hat f (z*t)‖^2 ≤ 1 := by
  obtain ⟨u,rfl⟩ := hz
  exact (Equiv.sum_comp (u.mulLeft) (fun t => ‖hat f (t:ZMod q)‖^2)).le.trans
    (energy_le h)

theorem cross {z w : ZMod q} (hz : IsUnit z) (hw : IsUnit w)
    {f g : ZMod q → ℝ} (hf : UnitRange f) (hg : UnitRange g) :
    ∑ t, ‖hat f (z*t)‖ * ‖hat g (w*t)‖ ≤ 1 := by
  have hh : 2 * ∑ t, ‖hat f (z*t)‖ * ‖hat g (w*t)‖ ≤
      (∑ t, ‖hat f (z*t)‖^2) + ∑ t, ‖hat g (w*t)‖^2 := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun t _ => by nlinarith [sq_nonneg (‖hat f (z*t)‖ - ‖hat g (w*t)‖)]
  linarith [energy_mul hz hf,energy_mul hw hg]

end
end Costello
