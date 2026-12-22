import Conjectures.EightCyclePlaneDefs
import Mathlib.Tactic.LinearCombination

/-! Two points determine at most one line. For a three-edge path
between nonincident ends the first slope is also uniquely determined. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

variable {F T : Type} [Field F] [AddCommGroup T]
  {π : F →+ T} {p q u v a b c : Site F T}


theorem xy (pa : hit π p a) (qa : hit π q a) :
    q.y-p.y = (q.x-p.x)*a.x := by rw [pa.1,qa.1]; ring

theorem xz (pa : hit π p a) (qa : hit π q a) :
    q.z-p.z = (q.x-p.x)*a.x^2 := by rw [pa.2.1,qa.2.1]; ring

theorem two (diff : p ≠ q) (pa : hit π p a) (qa : hit π q a)
    (pb : hit π p b) (qb : hit π q b) : a = b := by
  have ne : q.x-p.x ≠ 0 := sub_ne_zero.mpr (fun e => diff (along pa qa e.symm))
  exact through pa pb (mul_left_cancel₀ ne ((xy pa qa).symm.trans (xy pb qb)))

theorem slope (pa : hit π p a) (qa : hit π q a) (qb : hit π q b) :
    p.z-b.x^2*p.x-b.z = (a.x+b.x)*(p.y-b.x*p.x-b.y) := by
  have u := xy qa pa
  have v := xz qa pa
  rw [qb.1] at u
  rw [qb.2.1] at v
  linear_combination v - (a.x+b.x)*u

theorem three (off : ¬ hit π p b) (pa : hit π p a) (qa : hit π q a)
    (qb : hit π q b) (pc : hit π p c) (uc : hit π u c) (ub : hit π u b) :
    a = c ∧ q = u := by
  have ne : p.y-b.x*p.x-b.y ≠ 0 := by
    have nx : p.x-q.x ≠ 0 := sub_ne_zero.mpr (fun e => off ((along pa qa e).symm ▸ qb))
    have na : a.x-b.x ≠ 0 := sub_ne_zero.mpr (fun e => off (through qa qb e ▸ pa))
    have eq : p.y-b.x*p.x-b.y = (p.x-q.x)*(a.x-b.x) := by
      have h := xy qa pa
      rw [qb.1] at h
      linear_combination h
    rw [eq]
    exact mul_ne_zero nx na
  have equal := (slope pa qa qb).symm.trans (slope pc uc ub)
  have eq := through pa pc (add_right_cancel (mul_right_cancel₀ ne equal))
  subst c
  refine ⟨rfl,?_⟩
  by_contra h
  exact off (two h qa uc qb ub ▸ pa)

end
end EightCycle.Plane
