import Conjectures.EightCyclePlaneForm
import Conjectures.EightCyclePlaneFibers

/-! Point-to-point paths. The two step lengths and slopes recover
the affine displacement and a lift of the height change. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

variable {F T : Type} [Field F] [AddCommGroup T]
  {π : F →+ T} {p q u v a b c : Site F T}

abbrev Triple (F T : Type) := Site F T × Site F T × Site F T

theorem height (pa : hit π p a) (qa : hit π q a) :
    q.w-p.w = π ((p.x-q.x)*a.y) := by
  rw [sub_mul,map_sub,sub_eq_sub_iff_add_eq_add,mul_comm q.x,mul_comm p.x,qa.2.2,
    add_comm (π _),pa.2.2]

def leftCode (p q : Site F T) (s : Triple F T) :=
  (p.x-s.2.1.x)*s.1.y + (s.2.1.x-q.x)*s.2.2.y - (p.x*q.y-p.y*q.x)

theorem leftCode_eq (pa : hit π p a) (ua : hit π u a) (ub : hit π u b) (qb : hit π q b) :
    leftCode p q (a,u,b) = (u.x-p.x)*(q.x-u.x)*(b.x-a.x) := by
  change (p.x-u.x)*a.y + (u.x-q.x)*b.y - (p.x*q.y-p.y*q.x) = _
  rw [pa.1,qb.1]
  linear_combination (u.x-p.x-q.x) * (ua.1 - ub.1)

variable [Fintype F] [Fintype T] {s t : Triple F T}

theorem left_fixed (h : s ∈ fourPaths (hit π) p q) :
    π (leftCode p q s) = q.w-p.w-π (p.x*q.y-p.y*q.x) := by
  rcases s with ⟨a,u,b⟩
  obtain ⟨_,_,_,pa,ua,ub,qb⟩ := (mem_filter.mp h).2
  change π ((p.x-u.x)*a.y + (u.x-q.x)*b.y - (p.x*q.y-p.y*q.x)) = _
  rw [map_sub,map_add,← height pa ua,← height ub qb,add_comm (u.w-p.w),sub_add_sub_cancel]

theorem left_turn (h : s ∈ fourPaths (hit π) p q) :
    Turn (q.x-p.x) (q.y-p.y) (q.z-p.z) (leftCode p q s) s.1.x := by
  rcases s with ⟨a,u,b⟩
  obtain ⟨ne,up,uq,pa,ua,ub,qb⟩ := (mem_filter.mp h).2
  rw [leftCode_eq pa ua ub qb]
  refine turn _ _ _ _ (fun e => ne (through ua ub e))
    (sub_ne_zero.mpr (fun e => up (along ua pa e)))
    (sub_ne_zero.mpr (fun e => uq (along ub qb e.symm))) (by ring) ?_ ?_
  · rw [← xy pa ua,← xy ub qb]; ring
  · rw [← xz pa ua,← xz ub qb]; ring

theorem left_inj (h : s ∈ fourPaths (hit π) p q)
    (g : t ∈ fourPaths (hit π) p q) (eq : s.1.x = t.1.x) : s = t := by
  rcases s with ⟨a,u,b⟩
  rcases t with ⟨a',u',b'⟩
  obtain ⟨ne,_,uq,pa,ua,ub,qb⟩ := (mem_filter.mp h).2
  obtain ⟨_,_,_,pa',ua',ub',qb'⟩ := (mem_filter.mp g).2
  have e := through pa pa' eq
  subst a'
  have off : ¬hit π q a := fun qa => ne (two uq ua qa ub qb)
  obtain ⟨rfl,rfl⟩ := three off qb ub ua qb' ub' ua'
  rfl

end
end EightCycle.Plane
