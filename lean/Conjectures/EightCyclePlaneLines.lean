import Conjectures.EightCyclePlaneDirections
import Conjectures.EightCyclePlanePoints

/-! The two endpoint lines determine the image of the signed area
and the affine displacement used in the middle-slope test. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

variable {F T : Type} [Field F] [AddCommGroup T]
  {π : F →+ T} {p q u v a b c : Site F T}


theorem cross_height (pa : hit π p a) (pc : hit π p c) :
    π ((a.x-c.x)*p.x^2) = c.w-a.w := by
  have eq : (a.x-c.x)*p.x^2 = c.y*p.x - a.y*p.x := by
    linear_combination p.x * (pc.1 - pa.1)
  rw [eq,map_sub,← pc.2.2,← pa.2.2,add_sub_add_left_eq_sub]

def rightCode (a b : Site F T) (s : Triple F T) :=
  (a.x-s.2.1.x)*s.1.x^2 - (b.x-s.2.1.x)*s.2.2.x^2

variable [Fintype F] [Fintype T] {s t : Triple F T}

theorem right_fixed (h : s ∈ fourPaths (flip (hit π)) a b) :
    π (rightCode a b s) = b.w-a.w := by
  rcases s with ⟨p,c,q⟩
  obtain ⟨_,_,_,pa,pc,qc,qb⟩ := (mem_filter.mp h).2
  change π ((a.x-c.x)*p.x^2 - (b.x-c.x)*q.x^2) = _
  rw [map_sub,cross_height pa pc,cross_height qb qc,sub_sub_sub_cancel_left]

theorem right_cross (h : s ∈ fourPaths (flip (hit π)) a b) :
    Crossing a.x b.x (b.y-a.y) (b.z-a.z-(a.x+b.x)*(b.y-a.y))
      (rightCode a b s) s.2.1.x s.1.x s.2.2.x := by
  rcases s with ⟨p,c,q⟩
  obtain ⟨ne,ca,cb,pa,pc,qc,qb⟩ := (mem_filter.mp h).2
  have ha : hit π p a := pa
  have hc : hit π p c := pc
  have hd : hit π q c := qc
  have hb : hit π q b := qb
  refine ⟨sub_ne_zero.mpr (fun e => ca (through hc ha e.symm)),
    sub_ne_zero.mpr (fun e => cb (through hd hb e.symm)),
    sub_ne_zero.mpr (fun e => ne (along hc hd e)),?_,?_,rfl⟩
  · change b.y-a.y = (a.x-c.x)*p.x - (b.x-c.x)*q.x
    linear_combination ha.1 - hc.1 - hb.1 + hd.1
  · change _ = -(a.x-c.x)*(b.x-c.x)*(p.x-q.x)
    linear_combination ha.2.1 - hc.2.1 - hb.2.1 + hd.2.1 -
      (a.x+b.x)*(ha.1 - hc.1 - hb.1 + hd.1)

theorem right_inj (odd : (2:F) ≠ 0) (h : s ∈ fourPaths (flip (hit π)) a b)
    (g : t ∈ fourPaths (flip (hit π)) a b) (eq : rightCode a b s = rightCode a b t)
    (sl : s.2.1.x = t.2.1.x) : s = t := by
  have p := right_cross h
  rw [eq,sl] at p
  obtain ⟨px,qx⟩ := Crossing.injective odd p (right_cross g)
  rcases s with ⟨p,c,q⟩
  rcases t with ⟨p',c',q'⟩
  obtain ⟨_,_,_,pa,pc,_,qb⟩ := (mem_filter.mp h).2
  obtain ⟨_,_,_,pa',pc',_,qb'⟩ := (mem_filter.mp g).2
  have i := along pa pa' px
  have j := along qb qb' qx
  subst p' q'
  have k := through pc pc' sl
  subst c'
  rfl

end
end EightCycle.Plane
