import Conjectures.EightCycleQuadDefs
import Mathlib.FieldTheory.Finite.GaloisField

/-! A point has three affine coordinates and a height. A line has
a slope, two intercepts and a height at parameter zero. Heights are
measured through an additive map. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

@[ext] structure Site (F T : Type) where
  x : F
  y : F
  z : F
  w : T

def coords (F T : Type) : Site F T ≃ F × F × F × T where
  toFun p := (p.x,p.y,p.z,p.w)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {F T : Type} [Fintype F] [Fintype T] : Fintype (Site F T) :=
  Fintype.ofEquiv _ (coords F T).symm

theorem site_size (F T : Type) [Fintype F] [Fintype T] :
    Fintype.card (Site F T) = Fintype.card F ^ 3 * Fintype.card T := by
  rw [Fintype.card_congr (coords F T),Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  ring

variable {F T : Type} [Field F] [AddCommGroup T]
  {π : F →+ T} {p q u v a b c : Site F T}


def hit (π : F →+ T) (p a : Site F T) : Prop :=
  p.y = a.x*p.x + a.y ∧ p.z = a.x^2*p.x + a.z ∧ p.w + π (a.y*p.x) = a.w

def line (π : F →+ T) (p : Site F T) (s : F) : Site F T :=
  ⟨s,p.y-s*p.x,p.z-s^2*p.x,p.w+π ((p.y-s*p.x)*p.x)⟩

theorem hit_line (π : F →+ T) (p : Site F T) (s : F) : hit π p (line π p s) := by
  simp [hit,line]

theorem through (pa : hit π p a) (pb : hit π p b) (h : a.x = b.x) : a = b := by
  have h₁ : a.y = b.y := add_left_cancel (pa.1.symm.trans (by rw [h,← pb.1]))
  have h₂ : a.z = b.z := add_left_cancel (pa.2.1.symm.trans (by rw [h,← pb.2.1]))
  exact Site.ext h h₁ h₂ (pa.2.2.symm.trans (by rw [h₁,pb.2.2]))

theorem along (pa : hit π p a) (qa : hit π q a) (h : p.x = q.x) : p = q := by
  refine Site.ext h (by rw [pa.1,qa.1,h]) (by rw [pa.2.1,qa.2.1,h]) ?_
  apply add_right_cancel (b := π (a.y * q.x))
  rw [← h,pa.2.2,h,qa.2.2]

end
end EightCycle.Plane
