import Conjectures.EightCyclePlaneSimple

/-! A two-step displacement with a prescribed area leaves at most
two choices for the first slope. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {d e f w a b c : F}

structure Turn (d e f w a : F) : Prop where
  area : w ≠ 0
  data : ∃ h, h ≠ 0 ∧ d*f-e^2 = w*h ∧ f = (2*a+h)*e - a*(a+h)*d

theorem turn (a b u v : F) (na : a ≠ b) (nu : u ≠ 0) (nv : v ≠ 0)
    (eq : d = u+v) (point : e = u*a+v*b) (square : f = u*a^2+v*b^2) :
    Turn d e f (u*v*(b-a)) a := by
  have h := sub_ne_zero.mpr na.symm
  refine ⟨mul_ne_zero (mul_ne_zero nu nv) h,b-a,h,?_,?_⟩ <;>
    rw [eq,point,square] <;> ring

theorem Turn.pair (u : Turn d e f w a) (v : Turn d e f w b) (ne : a ≠ b)
    {h : F} (eq : d*f-e^2 = w*h) : (a+b+h)*d = 2*e := by
  obtain ⟨h₁,_,p,q⟩ := u.data
  obtain ⟨h₂,_,r,s⟩ := v.data
  have ha := mul_left_cancel₀ u.area (p.symm.trans eq)
  have hb := mul_left_cancel₀ u.area (r.symm.trans eq)
  subst h₁ h₂
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination q - s

theorem Turn.unique_other (two : (2:F) ≠ 0) (u : Turn d e f w a)
    (v : Turn d e f w b) (z : Turn d e f w c) (ab : a ≠ b) (ac : a ≠ c) : b = c := by
  obtain ⟨h,h0,eq,_⟩ := u.data
  have p := u.pair v ab eq
  have q := u.pair z ac eq
  have nz : d ≠ 0 := by
    intro hd
    rw [hd,mul_zero] at p
    have he := (mul_eq_zero.mp p.symm).resolve_left two
    exact (mul_ne_zero u.area h0) (by simpa [hd,he] using eq.symm)
  exact add_left_cancel (add_right_cancel (mul_right_cancel₀ nz (p.trans q.symm)))

end
end EightCycle.Plane
