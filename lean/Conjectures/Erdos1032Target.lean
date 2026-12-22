import Conjectures.Erdos1032Vertex

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ}

/-- Which nominal output positions carry the exceptional first color.
On a shortened side all preimages are selected together. -/
def fire (a : Address k H R m) (w : Width H m) (s : World k)
    (f : Family) (y : Fin H × Fin m) : Prop :=
  s.2.1.dest = f.1 ∧
    match f.1, f.2 with
    | .inl _, false => y = a.left s
    | .inl _, true => a.col y.1 = a.col (a.right s).1 ∧ y.2 = (a.right s).2
    | .inr p, false =>
      let i := (s.1+1,p,y.1)
      s.2.1.special = true ∨
        (y.1 = (a.left s).1 ∧ w.fold i y.2 = w.fold i (a.left s).2)
    | .inr _, true => y = ((a.left s).1,(a.right s).2)

theorem fires (a : Address k H R m) (w : Width H m) (s : World k) (f : Family) :
    fire a w s f (a.read (a.word s f)) ↔ s.2.1.dest = f.1 := by
  rcases f with ⟨b,r⟩
  cases b <;> cases r <;> simp [fire,Address.boxL,Address.boxR,Address.padL,Address.padR]

def output (a : Address k H R m) (w : Width H m) (s : World k)
    (f : Family) (y : Fin H × Fin m) :=
  if fire a w s f y then f.z else f.c

def target (a : Address k H R m) (w : Width H m) (s : World k)
    (f : Family) (y : Fin H × Fin m) : Hue :=
  if fire a w s f y then
    if s.2.1.special ∧ f.2 then f.w else f.c
  else f.z

theorem out_safe (a : Address k H R m) (w : Width H m) (s : World k)
    (f : Family) (y : Fin H × Fin m) :
    output a w s f y ≠ target a w s f y ∧
      f.second s.2.1 ≠ target a w s f y := by
  unfold output target Family.second
  by_cases h : fire a w s f y
  · rw [ite_eq_left h,ite_eq_left h,h.1]
    simp only [true_and]
    split
    · exact ⟨f.zw,f.wc.symm⟩
    exact ⟨f.zc,f.wc⟩
  rw [ite_eq_right h,ite_eq_right h]
  exact ⟨f.zc.symm,(f.zsecond _).symm⟩

def padTarget (a : Address k H R m) (w : Width H m) (s : World k)
    (p : Pad) (r : Fin H) (i : Fin (w.size (s.1+1,p,r))) : Hue :=
  if s.2.1.dest = .inr p ∧ (s.2.1.special = true ∨
      (r = (a.left s).1 ∧ i = w.fold (s.1+1,p,r) (a.left s).2))
    then (Kind.tint (.inr p)).alt else p.1

theorem pad_fold (a : Address k H R m) (w : Width H m) (s : World k)
    (p : Pad) (r : Fin H) (x : Fin m) :
    padTarget a w s p r (w.fold _ x) = target a w s (.inr p,false) (r,x) := by
  simp [padTarget,target,fire,Family.z,Family.c,Kind.tint,Tint.base]

end
end Erdos1032
