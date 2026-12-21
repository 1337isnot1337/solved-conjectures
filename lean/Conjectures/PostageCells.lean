import Conjectures.PostageShape

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

def mode (G : Board h V E) (v : V) : Local h E → Option (Fin h × Fin h)
  | .inl (a,j) => (G.row a v).map (fun i => (j,i))
  | .inr _ => none

def entry (G : Board h V E) (o : Fin h) (f : Data h V E) (v : V)
    (r : Local h E) (t : Input h E) : ℤ :=
  match mode G v r with
  | none => f (v,r,t)
  | some (j,i) => if (j ≠ o ∧ i = j) ∧ t = none then 1 else 0

def make (G : Board h V E) (o : Fin h) (f : Data h V E) (v : V) : Cell h E
  | none, t => (if t = none then 1 else 0) - ∑ r, entry G o f v r t
  | some r, t => entry G o f v r t

theorem make_layout (G : Board h V E) (o : Fin h) (f : Data h V E) :
    Layout G o (make G o f) := by
  constructor
  · intro v x
    unfold ran
    rw [sum_comm]
    simp only [← sum_mul,← Int.cast_sum,Fintype.sum_option,make,sub_add_cancel]
    simp
  intro a v i hi x j
  simp only [ran,make,entry,mode,hi,Option.map_some]
  by_cases h : j ≠ o ∧ i = j <;> simp [h]

omit [DecidableEq E] in
theorem make_poly (G : Board h V E) (o : Fin h) (v : V) (r : Row h E)
    (t : Input h E) : Poly (fun f => make G o f v r t) := by
  have he (l : Local h E) : Poly (fun f => entry G o f v l t) := by
    unfold entry
    cases mode G v l with
    | none => exact Poly.var _
    | some x => exact Poly.const _
  cases r with
  | none => exact (Poly.const _).sub (Poly.sum univ (fun l f => entry G o f v l t) he)
  | some l => exact he l

theorem stack_poly (G : Board h V E) (o : Fin h) (a : E) (e : Fin h → V)
    (r : Row h E) (t : Col h E) : Poly (fun f => stack (make G o f) o a e r t) := by
  rcases t with _|⟨i,m⟩
  · exact Poly.const _
  exact make_poly _ _ _ _ _

end
end Postage.Lift
