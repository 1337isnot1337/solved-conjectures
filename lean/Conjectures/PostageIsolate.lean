import Conjectures.PostageAssign
import Conjectures.PostageStack

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable [DecidableEq V]

def pick (f : Local h E → Index h E) (e : Fin h → V) : Data h V E :=
  fun x => if x.1 = e (f x.2.1).1 ∧ x.2.2 = some (f x.2.1).2 then 1 else 0

theorem pick_entry (o : Fin h) (he : Fits G a e) (f : Local h E → Index h E)
    {r : Local h E} {i : Fin h} {z : Port h E} (hr : f r = (i,z))
    (hf : mode G (e i) r = none) (j : Fin h) (w : Port h E) :
    make G o (pick f e) (e j) (some r) (some w) =
      if j = i ∧ w = z then 1 else 0 := by
  by_cases hj : j = i
  · subst j
    simp [make,entry,pick,hf,hr]
  simp only [make,entry]
  cases mode G (e j) r <;> simp [pick,hr,he.inj.eq_iff,hj]

theorem isolate (o : Fin h) (he : Fits G a e) (f : Local h E → Index h E)
    {r : Local h E} {i : Fin h} {z : Port h E} (hr : f r = (i,z))
    (hf : mode G (e i) r = none) (x : Col h E → ℝ) :
    ran (stack (make G o (pick f e)) o a e) x (some r) =
      (if some r = port a o then x none else 0) +
      (∑ j, (make G o (pick f e) (e j) (some r) none:ℝ) * x (first E j)) +
      x (some (i,some z)) := by
  rw [stacked]
  simp only [ran,Fintype.sum_option,vec,first,pick_entry o he f hr hf,sum_add_distrib]
  have hh (j : Fin h) :
      (∑ w : Port h E, ((if j = i ∧ w = z then 1 else 0 : ℤ):ℝ) *
        x (some (j,some w))) = if j = i then x (some (j,some z)) else 0 := by
    by_cases h : j = i <;> simp [h]
  simp only [hh]
  simp [add_assoc]

theorem one_stack (o : Fin h) (he : Fits G a e) :
    ∃ u, Function.Injective (ran (stack (make G o u) o a e)) := by
  obtain ⟨f,hf⟩ := assign o he
  refine ⟨pick f e,stack_injective (make_layout _ _ _) he ?_⟩
  intro x y hxy hn i z
  obtain ⟨r,hr,hfree⟩ := hf i z
  have h0 : x none = y none := by
    simpa only [(make_layout G o (pick f e)).port_stack he,ite_true] using
      congrFun hxy (port a o)
  have hx := congrFun hxy (some r)
  simp only [isolate o he f hr hfree,h0,hn,add_right_inj] at hx
  exact hx

end
end Postage.Lift
