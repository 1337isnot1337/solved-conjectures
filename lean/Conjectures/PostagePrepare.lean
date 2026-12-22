import Conjectures.PostageIsolate
import Conjectures.PostageGrid

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E}

abbrev Edge (G : Board h V E) := {x : E × (Fin h → V) // Fits G x.1 x.2}

def test (L : V → Cell h E) (o : Fin h) (x : Edge G) :=
  stack L o x.val.1 x.val.2

structure Prepared (G : Board h V E) (o : Fin h) (L : V → Cell h E)
    (D H : ℕ) : Prop extends Layout G o L where
  pos : 0 < D
  fact : (Fintype.card (Row h E)).factorial ∣ D
  solve : ∀ a e, Fits G a e → ∃ U d, Inverts (stack L o a e) U d ∧
    d ∣ D ∧ drift U (stack L o a e) D ≤ H

theorem prepared [Fintype V] (G : Board h V E) (o : Fin h) :
    ∃ L D H, Prepared G o L D H := by
  classical
  let F := fun (x : Edge G) (f : Data h V E) => test (make G o f) o x
  have hh := Nat.zero_lt_of_lt o.isLt
  obtain ⟨u,hu⟩ := specialize (F:=F) (sizes hh)
    (fun x r t => stack_poly G o _ _ r t) (fun x => one_stack o x.property)
  unfold Regular at hu
  choose U d hi using hu
  let L := make G o u
  let D := (Fintype.card (Row h E)).factorial * ∏ x, d x
  let b := fun x : Edge G => drift (U x) (F x u) D
  refine ⟨L,D,∑ x, b x,make_layout _ _ _,?_,dvd_mul_right _ _,?_⟩
  · exact mul_pos (Nat.factorial_pos _) (prod_pos (fun x _ => (hi x).pos))
  intro a e he
  let x : Edge G := ⟨(a,e),he⟩
  exact ⟨U x,d x,hi x,dvd_mul_of_dvd_right (dvd_prod_of_mem d (mem_univ x)) _,
    single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ x)⟩

end
end Postage.Lift
