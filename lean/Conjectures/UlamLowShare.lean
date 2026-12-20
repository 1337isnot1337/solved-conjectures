import Conjectures.UlamLowSame
import Conjectures.UlamLowShape

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n} {u v w : Fin k → ℝ}

theorem one_coord (c : Caps S u v w) (i : Fin k) (x : Tuple S)
    (a : Fin 3) (ha : a = 0 ∨ a = 2) :
    prob (fun y => same i x y ∧ together x y a) ≤
      (n:ℝ)/(S i).card * ∏ j ∈ univ.erase i, v j := by
  let P (j : Fin k) (t : ↥(S j)) :=
    (j = i → t.val 1 = (x i).val 1) ∧ t.val a = (x j).val a
  apply prescribed i P
  · intro y e j
    refine ⟨?_,(e.2 j).symm⟩
    intro eq
    subst j
    exact e.1
  · simpa [P] using pair_prob c i x a ha
  intro j _
  refine (prob_mono (F:=fun t : ↥(S j) => t.val a = (x j).val a) (fun _ h => h.2)).trans ?_
  refine sub_prob (c.active j) (fun t => t a = (x j).val a) ?_
  rcases ha with rfl|rfl
  · exact c.x j _
  exact c.z j _

theorem two_coord (c : Caps S u v w) (i : Fin k) (x : Tuple S) :
    prob (fun y => same i x y ∧ together x y 0 ∧ together x y 2) ≤
      1/(S i).card * ∏ j ∈ univ.erase i, w j := by
  let P (j : Fin k) (t : ↥(S j)) := (j = i → t.val 1 = (x i).val 1) ∧
    t.val 0 = (x j).val 0 ∧ t.val 2 = (x j).val 2
  apply prescribed i P
  · intro y e j
    refine ⟨?_,(e.2.1 j).symm,(e.2.2 j).symm⟩
    intro eq
    subst j
    exact e.1
  · simpa [P] using triple_prob i x
  intro j _
  refine (prob_mono (F:=fun t : ↥(S j) =>
    t.val 0 = (x j).val 0 ∧ t.val 2 = (x j).val 2) (fun _ h => h.2)).trans ?_
  exact sub_prob (c.active j) (fun t => t 0 = (x j).val 0 ∧ t 2 = (x j).val 2)
    (c.pair j _ _)

end
end Ulam.Low
