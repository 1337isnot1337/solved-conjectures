import Conjectures.ABSSRejectSwap

namespace ABSS.Reject
open Finset Real
open scoped Classical
noncomputable section

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] {p : V → S → ℝ}

theorem hybrid (p : V → S → ℝ) (E : (V → S) → (V → S) → Prop) :
    avg (law p) (fun x => avg (law p) (fun y =>
      chance (law fair) (fun r => E (mix r x y) (mix r y x)))) =
        avg (law p) (fun y => chance (law p) (fun x => E x y)) := by
  let F (x y : V → S) : ℝ := if E x y then 1 else 0
  let J (x : V → S) (r : V → Bool) := avg (law p) (fun y => F (mix r x y) (mix r y x))
  have e (x : V → S) : avg (law p) (fun y =>
      chance (law fair) (fun r => E (mix r x y) (mix r y x))) = avg (law fair) (J x) := by
    simp only [chance_eq]
    exact avg_comm (law p) (law fair) (fun y r => F (mix r x y) (mix r y x))
  simp only [e]
  rw [avg_comm (law p) (law fair) J]
  have j (r : V → Bool) : avg (law p) (fun x => J x r) =
      avg (law p) (fun x => avg (law p) (F x)) := swap p r F
  simp only [j,avg_const fair_total,chance_eq]
  exact avg_comm (law p) (law p) F

end
end ABSS.Reject
