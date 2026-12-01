import Mathlib

namespace Prove2MeLassalleStrictLogConcavity

def accept (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([x], [])
  | y :: tail =>
    if y < x then
      let (s, popped) := accept x tail
      (s, y :: popped)
    else (x :: y :: tail, [])

def west (input : List ℕ) : List ℕ :=
  let (stack, output) := input.foldl (fun (s,o) x =>
    let (t,popped) := accept x s
    (t,o++popped)) ([],[])
  output ++ stack

def word {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn (fun i => (p i).val+1)

noncomputable def fertility {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun q : Equiv.Perm (Fin n) => west (word q)=word p)).card

noncomputable def row (k j : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Equiv.Perm (Fin (2*k+1)) =>
    (p ⟨0,by omega⟩).val+1 = j ∧ fertility p = 1)).card

end Prove2MeLassalleStrictLogConcavity
