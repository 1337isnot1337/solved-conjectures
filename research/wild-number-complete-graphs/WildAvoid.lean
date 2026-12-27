import WildCuts

/-!
# Low cuts from degrees in the multigraph of missed pairs

The two special vertices have bits 1 and 2. Each occurrence of an endpoint
bit represents one incidence. All cuts contain vertex 0 (bit 1).
-/

namespace WildAvoid
open WildCuts

/-- Choose a partner for the first incidence, avoiding loops. Repeated
edges are allowed. Different orders can produce the same multigraph. -/
def realise : Nat → List Nat → List (List Nat)
  | 0, xs => if xs.isEmpty then [[]] else []
  | _ + 1, [] => []
  | n + 1, x :: xs =>
    (xs.eraseDups.filter (· != x)).flatMap fun y =>
      (realise n (xs.erase y)).map ((x + y) :: ·)

def together (a : Nat) : Bool := a &&& 2 != 0

/-- The vertices of degree two have bits 1 and 2. If adjacent, at least
two cuts keep them together at cost at most one. Otherwise some cut
separates them at cost zero. -/
theorem twoCentres :
    (let gs := realise 4 [1, 1, 2, 2, 4, 8, 16, 32]
     gs.length == 51 && gs.all (fun ms =>
      if ms.contains 3 then ((low ms 1).filter together).length ≥ 2
      else (low ms 0).any (fun a => !together a))) = true := by decide +kernel

/-- Bit 1 has degree two and bit 2 has degree zero. -/
theorem centreAndIsolate :
    (let gs := realise 3 [1, 1, 4, 8, 16, 32]
     gs.length == 12 && gs.all (fun ms =>
      (low ms 0).any (fun a => !together a))) = true := by decide +kernel

/-- If two vertices have degree three each, all four cuts keeping them
together have zero cost. -/
theorem threeParallel :
    (let gs := realise 3 [1, 1, 1, 2, 2, 2]
     gs.length == 1 && gs.all (fun ms =>
      ((low ms 0).filter together).length == 4)) = true := by decide +kernel

/-- On the four cuts keeping the two outside points together, each
ordinary double outside the three-coloured four-set contributes twice.
The list here keeps the legal cuts only. -/
theorem fourSet (costs : List Nat) (b d bound : Nat)
    (len : costs.length + b = 4)
    (total : costs.sum ≤ 2 * (d - 3))
    (budget : 2 * (d - 3) < (4 - b) * bound) :
    ∃ j ∈ costs, j < bound := by
  apply Decidable.byContradiction
  intro h
  have lower (xs : List Nat) (noLow : ¬ ∃ j ∈ xs, j < bound) :
      xs.length * bound ≤ xs.sum := by
    induction xs with
    | nil => exact Nat.le_of_eq (Nat.zero_mul bound)
    | cons x xs ih =>
      have first : bound ≤ x :=
        Nat.le_of_not_gt fun lt => noLow ⟨x, .head _, lt⟩
      have rest := ih (fun ⟨j, mem, lt⟩ => noLow ⟨j, .tail _ mem, lt⟩)
      rw [List.length_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm x xs.sum]
      exact Nat.add_le_add rest first
  have contradiction := lower costs h
  rw [← len, Nat.add_sub_cancel] at budget
  exact Nat.not_lt_of_ge (Nat.le_trans contradiction total) budget

end WildAvoid
