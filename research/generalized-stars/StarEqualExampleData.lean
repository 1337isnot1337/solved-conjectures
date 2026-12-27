import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin

/-!
# Six concrete ten-point families

The first four families have complete sides on 01234 and 01256.
The two further pairs of rim points either respect or cross the
partition 34, 56. Their assigned outsider pairs are equal or distinct.

In the last two families the centres are 012 and 345. Their main
pairs are 67 and 89. The last two members use the marked pairs
01 and 34 with swapped or mixed pairs of middle points.
-/

namespace Stars.Eleven.Examples
open Finset

private def grouped (X Y : Finset (Fin 10)) : Finset (Finset (Fin 10)) := {
  {0,1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4},
  {0,1,2,5}, {0,1,2,6}, {0,1,5,6}, {0,2,5,6}, {1,2,5,6},
  {3,7,8,9}, {4,7,8,9}, {5,7,8,9}, {6,7,8,9}, X, Y}

private def light (X Y : Finset (Fin 10)) : Finset (Finset (Fin 10)) := {
  {0,1,2,6}, {0,1,2,7}, {0,1,2,8}, {0,1,2,9}, {0,1,6,7}, {0,2,6,7}, {1,2,6,7},
  {3,4,5,6}, {3,4,5,7}, {3,4,5,8}, {3,4,5,9}, {3,4,8,9}, {3,5,8,9}, {4,5,8,9}, X, Y}

/-- Six lists of four-sets, indexed by the two final members. -/
def family : Fin 6 → Finset (Finset (Fin 10))
  | 0 => grouped {3,4,7,8} {5,6,7,8}
  | 1 => grouped {3,4,7,8} {5,6,7,9}
  | 2 => grouped {3,5,7,8} {4,6,7,8}
  | 3 => grouped {3,5,7,8} {4,6,7,9}
  | 4 => light {0,1,8,9} {3,4,6,7}
  | 5 => light {0,1,6,8} {3,4,7,9}

/-- Retain precisely the triples of the prescribed four-sets. -/
def host (i : Fin 6) := (family i).biUnion (powersetCard 3)

/-- Sum of squared intersection sizes over ordered pairs, including the diagonal. -/
def moment (E : Finset (Finset (Fin 10))) :=
  ∑ F ∈ E, ∑ T ∈ E, ((F ∩ T).card) ^ 2

def value : Fin 6 → ℕ
  | 0 => 1128
  | 1 => 1122
  | 2 => 1104
  | 3 => 1098
  | 4 => 1108
  | 5 => 1116

theorem distinct : ∀ i j, value i = value j → i = j := by decide +kernel

/-- Direct kernel checks use only the listed four-sets and their triples. -/
theorem data : ∀ i : Fin 6, (family i).card = 16 ∧ (∀ F ∈ family i, F.card = 4) ∧
    (host i).card = 36 ∧ (∀ x : Fin 10, ((host i).filter ({x} ⊆ ·)).card ≤ 11) ∧
    moment (family i) = value i := by decide +kernel

end Stars.Eleven.Examples
