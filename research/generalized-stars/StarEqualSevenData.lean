import StarEqualExampleData

/-!
# Seven extremal families of four-sets on ten points

Labels zero through five retain the order of the six exceptional
families. Label six consists of all four-sets on the first six points
and the four-set on the remaining points. The invariant concerns the
four-sets, so extra host triples do not affect the distinction.
-/

namespace Stars.Eleven.Examples
open Finset

/-- The seven representatives in a fixed order. -/
def seven (i : Fin 7) : Finset (Finset (Fin 10)) :=
  if h : i.val < 6 then family ⟨i.val,h⟩
  else powersetCard 4 {0,1,2,3,4,5} ∪ powersetCard 4 {6,7,8,9}

theorem seven_eq (i : Fin 6) : seven i.castSucc = family i := dite_eq_left i.isLt

theorem ordinary_eq :
    seven 6 = powersetCard 4 {0,1,2,3,4,5} ∪ powersetCard 4 {6,7,8,9} := rfl

/-- The host uses exactly the triples in the displayed family. -/
def sevenHost (i : Fin 7) := (seven i).biUnion (powersetCard 3)

/-- The sum of squared intersection sizes over ordered pairs. -/
def sevenValue (i : Fin 7) : ℕ :=
  if h : i.val < 6 then value ⟨i.val,h⟩ else 1696

theorem seven_data (i : Fin 7) :
    (seven i).card = 16 ∧ (∀ F ∈ seven i, F.card = 4) ∧
    (∀ x : Fin 10, ((sevenHost i).filter ({x} ⊆ ·)).card ≤ 11) ∧
    moment (seven i) = sevenValue i := by
  by_cases h : i.val < 6
  · obtain ⟨count, size, _, cap, score⟩ := data ⟨i.val,h⟩
    unfold sevenHost seven sevenValue
    rw [dite_eq_left h, dite_eq_left h]
    exact ⟨count, size, cap, score⟩
  obtain rfl : i = 6 := Fin.ext (show i.val = 6 by omega)
  decide +kernel

theorem seven_distinct : ∀ i j, sevenValue i = sevenValue j → i = j := by decide +kernel

end Stars.Eleven.Examples
