import Conjectures.PsEarPurity.FiniteCheck

/-!
# Evaluation of the finite check in three variables

The kernel evaluates the check in blocks of rows, which keeps each computation small.
-/

namespace PsEarPurity

private theorem three_0 : ∀ x ∈ (classesThree.drop 0).take 7,
    checkRow 5 7 (spec 3 [2, 3, 4] lowNumbers) (fun _ _ _ => false) classesThree x =
      true := by decide +kernel

private theorem three_7 : ∀ x ∈ (classesThree.drop 7).take 7,
    checkRow 5 7 (spec 3 [2, 3, 4] lowNumbers) (fun _ _ _ => false) classesThree x =
      true := by decide +kernel

private theorem three_14 : ∀ x ∈ (classesThree.drop 14).take 7,
    checkRow 5 7 (spec 3 [2, 3, 4] lowNumbers) (fun _ _ _ => false) classesThree x =
      true := by decide +kernel

private theorem three_21 : ∀ x ∈ (classesThree.drop 21).take 7,
    checkRow 5 7 (spec 3 [2, 3, 4] lowNumbers) (fun _ _ _ => false) classesThree x =
      true := by decide +kernel

private theorem three_28 : ∀ x ∈ (classesThree.drop 28).take 7,
    checkRow 5 7 (spec 3 [2, 3, 4] lowNumbers) (fun _ _ _ => false) classesThree x =
      true := by decide +kernel

private theorem three_35 : ∀ x ∈ (classesThree.drop 35).take 7,
    checkRow 5 7 (spec 3 [2, 3, 4] lowNumbers) (fun _ _ _ => false) classesThree x =
      true := by decide +kernel

/-- The check in three variables: with 6, 7, 8 divisors in the degrees two, three, four, with five
in degree `d - 1` and seven in degree `d - 2` no case is left. -/
theorem check_three : ∀ x ∈ classesThree,
    checkRow 5 7 (spec 3 [2, 3, 4] lowNumbers) (fun _ _ _ => false) classesThree x =
      true := by
  intro x hx
  have h : classesThree = (classesThree.drop 0).take 7 ++
    (classesThree.drop 7).take 7 ++
    (classesThree.drop 14).take 7 ++
    (classesThree.drop 21).take 7 ++
    (classesThree.drop 28).take 7 ++
    (classesThree.drop 35).take 7 := rfl
  rw [h] at hx
  simp only [List.mem_append] at hx
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
  · exact three_0 x hx
  · exact three_7 x hx
  · exact three_14 x hx
  · exact three_21 x hx
  · exact three_28 x hx
  · exact three_35 x hx

end PsEarPurity
