import Conjectures.PsEarPurity.CheckFourFirst

/-!
# Evaluation of the finite check in four variables

The kernel evaluates the check in blocks of rows, which keeps each computation small.
-/

namespace PsEarPurity

private theorem four_40 : ∀ x ∈ (classesFour.drop 40).take 8,
    checkRow 6 10 (spec 4 [2] fun _ => 9) conclFour classesFour x = true := by decide +kernel

private theorem four_48 : ∀ x ∈ (classesFour.drop 48).take 8,
    checkRow 6 10 (spec 4 [2] fun _ => 9) conclFour classesFour x = true := by decide +kernel

private theorem four_56 : ∀ x ∈ (classesFour.drop 56).take 8,
    checkRow 6 10 (spec 4 [2] fun _ => 9) conclFour classesFour x = true := by decide +kernel

/-- The check in four variables: nine quadratic divisors, six divisors of degree `d - 1` and ten of
degree `d - 2` leave only the cases in `conclFour`. -/
theorem check_four : ∀ x ∈ classesFour,
    checkRow 6 10 (spec 4 [2] fun _ => 9) conclFour classesFour x = true := by
  intro x hx
  have h : classesFour = (classesFour.drop 0).take 8 ++
    (classesFour.drop 8).take 8 ++
    (classesFour.drop 16).take 8 ++
    (classesFour.drop 24).take 8 ++
    (classesFour.drop 32).take 8 ++
    (classesFour.drop 40).take 8 ++
    (classesFour.drop 48).take 8 ++
    (classesFour.drop 56).take 8 := rfl
  rw [h] at hx
  simp only [List.mem_append] at hx
  rcases hx with ((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx
  · exact four_0 x hx
  · exact four_8 x hx
  · exact four_16 x hx
  · exact four_24 x hx
  · exact four_32 x hx
  · exact four_40 x hx
  · exact four_48 x hx
  · exact four_56 x hx

end PsEarPurity
