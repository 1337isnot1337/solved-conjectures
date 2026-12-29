import Conjectures.PsEarPurity.FiniteCheck

/-!
# Evaluation of the finite check in four variables, first part

The kernel evaluates the check in blocks of rows, which keeps each computation small.
-/

namespace PsEarPurity

theorem four_0 : ∀ x ∈ (classesFour.drop 0).take 8,
    checkRow 6 10 (spec 4 [2] fun _ => 9) conclFour classesFour x = true := by decide +kernel

theorem four_8 : ∀ x ∈ (classesFour.drop 8).take 8,
    checkRow 6 10 (spec 4 [2] fun _ => 9) conclFour classesFour x = true := by decide +kernel

theorem four_16 : ∀ x ∈ (classesFour.drop 16).take 8,
    checkRow 6 10 (spec 4 [2] fun _ => 9) conclFour classesFour x = true := by decide +kernel

theorem four_24 : ∀ x ∈ (classesFour.drop 24).take 8,
    checkRow 6 10 (spec 4 [2] fun _ => 9) conclFour classesFour x = true := by decide +kernel

theorem four_32 : ∀ x ∈ (classesFour.drop 32).take 8,
    checkRow 6 10 (spec 4 [2] fun _ => 9) conclFour classesFour x = true := by decide +kernel

end PsEarPurity
