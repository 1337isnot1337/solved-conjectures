import Conjectures.OddEquationRound
import Conjectures.OddEquationLipschitz
import Mathlib.Analysis.Real.Sqrt

namespace OddEquation
open Finset
noncomputable section

variable {B : Type} [Fintype B] (E : B → Law) {r n : ℕ}

def cost (r : ℕ) : B ⊕ Fin r → ℝ
  | .inl b => (E b).loss r
  | .inr _ => 1

def scale (r : ℕ) := Real.sqrt (∑ i, cost E r i ^ 2)

def tests (r n : ℕ) : ∀ i, Test r n (cost E r i)
  | .inl b => ⟨(E b).stat,(E b).stat_pin,fun hp hq _ h => (E b).stat_le hp hq h⟩
  | .inr c => ⟨amount c,fun h j => amount_pin h j c,fun hp hq _ h => amount_le hp hq h c⟩

theorem discrepancy {p : Paint r n} (hp : Distribution p) :
    ∃ χ : Fin n → Fin r,
      (∀ b, |(E b).stat (indicate χ) - (E b).stat p| ≤ scale E r * Real.sqrt n) ∧
      ∀ c, |amount c (indicate χ) - amount c p| ≤ scale E r * Real.sqrt n := by
  obtain ⟨χ,hχ⟩ := Test.round_sq (tests E r n) hp
  have h (i : B ⊕ Fin r) :
      |(tests E r n i).f (indicate χ) - (tests E r n i).f p| ≤ scale E r * Real.sqrt n := by
    have hh := Real.sqrt_le_sqrt (hχ i)
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (Nat.cast_nonneg n),mul_comm] at hh
    exact hh
  exact ⟨χ,fun b => h (.inl b),fun c => h (.inr c)⟩

end
end OddEquation
