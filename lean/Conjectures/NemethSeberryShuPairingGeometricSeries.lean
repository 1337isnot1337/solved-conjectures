import Conjectures.NemethSeberryShuAlternativePairCoefficient
import Conjectures.NemethSeberryShuPairingGeometric

/-! Evaluating the infinite series of pairing contributions. -/

open Finset
open scoped BigOperators

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The sum of the coefficients over frequency multiplicities is precisely
the inverse square root of the Gram determinant. -/
theorem hasSum_frequencyPairCoefficient (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hgap : ∀ l, ‖centeredFourier S l‖ < 1) :
    HasSum (frequencyPairCoefficient S) (Real.exp (logDeterminantCorrection S)) := by
  rw [← pairingGeometricProduct_eq_exp_logDeterminantCorrection hp hS hgap]
  exact hasSum_wordMultiplicities_geometric (pairFrequencyWeight S)
    (fun _ => sq_nonneg _) (fun c => pow_lt_one₀ (norm_nonneg _) (hgap c.1.1) two_ne_zero)

/-- The even pairing terms sum to the determinant correction, with odd
pairing terms contributing zero. -/
theorem hasSum_pairingRookCoefficient (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hgap : ∀ l, ‖centeredFourier S l‖ < 1) :
    HasSum (pairingRookCoefficient (centeredCirculant S))
      (Real.exp (logDeterminantCorrection S)) := by
  let double (r : ℕ) := 2 * r
  have hinj : Function.Injective double := by
    intro a b hab
    change 2 * a = 2 * b at hab
    omega
  have hzero (n : ℕ) (hn : n ∉ Set.range double) :
      pairingRookCoefficient (centeredCirculant S) n = 0 := by
    have hn' : 2 * (n / 2) ≠ n := fun h => hn ⟨n / 2, h⟩
    exact (congrArg (pairingRookCoefficient (centeredCirculant S))
      (show n = 2 * (n / 2) + 1 by omega)).trans
        (pairingRookCoefficient_odd (centeredCirculant S) (n / 2))
  refine (hinj.hasSum_iff (f := pairingRookCoefficient (centeredCirculant S)) hzero).mp ?_
  have heven : pairingRookCoefficient (centeredCirculant S) ∘ double =
      frequencyPairCoefficient S := funext (pairingRookCoefficient_even hp S hS)
  rw [heven]
  exact hasSum_frequencyPairCoefficient hp hS hgap

end

end NemethSeberryShu
