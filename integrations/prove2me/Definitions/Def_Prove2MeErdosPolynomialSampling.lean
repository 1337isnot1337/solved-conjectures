import Mathlib

namespace Prove2MeErdosPolynomialSampling

def IsUnitTuple {m : ℕ} (x : Fin m → ℂ) : Prop :=
  ∀ i, ‖x i‖ = 1

def IsSamplingMinimum {n : ℕ} (w : Fin (n + 1) → ℂ) (a : ℝ) : Prop :=
  IsLeast {r : ℝ | ∃ z : Fin n → ℂ, IsUnitTuple z ∧
    IsGreatest (Set.range fun j : Fin (n + 1) => ‖∏ i : Fin n, (w j - z i)‖) r} a

def IsRegularDesign {N : ℕ} (w : Fin N → ℂ) : Prop :=
  Function.Injective w ∧ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, (w j) ^ N = u

noncomputable def sharpValue (n : ℕ) : ℝ :=
  let N : ℝ := (n : ℝ) + 1
  N * Real.sin (Real.pi / (2 * N))

end Prove2MeErdosPolynomialSampling
