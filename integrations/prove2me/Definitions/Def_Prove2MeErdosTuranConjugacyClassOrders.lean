import Mathlib

namespace Prove2MeErdosTuranConjugacyClassOrders

noncomputable def primePowerCutoff (n : ℕ) (x : ℝ) : ℝ :=
  let L := Real.log (n : ℝ)
  (2 * Real.pi / Real.sqrt 6) * (Real.sqrt (n : ℝ) / L) *
    (1 + (5 * Real.log L - x) / L)

def CoversPrimePowers {n : ℕ} (x : ℝ) (μ : Nat.Partition n) : Prop :=
  ∀ p r : ℕ, p.Prime → 1 ≤ r →
    ((p ^ r : ℕ) : ℝ) ≤ primePowerCutoff n x → p ^ r ∣ μ.parts.lcm

end Prove2MeErdosTuranConjugacyClassOrders
