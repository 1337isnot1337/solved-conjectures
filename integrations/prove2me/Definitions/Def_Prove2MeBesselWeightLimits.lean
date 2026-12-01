import Mathlib

namespace Prove2MeBesselWeightLimits

noncomputable def J0 (x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ)^m * (x/2)^(2*m) / (m.factorial : ℝ)^2

noncomputable def J1 (x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ)^m * (x/2)^(2*m+1) /
    ((m.factorial : ℝ)*((m+1).factorial : ℝ))

def PositiveZeros (z : ℕ → ℝ) : Prop :=
  StrictMono z ∧ (∀ n, 0 < z n ∧ J0 (z n)=0 ∧ J1 (z n)≠0) ∧
    ∀ x : ℝ, 0 < x → J0 x=0 → ∃ n, z n=x

noncomputable def lambda (z : ℕ → ℝ) (n : ℕ) : ℝ := (z n)^2

noncomputable def a (z : ℕ → ℝ) (n : ℕ) : ℝ := ((J1 (z n))⁻¹)^2

noncomputable def S (z : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, a z j

noncomputable def T (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, lambda z j * a z j

noncomputable def C (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  2*S z i + a z i - lambda z i/2

noncomputable def E (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  2*S z (i+1) - (lambda z i+lambda z (i+1))/4

noncomputable def K (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  S z (i+1) - T z (i+1)/(2*S z (i+1))

end Prove2MeBesselWeightLimits
