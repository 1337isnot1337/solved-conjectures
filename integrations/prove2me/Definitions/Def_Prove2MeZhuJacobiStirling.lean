import Mathlib

namespace Prove2MeZhuJacobiStirling

open scoped BigOperators

def entry {R : Type*} [CommRing R] (a b : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, k+1 => entry a b n k +
      (a*((k+1 : ℕ) : R)^2+b*((k+1 : ℕ) : R))*entry a b n (k+1)

def row {R : Type*} [CommRing R] (a b x : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n+1), entry a b n k*x^k

abbrev Poly := MvPolynomial (Fin 3) ℤ

noncomputable def minor {n : ℕ} (I J : Fin n → ℕ) : Poly :=
  (Matrix.of fun i j =>
    row (MvPolynomial.X 0 : Poly) (MvPolynomial.X 1) (MvPolynomial.X 2) (I i+J j)).det

def CoefficientwisePositive : Prop :=
  ∀ (n : ℕ) (I J : Fin n → ℕ), StrictMono I → StrictMono J →
    ∀ d, 0 ≤ (minor I J).coeff d

end Prove2MeZhuJacobiStirling
