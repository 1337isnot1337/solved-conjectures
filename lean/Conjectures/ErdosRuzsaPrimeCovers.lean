import Conjectures.ErdosRuzsaPrimeCovers.Main
import Conjectures.ErdosRuzsaPrimeCovers.Corollary

/-!
# Erdős–Ruzsa prime covers beyond the square root

Formalization of `results/erdos-ruzsa-prime-covers`, conditional on two cited published
theorems stated as explicit hypotheses: `MertensProductTheorem` and
`IwaniecLinearSieveCubeRoot`.

* `ErdosRuzsaPrimeCovers.main_theorem`: theorem (1) of the lower sieve note,
  `S(√N) ≥ (N V / L)(c M - C)`.
* `ErdosRuzsaPrimeCovers.bounded_cost`: the README statement (sparse-gaps (4)); with
  reciprocal cost at most `K`, arbitrary classes at the primes up to `N^{1/2 + c₀ e^{-K}}` leave
  at least `c₁ e^{-2K} N` integers uncovered once `L e^{-K} ≥ C₀`. `bounded_cost_eventually` is the
  same statement with a threshold for each `K`.
* `ErdosRuzsaPrimeCovers.estimate_two`, `ErdosRuzsaPrimeCovers.Momit_ge` and
  `ErdosRuzsaPrimeCovers.cover_cost`: sparse-gaps (2), (3) and (5).
-/
