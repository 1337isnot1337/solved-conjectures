import Conjectures.Erdos1188CoveringSystems.Main

/-!
# Erdős 1188: sharp constants for minimal distinct covering systems

Entry point.  The main statement is `Erdos1188CoveringSystems.main_theorem`:
`log F(x) ~ (1 - log 2) x log x` and `k(x) ~ (1 - log 2) x`, where `F x`
counts minimal covering systems with distinct moduli in `[2,x]` (every class
has a private integer) and `k x` is their largest number of classes.

* `Basic`: definitions of covering systems over `ZMod`, `F`, `k`.
* `Toolkit`, `Construction`, `Combinatorics`, `Build`: the explicit
  construction (`Data.lower_bounds`, `build`).
* `Count`: the count of eligible moduli (`card_E0_ge`).
* `Analytic`: Chebyshev input (`hdiv_of_le`).
* `Mertens`: elementary prime-sum estimates (`smoothPartBound`,
  `mertens_tail_proved`), proved from Legendre's formula and `primorial ≤ 4^n`.
* `Main`: the asymptotic combination (`main_bound`, `lower_bound`,
  `main_theorem`).

`lower_bound` is unconditional.  `main_theorem` has the single hypothesis
`MartinsUpper` (Martins's upper bounds), which is not formalized here.
-/

#print axioms Erdos1188CoveringSystems.lower_bound
#print axioms Erdos1188CoveringSystems.main_theorem
#print axioms Erdos1188CoveringSystems.smoothPartBound
#print axioms Erdos1188CoveringSystems.mertens_tail_proved
