import Conjectures.Erdos423Hofstadter.Hofstadter

/-!
# Erdős 423: omission bound for Hofstadter's sequence

Entry point for the formalization of the omission theorem of
`results/erdos-423-hofstadter/omissions.md`.

* `Erdos423Hofstadter.omission_lower_bound_of_shortIntervalPrimes`: for a set `A` of positive
  integers in which every sufficiently large element is a sum of at least two consecutive smaller
  elements, `#([1, X] \ A) ≥ log X / (600 log log X)` for all large `X`.
* `Erdos423Hofstadter.hofstadter_sub_self_lower_bound_of_shortIntervalPrimes`: for Hofstadter's
  sequence (OEIS A005243), `a_n - n ≥ log n / (600 log log n)` for all large `n`.

Both are conditional on the explicit hypothesis `ShortIntervalPrimes 23` (primes in short
intervals, a consequence of the prime number theorem with the de la Vallée Poussin error term,
which is not in Mathlib).  The growth theorem of `growth.md` is not formalized.
-/

