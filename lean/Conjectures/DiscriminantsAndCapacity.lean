import Conjectures.DiscriminantsAndCapacity.Consequences
import Conjectures.DiscriminantsAndCapacity.Energy
import Conjectures.DiscriminantsAndCapacity.LowerBound
import Conjectures.DiscriminantsAndCapacity.UpperBound

/-!
# Pommerenke's questions on the discriminants of compact plane sets

For a compact set `E` in the plane let `Δ_n(E)` be the largest product
`∏_{i ≠ j} |w_i - w_j|` over all `n` points of `E`, and let `κ` be the capacity of `E`.

* `theorem_one`: `n ^ n * κ ^ (n (n - 1)) ≤ Δ_n(E)` for every compact set and `n ≥ 2`.
* `theorem_two`: `Δ_n(E) ≤ 16 ^ n * n ^ n * κ ^ (n (n - 1))` for every connected compact set and
  `n ≥ 2`.
* `theorem_three`: the lower bound for polynomials in several variables behind Theorem 1.

The capacity is defined in `Basic` as the transfinite diameter. `Energy` proves that it is the
logarithmic capacity in the sense of energy. `Consequences` contains the sharpness statements,
the bounds for the maximum `n`-th diameter and the approximants of the capacity.
-/
