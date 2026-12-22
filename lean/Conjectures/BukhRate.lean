import Conjectures.BukhRate.Finite

/-!
# The exact exponential rate for forbidden distances

Formalization of the main theorem of `results/bukh-independent-distances`, which answers Bukh's
question on algebraically independent distances negatively in every dimension at least two.

* `BukhRate.exact_rate`: for a nonempty compact set `B` of positive distances in dimension `d ≥ 2`,
  the greatest chromatic numbers over `k` positive dilates of `B` are finite, are at least `m⁻ᵏ`
  even for algebraically independent dilation factors, and have exponential rate exactly `1/m`.
  Here `m` is the supremal upper density of a measurable set avoiding `B`, and `0 < m ≤ 1/2`.
* `BukhRate.exists_independent_distances`: some `k` algebraically independent positive distances
  and a finite point set need at least `m⁻ᵏ ≥ 2ᵏ` colours, with `B = {1}`.
* `BukhRate.avoidDensity_eq_sInf`: the density identity for an arbitrary set of positive distances.
* `BukhRate.exists_colorable_iff`: a set of positive distances has a finite proper colouring exactly
  when it lies in some `[a, b]` with `0 < a`.
-/
