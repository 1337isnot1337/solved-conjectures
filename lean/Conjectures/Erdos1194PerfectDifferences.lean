import Conjectures.Erdos1194PerfectDifferences.CloseLevels
import Conjectures.Erdos1194PerfectDifferences.Reduction
import Conjectures.Erdos1194PerfectDifferences.Assembly
import Conjectures.Erdos1194PerfectDifferences.Count
import Conjectures.Erdos1194PerfectDifferences.Digits
import Conjectures.Erdos1194PerfectDifferences.Schedule
import Conjectures.Erdos1194PerfectDifferences.Endpoints
import Conjectures.Erdos1194PerfectDifferences.Separation
import Conjectures.Erdos1194PerfectDifferences.SameLevel
import Conjectures.Erdos1194PerfectDifferences.SameLevelEnd
import Conjectures.Erdos1194PerfectDifferences.Omit
import Conjectures.Erdos1194PerfectDifferences.CloseCross
import Conjectures.Erdos1194PerfectDifferences.CloseCrossEnd
import Conjectures.Erdos1194PerfectDifferences.Pattern
import Conjectures.Erdos1194PerfectDifferences.FarBasic
import Conjectures.Erdos1194PerfectDifferences.FarCount
import Conjectures.Erdos1194PerfectDifferences.FarSat
import Conjectures.Erdos1194PerfectDifferences.FarFwd
import Conjectures.Erdos1194PerfectDifferences.Short
import Conjectures.Erdos1194PerfectDifferences.Good
import Conjectures.Erdos1194PerfectDifferences.Construct

/-!
# Erdős #1194: perfect difference sets with power-saving growth

Formalization of `results/erdos-1194-perfect-differences/`.

Main theorem (unconditional, axioms `propext`, `Classical.choice`, `Quot.sound` only):

* `Erdos1194PerfectDifferences.erdos1194_exponent_2_9999`: there is a set `A` of positive
  integers in which every `n ≥ 1` has exactly one representation `n = a - b` with `a, b ∈ A`,
  and a real constant `C` with `a ≤ C n^{2.9999}` for every such representation.

It is obtained from

* `exists_perfect_of_primary` (`Assembly`): for odd `p ≥ 2^400000`, `M ≥ 20000` with
  `8 * sidonCode (2M) (2M) < p`, a `Primary p M k₀` family (primary construction lemma,
  proof.md §3) gives such a set;
* `primaryOf` (`Construct`): a value of `Primary (9q) 20000 k0s` for every prime
  `q ≥ 2^(10^9)`, built from the deterministic endpoints of `Endpoints` with the free
  digits of each level chosen by finite counting (`Good`).

Submodules:

* `CloseLevels`: codes, digit separation and balanced-digit low parts (used by the main
  theorem), and the abstract tests and close-level algebra of codes.md §§3–4 with random
  fields (`close_levels_core`, `close_levels_no_repeated_difference`, `high_part_injective`;
  not used by the main theorem).
* `Reduction`, `Assembly`: stage conventions, separation lemma, selection, greedy replacement
  step and the reduction to the primary construction lemma.
* `Count`: finite counting (independence of coordinates, Markov, union bound).
* `Digits`, `Schedule`, `Endpoints`: digit polynomials, slot schedule of the three tests and
  the primary endpoints for `p = 9q`.
* `Separation`, `SameLevel`, `SameLevelEnd`: exact separation at one level (`stageOK_rows`).
* `Omit`: labels failing the identifier condition.
* `CloseCross`, `CloseCrossEnd`: exact separation of close levels (`close_cross_ne`).
* `Pattern`, `FarBasic`, `FarCount`, `FarSat`, `FarFwd`: the count of coincidences between
  far levels (`far_expect`, `card_Sat_le`, `fwd_expect`, `far_W_le`).
* `Short`: the count of short cross differences (`short_expect`, `short_bound`).
* `Good`: the choice of the free digits of each level by Markov's inequality and the union
  bound (`exists_good`, `omSeq`).
* `Construct`: the kept labels, the `Primary` family and the main theorem.
-/
