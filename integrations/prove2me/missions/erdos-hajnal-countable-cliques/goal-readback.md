# G1 — English reading of the theorem statement

`Prove2MeErdosHajnalCountableCliques.ch_universality_and_sharp_cutoff` asserts the conjunction of the following two statements. Imported names are left unexpanded.

## First conjunct

Assume `Cardinal.mk (Set ℕ) = Cardinal.aleph 1`. Then there exists a single G of type `PairMarking 2 omegaOne` such that `AvoidsOmegaPlusTwo G` holds and the following requirement holds.

For every S of type `Set (Below omegaOne)` for which `S.Countable` is false, and for every α of type `Ordinal.{0}` with α < `omegaOne`, both of these assertions hold.

1. `HasClique G S α (· ≠ none)` holds. Its final argument is the predicate sending a value v to the proposition v ≠ `none`.
2. For every H of type `PairMarking 2 α`, if `AvoidsOmegaPlusTwo H` holds, then `ContainsInduced G S H` holds.

The same G must work for all these S, α and H. The first assertion for S and α has no hypothesis about H.

## Second conjunct

For every k of type ℕ and every G of type `PairMarking k omegaOne`, assume that for each S of type `Set (Below omegaOne)` for which `S.Countable` is false, there exist x in S, y in S and a proof h of x < y such that `G x y h ≠ none`. These witnesses may depend on S.

Then there exists c of type `Fin k` such that `HasClique G Set.univ (Ordinal.omega 0 + 1) (· = some c)` holds. Its final argument sends v to the proposition v = `some c`, with this one c fixed.

The second conjunct binds its own G. It has no assumption of the cardinal equality, no `AvoidsOmegaPlusTwo` hypothesis and no explicit positivity condition on k.
