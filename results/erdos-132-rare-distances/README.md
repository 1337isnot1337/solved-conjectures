# Erdős–Pach on rare distances

Among $`n`$ distinct points in the plane, a positive distance is rare if it occurs between at most $`n`$ unordered pairs of points and at least one pair.

**Partial theorem.** For some absolute $`c>0`$, every sufficiently large planar point set determines at least

```math
 c n^{1/32768}
```

rare distances. [Mehta](https://doi.org/10.5281/zenodo.24765427) previously proved that their number tends to infinity. The power bound gives an explicit rate.

[Read the proof](rate.md). For each long distance, repeatedly remove points with at most one neighbor at that distance. The main estimate bounds the **total** number of surviving edges across many distances at once. Lifting the original points to a paraboloid supplies a linear number of triples of reference points. Angular separation controls how often each triple can be used.

[Erdős problem 132](https://www.erdosproblems.com/132) also asks about two rare distances for every $`n\ge5`$. Neither that all-orders assertion nor the proposed nearly linear growth follows here. [Sources and earlier results](rate-sources.md) · [Open question](https://github.com/1337isnot1337/solved-conjectures/issues/1407)

**Verification.** Written proof with [self-review](REVIEW.md) and [finite exact checks](verify.py). The new bound has no Lean formalization or independent review.

If you use the argument, please credit the authors of the work you rely on. Cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-132-rare-distances), along with the prior work used. When author context helps, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
