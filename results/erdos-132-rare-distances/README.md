# Erdős–Pach on rare distances

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the power lower bound and the theorems under incidence hypotheses without assumptions. Two bounds that allow arbitrary further points have Brass’s minimum-distance bound as an explicit hypothesis.

Among $`n`$ distinct points in the plane, a positive distance is rare if it occurs between at most $`n`$ unordered pairs of points and at least one pair.

## A power lower bound

**Partial theorem.** For some absolute $`c>0`$, every sufficiently large planar point set determines at least

```math
 c n^{1/32768}
```

rare distances. [Mehta](https://doi.org/10.5281/zenodo.24765427) previously proved that their number tends to infinity. The power bound gives an explicit rate.

[Read the proof](rate.md). For each long distance, repeatedly remove points with at most one neighbor at that distance. The main estimate bounds the **total** number of surviving edges across many distances at once. Lifting the original points to a paraboloid supplies a linear number of triples of reference points. Angular separation controls how often each triple can be used.

[Erdős problem 132](https://www.erdosproblems.com/132) also asks about two rare distances for every $`n\ge5`$. Neither that all-orders assertion nor the proposed nearly linear growth follows here. [Sources and earlier results](rate-sources.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1407)

[Jiacheng Shi’s registered Lean result](https://data.palomar-registry.org/entries/PALOMAR-2026-12-16-000044-v1.json) gives two rare distances for every $`n\ge5`$ and divergence of the minimum count. The power bound above supplies an explicit rate.

## Two rare lengths under incidence hypotheses

Scale the second-largest length to one. Write $D>1$ for the diameter. For $n\ge5$ assume every point meets a segment of length one or $D$. The [minimum-separation theorem](middle-separation.md) shows that a counterexample must have shortest distance $a$ satisfying

```math
 D-1\le a\lt 4(D^2-1).
```

For $D\le\sqrt{11}/3$ the [shorter-pair theorem](shorter-pair.md) sharpens this to

```math
 D-1\le a\lt \frac{1-\sqrt{1-4(D^2-1)}}{2}.
```

Under the same ratio and incidence assumptions there are two rare lengths if every point with just one unit neighbor either meets a diameter or has its unit neighbor off all diameters. The key step holds throughout the interval $d(1-d)\ge D^2-1$. If a point has two neighbors at distance $d$ on the same side of its farthest direction, they are closer than $d$ to each other. Thus a minimum distance in this interval occurs on at most $n$ pairs.

The [earlier angular argument](middle-distances.md) gives a tighter bound on total excess multiplicity over a smaller interval. The [scope and examples](middle-audit.md) illustrate the distinction.

## Verification

The power bound has a [self-review](REVIEW.md) and [finite exact checks](verify.py). The incidence arguments have [separate checks](check_middle.py). These are written results with author checks only. There is no independent review.

If you use the argument, please credit the authors of the work you rely on. Cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-132-rare-distances), along with the prior work used. When author context helps, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
