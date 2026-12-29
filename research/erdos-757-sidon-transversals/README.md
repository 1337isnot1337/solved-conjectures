# Erdős 757 and perfect matchings

**Update, 29 December 2026.** [Peilin Liu’s 14 December manuscript](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/JSP-000621.pdf) gives the critical-system argument. [Xiru An’s account](https://github.com/TheJustinSunPrize/awards/pull/5822) describes the missing marked-centre case in that version and its repair in Lean. See also [Liu’s version 3](https://github.com/peilinliu66-dev/number-theory-notes/blob/408ba48498f5bb07c29dd7352c6378887fac37f5/JSP-000621.pdf) of 15 December. The [registered proof by An](https://data.palomar-registry.org/entries/PALOMAR-2026-12-22-000012-v1.json) gives the sharp proportion $`5/9`$ for finite sets of reals with at least five distinct positive distances on every four-point subset. The [earlier $`95/174`$ bound from this project](https://github.com/1337isnot1337/solved-conjectures/issues/1345#issuecomment-8011259136) is a partial result. The [project account](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/README.md) also credits the construction for the upper bound. We matched the statement and solution files to the registry hashes without rebuilding the proof.

**Earlier finite examples.** [Karam Gill, Theorem 1.1](https://zenodo.org/records/24521014/files/Erdos_757_Sidon_Extremizers%20%282%29.pdf#page=1) constructs integer $`(4,5)`$-sets of size $`12+9k`$ with largest Sidon subset of size $`7+5k`$ for every integer $`k\ge0`$. At $`k=2`$ the resulting upper bound, together with the Henning–Yeo lower bound used by Ma and Tang, gives $`f(30)=17`$. The [November deposit](https://zenodo.org/records/24521014) predates our lower bound. These ratios approach $`5/9`$ from above.

Research for [issue 1345](https://github.com/1337isnot1337/solved-conjectures/issues/1345),
11 December 2026. **Partial result.** This folder gives a reduction in one class,
with no improvement claimed to either universal bound.

## Target

[Erdős, problem 757](https://www.erdosproblems.com/757) asks for the
greatest $`c`$ for which every finite set $`S`$ of reals with at least
five distinct positive distances among each four points has a Sidon
subset of size at least $`c|S|`$. In a Sidon set, unordered pairs,
including repeated elements, have different sums. The source listing
cites Erdős (1997), *Some old and new problems in various branches of
combinatorics*. See also [Gyárfás–Lehel](https://doi.org/10.1006/jctb.1995.1028)
and [Ma–Tang, Problem 1.4 and Theorem 1.5](https://arxiv.org/abs/2602.23282).

On $`S`$ form the hypergraph $`H`$ of nonconstant three-term arithmetic
progressions. Four distinct points with an equal pair sum would have at
most four distinct distances. The only Sidon obstructions left are
therefore the triples of $`H`$. Thus the answer on $`n`$ points is
$`n-\tau(H)`$, with $`\tau`$ the minimum size of a transversal.
Distinct triples have different midpoints, since two pairs with the same
midpoint would give an equal pair sum on four distinct points. Neither
extreme point can be a midpoint. Applying this to the union of any
nonempty family of $`k`$ triples gives at least $`k+2`$ points.

The [bounds tracker](https://github.com/teorth/optimizationproblems/blob/fe73372607/constants/5b.md)
records $`8/15\le c\le 5/9`$. See [Ouahchi](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.pdf)
for the lower bound and [the reader construction](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed)
for the upper bound. Hence $`9\tau(H)\le4n`$ for all such sets would
settle the problem. [Gilson's Conjecture A](https://github.com/kyleglsn22-spec/open-problems-lab/tree/fe9f14889f/explorer/erdos757/aprime)
asks for $`9\tau(H)\le 3n+m`$ with $`m`$ the number of triples.
This would suffice since $`m\le n`$.

## What the reduction gives

For connected systems with $`m=n-2`$ and maximum degree at most three,
[the pairing theorems](pairing.md) reduce the stronger inequality to
finding exactly

```math
m-2\left\lfloor(3n+m)/9\right\rfloor
```

degree-three points, no two on a triple, whose incident triples can
be discarded leaving the other triples pairable by intersection. A
negative displayed target is automatic. The same test with
$`\lfloor4n/9\rfloor`$ tests the desired Sidon bound directly.
The proof converts an arbitrary successful choice with unmatched
triples to one of exactly the required size, without adding any new
centres. It also applies to the auxiliary near-cubic circuits in
[Case (A)](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889f/explorer/erdos757/aprime/CASEA.md).
A separate result treats deletion-critical subcubic systems.

The starting identity and earlier matching arguments are credited in the
proof. The extra step is to count incidences for **every subcollection**
of exposed components, use Hall's theorem, and preserve the assignments
on the Gallai–Edmonds separator. The test leaves open the existence of
a suitable choice at that size. It does not treat the higher-degree and
less dense cases of the original problem.

## Prior work checked

The [shared source screen](../erdos-757-stability/SOURCES.md) identifies
the exact target, related variants, records of bounds and venue limits.
For this approach I checked the [problem discussion](https://www.erdosproblems.com/forum/thread/757),
the formal-conjectures statement, Ma–Tang, the two bounds above and
Gilson's star, circuit, structure and negative-result notes. In particular,
the sufficient condition of Case (A) `3.6 uses **three** distinct
components for a single star to improve a score. Here one component
per restored star suffices to preserve a given score.

The branch and issue screen, citation searches, formal libraries,
research registries and project searches found no exact resolution.
The Ma–Tang paper is separate from their subset-sum problem. The
[Omega examples](https://github.com/the-omega-institute/trureturing/issues/9804)
address auxiliary assertions. Search coverage is limited by incomplete
indexes, truncated repository listings and inaccessible sources, including
the attempted historical PDF. The statement above follows the problem
record and modern sources. This is a written argument with no external
review or formal proof claimed.

## Reproducible spot checks

Run `python3 check.py` from this directory with assertions enabled. The
[checker](check.py) verifies the hypotheses, computes the transversal
number independently by branching on points of an uncovered edge, and
tries every admissible choice. It verifies simultaneous contact assignments
for positive deficiency at most the number of stars and the two-point
deletions for all paired choices. The two integer examples use the
incidences of classes 7 and 8 at 14 points in
[Gilson's catalogue](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889f/explorer/erdos757/tight/results/near_tight_classes.log.gz).
The checker regenerates the triples and tests the distance condition
directly. The other examples are abstract. These are finite checks of
Theorems 1 and 2, separate from their proofs.

```text
n m tau admissible simultaneous paired-sizes
3 1 1 1 0 []
7 5 3 2 0 []
14 12 6 23 22 [0]
14 12 6 24 23 [0]
11 10 4 19 9 [0, 2]
20 19 8 345 186 [1, 3]
```

## Counting the residual components

The [second argument](residual.md) bounds the slack in the proposed
inequality after maximizing the score and then the number of chosen stars.
It separates contributions of odd components with at most 13 triples from
the density term on the perfectly matched part. A 52-point integer example
shows why the density term cannot simply be discarded. Run
`python3 obstruction.py` for its arithmetic and incidence checks.

For the catalogue test, download the [near-tight list](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889f/explorer/erdos757/tight/results/near_tight_classes.log.gz)
and run `python3 residual.py near_tight_classes.log.gz`. The SHA-256 of the
compressed input used here is
`9ee89fd69e2a18b5d7832453392162145c3e4a7416edb5c637282c6f1f9d010f`.
The [check](residual.py) uses every subcubic record irrespective of its
realizability label. It recomputes the cover number and tests the count
on all 10,186 optimizing choices across 2,180 records, and the orientation
restrictions over 10,204 perfect matchings of their matched parts.
In 79 records at least one choice meets the numerical sufficient condition.
In 246 records at least one pairing gives an odd-edge component. No record
in this sample has a residual cubic point at an optimizing choice, so
the last incidence test in the proof is vacuous on this sample.
