# Orders on the index of a half-circle

Use the [limit model](MODEL.md). All characters of $`S`$ below are
written additively, and are drawn from a countable set, so the
almost-everywhere statements for fixed characters hold simultaneously.

## 1. Coordinates of a half-circle

Fix a nonzero $`\chi`$ and a real lift $`b`$ of a starting point of
a half-circle. Choose a continuous homomorphism
$`\sigma:\mathbb R\to S`$ with $`\chi(\sigma(t))=t\bmod 1`$, by
extending the functional taking $`\chi`$ to 1 on the rational vector
space dual. In particular $`(\chi/m)(\sigma(t))=t/m\bmod 1`$.
Write points over this arc as

```math
u=\sigma(b+t)+l,\qquad 0\lt t\lt1/2,\qquad l\in L=\ker\chi.
```

This gives the product of ordinary length and Haar probability on $`L`$.
The homomorphism $`\pi:L\to\widehat{\mathbb Z}`$ given by

```math
(\chi/m)(l)=\pi(l)/m\bmod1
```

is surjective, dual to inclusion of
$`\mathbb Q\chi/\mathbb Z\chi`$ in the dual of $`L`$. Its kernel is
connected, having torsion-free dual $`\widehat S/\mathbb Q\chi`$.
Call $`j=\pi(l)`$ the index. Adding $`\sigma(1)`$ increases the index
by one.

Suppose at $`(x,z)`$ the colour is possible almost everywhere over
this arc. For almost every such base, its score here is just a
function $`f(j)`$. Indeed along the flow it is constant through the
open interval by [real constancy](MODEL.md#2-two-progression-rules-including-arbitrary-directions).
For clarity, the assertion on almost every line there can be applied
starting at almost every point of the arc, with the interval of times
that stays in this lift. Product integration then gives constancy in
$`t`$ for almost every $`l`$. Constancy on the connected kernel of
$`\pi`$ removes the other coordinate. This applies also for a
measurable starting point depending on $`(x,z)`$. Haar steps in $`L`$
at fixed $`t`$ now give both progression rules for $`f`$ on almost
every progression of indices with independent Haar start and step.
The function can be taken jointly measurable by averaging over the
unused coordinates.

## 2. Binary ordering with ties

Here is the needed order fact on $`J=\widehat{\mathbb Z}`$.
Suppose $`f:J\to[0,1]`$ satisfies the strict prohibition and adjacent
tie rule for almost every start and step. If $`f`$ is nonconstant,
its values on the two parity classes are ordered, with strict
inequality almost surely for independent points in opposite classes.
In particular

```math
\Pr[f(j)=a]\le 1/2\quad\text{for every }a,
\qquad f(j)\ne f(j+1)\quad\text{a.e.}
\tag{1}
```

The same fact applies on every coset of $`2^kJ`$ after rescaling,
if the restriction is nonconstant.

To see this, refine ties by the order that reads the binary digits
of the residue from the least significant upward as successive
binary digits after the radix point. Write $`d(j)`$ for this real
number. It is uniform for Haar $`j`$. The resulting order by
$`(f(j),d(j))`$ has a uniform rank $`g(j)`$ given by the measure of
predecessors. Indeed the continuous part has the usual distribution
ranks, and inside each positive-mass level the conditional distribution
of $`d`$ is continuous, filling the corresponding jump uniformly.
Independent points have distinct ranks almost surely. All pairs of
positions of a random three-term progression have joint distributions
absolutely continuous with respect to product Haar since multiplication
by two has finite-index image.

The refined order still forbids strict monotonicity. A tie at the
ends alone keeps the middle outside the two endpoints, an adjacent
tie forces all three equal, and in the all-equal case the first bit
where the step is nonzero puts the middle opposite both ends, apart
from null sets. Thus the [binary order proof](background/oscillation/orders.md#4-the-group-order)
applies to $`g`$ on the profinite integers, with generator 1.
In that proof it suffices to have the group progression prohibition
and uniform rank. In particular the two parity classes get the two
half-intervals, and all dyadic subintervals of ranks correspond
modulo null sets to single residue classes modulo powers of two.

The unrefined scores are nondecreasing in this rank almost surely.
Suppose a level $`A`$ of $`f`$ has positive measure in both parities.
Its rank interval then contains nonempty dyadic subintervals in
both halves. Thus $`A`$ contains modulo null sets two full classes
of opposite parity modulo a common power of two. For almost every
$`y\in A`$, the reflection $`s\mapsto 2y-s`$ preserves $`A`$ modulo
null sets by the tie rule and preservation of measure. The closed
subgroup of periods of $`1_A`$ therefore contains twice all
differences of such good points. It contains $`2J`$, since these
differences are dense within the differences of the two full classes,
including differences within a class, and an odd difference generates
the cyclic quotient by that power of two. Thus $`A`$ has full measure
in both classes, contradicting nonconstancy.

This proves strict ordering for independent points of opposite
parities. It also gives (1) for the paired points $`j,j+1`$.
Indeed the essential ranges are separated by a threshold, and
equality would have to occur there with positive mass on both sides.
Restriction to a coset is legitimate since both starts and steps
then have laws absolutely continuous with respect to Haar measure.
