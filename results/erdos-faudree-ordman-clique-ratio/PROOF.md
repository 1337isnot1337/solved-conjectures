# The sharp Erdős–Faudree–Ordman ratio

**Theorem.** Among simple graphs of order $n$ with at least one
edge, let $`R_n`$ be the maximum of
$`\mathrm{cp}(G)/(n^2\mathrm{cc}(G))`$. Here the partition and the
cover both refer to **edges**. Then

```math
 \lim_{n\to\infty}R_n=\frac1{56},
 \qquad R_{7t}\ge\frac1{56}+\frac{11}{392t}\quad(t\ge1).
```

Consequently the largest $c$ for which
$`\mathrm{cp}(G)/\mathrm{cc}(G)\gt c n^2`$ holds for infinitely
many orders is **exactly** $`1/56`$. This is the ratio part of
[Chung's question 66](https://fanchung.ucsd.edu/wp/ramsey_survey.pdf#page=14),
also stated [in the Erdős archive](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CpOverCc.html).
It is distinct from the question about the maximum difference.
The theorem makes no assertion about the exact maximum at each
finite order or the classification of all asymptotic extremizers.

## Proof

For the strict lower bound take the [four-periphery construction](PROFILES.md).
A central clique of size $`3t`$ is joined to four mutually anticomplete
cliques of size $t$. These give four covering cliques after adjoining the
center to each, and at least four are needed since a clique meets at
most one periphery. Give each cross edge weight one, each internal
center edge weight minus one and each internal peripheral edge weight
minus two. For a clique on $a$ central and $b$ other vertices,

```math
 ab-\binom a2-2\binom b2\le b(3-b)/2\le1 ,
```

by maximizing in the nonnegative integer $a$. Summing the weights
over any edge partition gives at least $`(7t^2+11t)/2`$ cliques.
Divide by $`4(7t)^2`$. Padding with up to six isolated vertices gives
the lower limit at all orders.

For the upper limit take a subsequence realizing the upper limit of
$`R_n`$ and graphs realizing the maxima. Their minimum cover sizes
$q$ can be taken constant after further extraction. Indeed along a
subsequence with $`q\to\infty`$ the bound by a single clique per
edge gives $`R_n\le1/(2q)\to0`$, impossible by the construction.
The case $`q=1`$ has the same zero limit.

For fixed $q$, record the set of covering labels containing each
nonisolated vertex. Distinct vertices are adjacent exactly when
their sets intersect. Pass to limiting proportions, discard types
of limiting mass zero using $`o(n^2)`$ individual edges, and
renormalize after deleting isolated vertices. If no positive
nonempty mass remains the ratio tends to zero. Otherwise this
normalization can only raise the upper bound sought.

Apply the [fixed-cutoff transfer](PROFILES.md#from-covers-to-a-finite-set-of-types)
on these positive types. Its program and rounding work for every
fixed $q$ since they only use finiteness of the type set. By
[passing to the limit in its dual](PROFILES.md#letting-the-cutoff-grow),
the upper limit of the normalized partition cost is at most
$`F=x^TYx/2`$ for some probability vector $x$ and symmetric $Y$
with zeroes on disjoint pairs. Each finite list of pairwise
intersecting types, repetitions allowed, has score at most one,
where the score is the sum over unordered pairs of positions.
In particular every diagonal is nonpositive. Missing types can be
given mass zero. The arguments use the score constraints only on
the retained types. They may also be restricted further when the
objective for fixed $Y$ is maximized over masses.

The bounds in the table are for the partition cost divided by the
squared order. To get the requested ratio divide each bound by
its minimum cover size $q$.

| Minimum cover size | Upper bound on $F$ | Proof |
| --- | --- | --- |
| 2 | $`1/44`$ | [Two covering cliques form a clique-star, allowing empty parts](CLIQUE-STARS.md#sharp-limits-with-two-and-three-peripheries) |
| 3 | $`3/56`$ | [Rational simplex certificate](SIMPLEX-CERTIFICATES.md#verified-three-cover-bound) |
| 4 | $`1/14`$ | [Star-or-square alternative](FOUR-GRAM.md), [star](FOUR-STAR.md) and [square](FOUR-SQUARE.md) |
| 5 | $`5/56`$ | [Full type](FIVE-STAR.md) and [neighborhood inequalities](FIVE.md) |
| 6 | $`857/8000`$ | [Two allocations on the six-label system](SIX.md) |
| 7 | $`1/8`$ | [Packing bound](PACKING.md), with a strict saving |
| 8 | $`(1-0.32\sqrt2)/4`$ | [Packing bound](PACKING.md) |
| At least 9 | $`1/8+q/270`$ | [Weighted rectangle and overlap estimate](PROFILES.md#overlap-of-the-two-endpoint-neighborhoods) |

For clarity, the small-cover certificates use finite mixed profiles
and zero-cost pure edge mass. They bound every feasible all-list dual
on the corresponding types by weak duality, since its diagonal entries
are nonpositive. At four and five labels, the
[matching](MATCHED.md) and [slope](SLOPE.md) bounds charge positive
scores in each clique before the different cliques are combined.
At six labels the matching bound alone suffices for that step.
For seven and eight, use the consequence of the matching bound
that the charge for a positive score $p$ is at least $`\sqrt2(2p-1)_+`$.

In every row $`F/q\le1/56`$. In particular for $`q\ge9`$,
$`F/q\le1/(8q)+1/270\le19/1080\lt1/56`$.
This proves the matching upper limit and hence the theorem.

## Status

Written proof with computer-assisted finite inequalities in
[Cinna Davis's project](https://github.com/1337isnot1337/solved-conjectures/issues/990).
The [audit](REVIEW.md) records the attribution, literature
search and verification limits. The [Lean proof](FORMALIZATION.md) uses different finite certificates in several cases. No external refereeing is claimed.
