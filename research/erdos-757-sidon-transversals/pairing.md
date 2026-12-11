# Removing stars to obtain a perfect matching

This is a partial reduction for [Erdős problem 757](https://www.erdosproblems.com/757).
The open step is to prove existence at the required size. The [research note](README.md)
describes the relation to distances.

## Setup and statement

Let $`H`$ be a connected 3-uniform hypergraph on $`n`$ points with $`m\ge 1`$
triples and maximum degree at most three. Assume

- $`n-m\in\{1,2\}`$,
- every nonempty **proper** family of $`k`$ triples spans at least $`k+2`$ points.

Call a set $`I`$ of degree-three points admissible if no triple contains two
of them. Removing their stars deletes $`3h`$ distinct triples, where $`h=|I|`$.
Let $`G_I`$ have the remaining triples as vertices, adjacent when they meet.
Write $`d(I)`$ for the number of vertices missed by a maximum matching of
$`G_I`$. Say that $`I`$ is paired if $`d(I)=0`$, allowing the empty graph.

**Theorem 1.** If $`h\ge d(I)`$, there is a paired subset of $`I`$ of size
$`h-d(I)`$. More precisely, one can choose a maximum matching and assign its
missed vertices to distinct members of $`I`$ so that each missed triple
meets a triple of the corresponding star. The assigned stars can be restored
in any order, extending the matching without changing any existing pair.

**Theorem 2.** Let $`t`$ be an integer and put $`L=m-2t`$. If $`L\ge0`$, then

```math
\tau(H)\le t
\quad\Longleftrightarrow\quad
\text{there is a paired admissible set of size exactly }L.
```

Here $`\tau`$ is the fewest points meeting every triple. If $`L\lt 0`$ the
bound is automatic. Moreover, from any paired set of size at least two one
can remove any prescribed point and some second point to obtain a paired set.

The hypotheses need no additional forbidden configurations. They include
the saturated subcubic progression systems with $`m=n-2`$ and also the
auxiliary circuits in [Gilson, Case (A), section 0](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889f/explorer/erdos757/aprime/CASEA.md).
For the latter, $`n=9k+2`$ and $`m=9k+1`$. The question whether $`\tau\le 4k`$
is exactly the search for $`k+1`$ points with a perfectly matchable remainder.

## Proof of Theorem 1

Assume $`d=d(I)>0`$, so $`I`$ is nonempty. Use the
[Gallai–Edmonds decomposition, Theorem 3.1](https://web.eecs.umich.edu/~pettie/matching/Cheriyan-matrix-mult-algs-for-Edmonds-Galai-decomp.pdf#page=7)
of $`G_I`$. Let $`D`$ consist of vertices missed by some maximum matching,
$`A`$ their external neighbours and $`C`$ the rest. The components of
$`G_I[D]`$ are factor-critical, meaning that deleting any one vertex of
such a component leaves a graph with a perfect matching. Write $`q`$ for
their number. The graph on $`C`$ has a perfect matching, $`A`$ can be
matched into distinct components of $`D`$, and $`d=q-|A|`$.

Make a bipartite graph with those components on the left and $`A\sqcup I`$
on the right. A component is adjacent to a triple in $`A`$ if they share a
point, and to a point in $`I`$ if one of its three deleted triples meets the
component. We claim that Hall's condition holds on the left.

Take any nonempty collection of $`u`$ left vertices. Let $`P`$ be the union
of the points on their triples. Different components have disjoint point sets.
If the selected components have $`r`$ triples in total, then
$`|P|\ge r+2u`$ by the proper-family hypothesis applied separately to each
component. Count incidences of points in $`P`$ with triples outside the
selected components. Their number is

```math
3|P|-3r-\sum_{p\in P}(3-\deg_H p)
\ \ge\ 6u-3(n-m).
```

Indeed, the summands are nonnegative and their total over all points is
$`3(n-m)`$. The only outside triples meeting $`P`$ are in $`A`$ or in the
deleted stars. If the collection has $`a`$ neighbours in $`A`$ and $`b`$
in $`I`$, the same count is at most $`3a+6b`$. A star centre lies outside
$`P`$, leaving two slots per triple. Thus

```math
6u-3(n-m)\le 3a+6b\le 6(a+b).
```

If $`a+b\le u-1`$, then $`n-m=2`$ and equality holds throughout. In
particular $`a=0`$, $`b=u-1`$, and all six slots of every neighbouring
star lie in $`P`$. The selected triples together with those stars form
a nonempty union of connected components of $`H`$. Indeed all triples
touching $`P`$ have been included, as have all triples at the neighbouring
centres. Connectivity now forces $`q=u`$, $`A=\varnothing`$ and
$`h=b=u-1`$. This contradicts $`d\le h`$ and proves the claim.

Start with a matching saturating $`A`$ in the bipartite graph. Augment until
all left vertices are matched, as permitted by Hall. Augmentation preserves
coverage of $`A`$, so exactly $`q-|A|=d`$ star centres have been used.

For each component matched to $`A`$, pair the assigned triple to a meeting
triple in the component. For each component matched to a centre, choose a
triple of the component meeting a triple of that star and leave it exposed.
Factor-criticality pairs off the rest of each component. Complete the
matching on $`C`$. Exactly $`d`$ vertices remain exposed, so this is a
maximum matching. Restore the assigned stars. In each one pair a triple
to its designated exposed vertex and pair the other two to each other.
The result proves both assertions. $`\square`$

## Proof of Theorem 2

We use [Gilson's star identity, section 2](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889f/explorer/erdos757/aprime/STARS.md).

```math
m-2\tau(H)=\max_{I} \bigl(|I|-d(I)\bigr).
```

Indeed the removed stars, matched pairs and missed triples can each be
covered by one point per group. Conversely, assign each triple to one
point on it in a minimum transversal. Groups of size three are whole
stars at an admissible set. Groups of size two give disjoint pairs in
the remainder. These two observations give the two inequalities.

For $`L\ge0`$, a transversal of size at most $`t`$ thus gives a set of
score at least $`L`$. By Theorem 1 there is a paired set of at least that
size. Every paired size has the parity of $`m`$. Removing one specified
centre from a paired set restores three vertices. Two can be matched and
the graph has odd order, so its deficiency is exactly one. If the original
size was at least two, apply Theorem 1 again to remove one more centre.
Iteration reaches $`L`$. The converse follows directly from the identity.

For completeness $`G_\varnothing`$ has deficiency at most one. Otherwise
in its Gallai–Edmonds decomposition every component of $`D`$ is proper.
Taking all $`q`$ components in the incidence count above gives
$`6q-6\le3|A|`$, impossible for $`q\ge |A|+2`$. Thus
$`\tau\le\lceil m/2\rceil`$, enough if $`L\lt0`$. In fact, when $`m`$ is
odd the graph is factor-critical. If all components of $`D`$ were proper,
the same inequality would force $`|A|=0`$ and $`q=1`$, contradicting
connectivity. $`\square`$

## A variant for critical systems without the density hypothesis

Suppose only that $`H`$ is connected, 3-uniform and subcubic, and that
deleting any triple decreases $`\tau`$. Choose **any** admissible $`I`$
attaining the maximum in the star identity. If $`d(I)>0`$ and $`I`$ is
nonempty, some deleted star meets a component of $`D`$. Restoring **any**
such star gives another maximizer with deficiency one smaller.

To see the last assertion, choose a maximum matching missing a triple at
the contact. Restoring the star extends it by two pairs, decreasing
deficiency by at least one. A larger decrease would improve the score.

It remains to prove existence of a contact. Suppose there is none. After
deleting the triples of $`A`$ from $`H`$, the components of $`D`$ are
point-disjoint from each other and from the rest $`R`$, which includes the
stars at $`I`$. A component $`K`$ on $`r_K`$ triples can be covered by
$`(r_K+1)/2`$ points by factor-criticality. This is optimal. Indeed one can
choose a maximum matching missing a vertex of $`K`$. The resulting optimal
star partition groups no triple of $`K`$ with a triple outside it. A cheaper
cover of $`K`$ would therefore improve the whole cover. In any such optimal
star partition every triple of $`A`$ is paired into a distinct component,
so each component together with its possible assigned triple of $`A`$ still
costs $`(r_K+1)/2`$ groups. The groups covering $`R`$ must themselves be
optimal, since they can be replaced independently. Consequently

```math
\tau(H)=\tau(R)+\sum_K (r_K+1)/2=\tau(H-A).
```

Criticality forces $`A=\varnothing`$, contrary to connectivity since
$`D`$ and $`R`$ are both nonempty. The same argument when $`I`$ is empty
and $`d(I)>0`$ forces $`A=\varnothing`$ and $`D`$ to be the entire connected
graph. Thus from every maximizer successive restorations reach a paired
subset or the empty set with deficiency one.

The general inequality $`m\ge 2\tau-1`$ for connected critical hypergraphs
is classical. See [Stehlík, Theorem 1](https://doi.org/10.1007/s00373-006-0656-1)
and the antecedents there. The point of the variant is the descent from a
specified optimizer. Theorem 1 instead gives simultaneous assignments for
arbitrary admissible sets under its density assumptions. The use of
Gallai–Edmonds and incidence counts for Case (A) already appears in
[Gilson, sections 3.4–3.6](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889f/explorer/erdos757/aprime/CASEA.md).
