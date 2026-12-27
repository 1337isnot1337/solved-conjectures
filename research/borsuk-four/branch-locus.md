# Extending a Borsuk cover across points of degree at most two

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/2498>.
OpenAI Codex developed this argument for Cinna Davis's project.
This is a partial result. On 27 December 2026 a second Codex session
checked the partner dimension bound, the perturbation argument, the
compact restriction and the four-dimensional consequence, taking
the cited graph and covering lemmas as given.

Let $`X`$ be a compact subset of $`\mathbb R^d`$ of diameter at most
one, where $`d\ge4`$. Use $`N(x)=\{y\in X:|y-x|=1\}`$. For a compact
$`A\subset X`$ let $`b_s(A)`$ be the minimum number of compact sets
of diameter below one covering each point of $`A`$ at least $`s`$
times, with repetitions allowed and $`s`$ a positive integer. The
threshold is always one. Take $`b_s(\varnothing)=0`$.

**Theorem.** Let $`F\subset X`$ be closed and a countable union of
sets of finite one-dimensional Hausdorff measure. Suppose each point
outside $`F`$ has at most two neighbours in $`X`$. Then

```math
b_s(X)\le \max\{b_s(F),3s+d-2\}.
```

In particular, suppose that in the graph induced on $`F`$ each point
has at most $`d`$ neighbours and only countably many points have
exactly $`d`$. Then $`b_1(X)\le d+1`$.

**Four-dimensional consequence.** A compact set of diameter one in
four-space has a partition into at most five parts of strictly smaller
diameter if

* for each point the vectors to all its neighbours are linearly
  independent, and
* the set of points having at least three neighbours is closed.

No uniform lower bound on the distances between neighbours is
needed. The second hypothesis permits arbitrarily close neighbours
at points outside the closed set. The theorem itself allows infinitely
many neighbours at a point of $`F`$, and the bound in its second
assertion concerns only the graph inside $`F`$.

We use the compact extension method of Alexander Kolpakov
(<https://hexagonmath.org/abs/2612.08201v3>, “Several neighbors at once”)
and the graph avoidance lemma in
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/borsuk-four/two-neighbours.md>.
The latter paper's relative theorem assumes that no vertex has more
than two distinct partners through the points being added. Here we
remove that restriction when $`F`$ has the size bound above.

## 1. Geometric facts

Let $`V_z`$ be the linear span of the vectors $`x-z`$ for
$`x\in N(z)`$, and call its dimension the rank at $`z`$.

**Rank strata.** Points of rank at least $`r`$, for $`1\le r\le d`$,
lie in a countable union of Lipschitz images of bounded subsets of
$`\mathbb R^{d-r}`$. In particular points of rank $`d`$ are
countable. We recall the local projection argument from Kolpakov.

Consider tuples with a base point and $`r`$ neighbours giving
independent vectors. Fix a reference tuple with vectors
$`v_1,\ldots,v_r`$ and span $`V`$. For some $`C\gt0`$,

```math
|\mathop{\mathrm{proj}}_V w|\le C\max_i|v_i\cdot w|.
```

In a sufficiently small tuple neighbourhood all the chosen vectors
differ from the respective reference vectors by at most $`1/(2C)`$.
For two base points $`z,z'`$ in this patch put $`w=z'-z`$. The chosen
vectors pointing from $`z`$ to its neighbours have inner products
at least $`|w|^2/2`$ with $`w`$, by the diameter bound. The ones
pointing from $`z'`$ to its neighbours have inner products at most
$`-|w|^2/2`$. Thus $`|v_i\cdot w|\le |w|/(2C)`$ for each $`i`$,
and projection onto $`V^\perp`$ has a Lipschitz inverse on the patch
of base points. Second countability gives the stated cover.

**Partners of a fixed point.** Fix $`z\in X`$. Let $`A`$ be a compact
set of points $`y\ne z`$ such that for each $`y\in A`$ there is an
$`x`$ with $`N(x)=\{y,z\}`$. If the rank $`r`$ at $`z`$ is less
than $`d`$ then

```math
\dim A\le d-3 ,
```

using the dimension convention of the graph avoidance lemma.

When $`N(z)`$ has at most one point, $`A`$ has at most one point.
Otherwise $`r\ge2`$, as two opposite unit directions would violate
the diameter bound. For each $`y\in A`$ and its witness $`x`$,

```math
(y-z)\cdot(x'-z)\ge |y-z|^2/2\quad (x'\in N(z)),
```

with equality for $`x'=x`$. Thus the normalized projection

```math
n(y)=\frac{\mathop{\mathrm{proj}}_{V_z}(y-z)}
          {|\mathop{\mathrm{proj}}_{V_z}(y-z)|}
```

is well-defined. The vector $`v=x-z`$ minimizes the scalar product
with $`n(y)`$ among the vectors $`x'-z`$. Every minimizer gives a
neighbour of $`y`$. If another partner had the same projection
direction it would be at distance one from $`x`$, contradicting
$`N(x)=\{y,z\}`$. So $`n`$ is a homeomorphism from $`A`$ onto its
compact image in the unit sphere of $`V_z`$.

This image has empty interior. Indeed for $`0\lt t\lt1`$ the unit
vector proportional to $`n(y)-t v`$ has $`v`$ as its unique minimizer,
since the dot product of $`v`$ with any other unit vector is below
one. The new direction differs from $`n(y)`$. Parallelism with
$`-v`$ is impossible by positivity of the minimum, and parallelism
with $`v`$ would force every neighbour direction to equal $`v`$.
If the new direction came from another member of $`A`$, that member
would again be a neighbour of $`x`$. Letting $`t`$ tend to zero
proves the empty-interior assertion. A closed nowhere dense subset
of a sphere of dimension $`r-1`$ has dimension at most $`r-2`$ by
the sphere argument of the cited graph lemma paper. This proves the
claimed bound.

## 2. A countability observation

For a Lipschitz real function on a set of sigma-finite
one-dimensional Hausdorff measure, almost every level is countable.
Here is a direct proof. For a set of finite measure take countable
covers at scales tending to zero, with sums of diameters bounded
uniformly, and cover the image of each piece by the interval between
its infimum and supremum. The counting functions of these interval
families have uniformly bounded integrals. By Fatou their lower limit
is finite almost everywhere. For a fixed level, any finite selection
of distinct points in its fibre must eventually use different pieces,
so their number is bounded by that lower limit. Take the countable
union over the finite-measure sets.

Consequently on any compact metric space containing such a set,
a scalar function can be perturbed arbitrarily little to have only
countably many zeros on that set, avoiding also a prescribed countable
set. First approximate by a Lipschitz function and then add a small
constant. Lipschitz approximation follows, for example, by taking
the infimum of the old values plus a large multiple of the distance
to their arguments. Uniform convergence follows from uniform
continuity. We only need density of this choice, without claiming a
residual countability property.

## 3. The two-neighbour extension

As in Section 4 of the cited degree-two argument, it suffices to add
one compact $`T\subset X\setminus F`$ of diameter below one to an
already covered compact $`H`$. The number of available labels is
$`m=\max\{b_s(F),3s+d-2\}`$. We recall the score requirements to
make the dependence explicit.

Use continuous scores on $`H`$ with the winners at or above the
$`s`$-th largest score. The scores may be perturbed arbitrarily
little, starting from cutoffs supported in small neighbourhoods of
the original compact classes. At a threshold tie of size $`t`$ at
most $`s+t-1`$ labels win. An endpoint of a unit pair must have
tie size at most $`d`$. For two distinct neighbours $`y,z\in H`$
of a common point in $`T`$ we require

```math
(t_y-1)+(t_z-1)\le d-2 .
```

These bounds leave at least $`s`$ labels free at each new point.
The sets of new points where a specified label is free are relatively
open by compactness, so they can be shrunk to compact sets still
covering $`s`$ times. Adding those sets to the old winner classes
preserves diameter strictly below one. The initial enlargement about
$`F`$, finite sequence of additions covering all remaining endpoints
and final enlargement to handle nonendpoints are unchanged.

Write $`k=d-2`$. By the geometry in Section 3 of the degree-two
argument, all unit-pair endpoints lie on a topological
$`(d-1)`$-sphere, and every pair of neighbours of a point of $`T`$
lies in a fixed compact subset of that sphere of dimension at most
$`k`$. The usual perturbation of score differences therefore achieves
the single-point bound and tie sizes at most $`k+1`$ on the latter
compact set. All further tests can use countably many pairs of
disjoint compact neighbourhoods, one for each endpoint, and finitely
many prescriptions of tied indices for each pair of neighbourhoods.
Intersect those neighbourhoods with $`H`$ and the latter compact
set to get disjoint vertex spaces $`Y,Z`$. Form the compact relation
$`P\subset Y\times Z`$ of having a common neighbour in $`T`$.

A forbidden tie now entails vanishing of two lists of score
differences of lengths $`p,q\ge1`$ with $`p+q=k+1`$. In each list
subtract a single reference score of the prescribed group from the
other indicated scores. Denote the lists by $`a(y),c(z)`$. They
can be varied as arbitrary continuous functions independently, by
extension from the two disjoint compact sets. We show that avoidance
of simultaneous zeros on $`P`$ is dense. It is open by compactness,
so Baire then gives all the required tests at once.

### Edges with an endpoint in the closed set

First exclude simultaneous zeros on the compact part with $`z\in F`$.
If $`q\ge2`$ we can avoid zeros of $`c`$ there altogether. By
Section 2 perturb its first coordinate to have at most countably many
zeros there and its second to avoid zero at those points.

If $`q=1`$, perturb $`c`$ so its zeros in $`F\cap Z`$ are countable
and avoid all points of rank $`d`$, by Sections 1 and 2. For each
such zero $`z`$ the compact set

```math
Y(z)=\{y\in Y:(y,z)\in P\}
```

has dimension at most $`d-3`$ by the partner bound. Since
$`p=k=d-2`$, generic perturbation of $`a`$ avoids zero on each of
these sets, with $`c`$ now fixed. This works for all the countably
many choices of $`z`$. Either way we have obtained a dense open
avoidance condition on this compact part. Impose the symmetric
condition for $`y\in F`$ as well.

### Remaining edges

For the resulting maps choose $`\eta\gt0`$ so that every edge with
an endpoint in $`F`$ has
$`\max\{|a(y)|,|c(z)|\}\gt2\eta`$, possible by closedness and
compactness. Restrict to the compact graph of edges where this maximum
is at most $`\eta`$. Both endpoints are outside $`F`$. Each vertex
there has degree at most two in the restricted graph. In fact each
partner uses a neighbour in $`T`$, and each such neighbour has room for
at most one partner. Apply the graph avoidance lemma of the degree-two
argument to this compact graph. Make the perturbation smaller than
$`\eta/2`$ in each list to preserve absence of simultaneous zeros
off the restricted graph. This proves density and completes the first
assertion of the theorem.

## 4. Covering the closed set itself

Suppose the induced graph on $`F`$ has maximum degree at most $`d`$,
with only countably many vertices of degree $`d`$. We use the
single-cover score argument on $`F`$ with $`d+1`$ labels, starting
from the empty cover and adding finitely many compact sets of diameter
below one. At each addition we may impose the following three
conditions on the old compact domain.

1. No three scores tie at one point.
2. No two distinct points with a common neighbour in $`F`$ both have
   tied scores.
3. At every neighbour in $`F`$ of a vertex of degree $`d`$ in $`F`$
   there are no ties.

For the first condition, fix a triple. Perturb a first score difference
to have countably many zeros and the second difference to avoid zero
there, using Section 2. This gives a dense open condition. For the
second condition use countably many pairs of disjoint compact
neighbourhoods as before and choose the two pairs of indices.
After making the first difference vanish only countably often in the
first neighbourhood, there are only countably many possible partners
in the second, by the degree bound. Perturb the second difference to
avoid zero there. The test is open for each fixed pair of compact
neighbourhoods since the common-neighbour relation is compact.
The third condition follows by countably many dense open tests at
individual points. All prescriptions hold simultaneously by Baire.

Thus at a vertex having at most $`d-1`$ neighbours in $`F`$ at most
$`d`$ labels are blocked, as only one neighbour may win two labels
and the rest win at most one each. A vertex of degree $`d`$ also
blocks at most $`d`$ labels by the third condition. This proves
$`b_1(F)\le d+1`$. The first assertion now applies with $`s=1`$.

Finally take $`d=4`$ and assume the independence and closedness
conditions in the four-dimensional consequence. Take $`F`$ to be
the closed set of vertices with at least three neighbours. It lies
in the rank-at-least-three stratum, a countable union of subsets of
Lipschitz curves by Section 1. Hence it has sigma-finite
one-dimensional Hausdorff measure. At most four neighbours occur,
and a vertex with four has rank four, so there are only countably
many of those. This proves the consequence.

## Limits

Kolpakov's independent-neighbour theorem applies to semialgebraic
sets and, separately, to uniformly separated neighbours. The argument
above uses a different hypothesis on the accumulation of vertices
with three or more neighbours. In particular the rank bound on those
vertices gives no such bound on their closure. Closedness of $`F`$
is used both in starting the compact extension and in obtaining the
uniform margin before restricting to the graph of degree at most two.
The unrestricted problem in four dimensions remains open.
