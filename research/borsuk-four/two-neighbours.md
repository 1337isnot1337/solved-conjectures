# Borsuk partitions with at most two diameter neighbours per point

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/2498>.
OpenAI Codex developed this argument for Cinna Davis's project.
This is a partial result. A second Codex session checked the written
proof on 27 December 2026, including the dimension argument, the
graph lemma and the relative extension. No formal verification or
external review is claimed.

**Theorem.** Let $`d\ge4`$. A compact set of diameter one in
$`\mathbb R^d`$ in which each point has at most two neighbours at
distance one has a partition into at most $`d+1`$ parts of diameter
strictly below one. There is no regularity assumption on the set or
uniform lower bound on the distance between the two neighbours.

The same conclusion holds for a bounded set of diameter one when its
closure satisfies the hypothesis. Applying the condition only to the
original nonclosed set would allow all distances to be strictly below
one while the diameter is one.

Alexander Kolpakov proved the assertion for a semialgebraic set and
also when distinct neighbours of any one point are uniformly separated.
We use his method of perturbing the scores of a compact cover. Two
additional ingredients here are a dimension bound for the possible
neighbours and an avoidance lemma for a closed bipartite graph of
maximum degree two. The latter allows different pairs to merge in a
limit. See the source and scope below.

## A relative version

Let $`X\subset\mathbb R^d`$ be compact of diameter at most one.
Write $`N(x)=\{y\in X:|x-y|=1\}`$ and call these points neighbours,
including when discussing a subset of $`X`$. For a compact
$`A\subset X`$ let $`b_s(A)`$ be the minimum size of an indexed family
of compact subsets of $`A`$, each of diameter below one, covering
each point of $`A`$ at least $`s`$ times. Repetitions are allowed and
$`s\ge1`$ is an integer. Take $`b_s(\varnothing)=0`$. A finite
cover exists by compactness. The threshold stays fixed at one.

**Extension theorem.** Suppose $`F\subset X`$ is closed. Assume that

1. each $`x\in X\setminus F`$ has at most two neighbours, and
2. for every $`y\in X`$ there are at most two different $`z\ne y`$
   such that some $`x\in X\setminus F`$ has $`N(x)=\{y,z\}`$.

Then

```math
b_s(X)\le\max\{b_s(F),3s+d-2\}.
```

If every point has at most two neighbours, take $`F=\varnothing`$.
Indeed a given $`y`$ has at most two choices of $`x`$, each giving
at most one partner $`z`$. Taking $`s=1`$ and assigning overlaps in
a fixed order gives the first theorem.

## 1. Dimension facts

We use small inductive dimension on compact metric spaces. The empty set
has dimension at most $`-1`$. Recursively, dimension at most $`n`$ means
there is a countable base of open sets with boundaries of dimension at
most $`n-1`$. A closed subspace inherits the bound by intersecting
the base with the subspace and using induction. In dimension zero a
clopen base gives arbitrarily fine finite clopen partitions.

We give details of all dimension properties needed in the argument.
A generic property of continuous functions holds on an intersection of
countably many dense open sets in the uniform norm. We use the Baire
category theorem and the Tietze extension theorem. In particular a
small continuous real perturbation on a compact subset extends to
one of the same supremum norm on the whole space. On disjoint compact
subsets these perturbations can be prescribed independently.

**Dimension and finite fibres.** If a continuous map on a compact
space has finite fibres and its image has dimension at most $`n`$,
then its domain has dimension at most $`n`$. To verify this by
induction, separate the points of a fibre by disjoint open
neighbourhoods with disjoint closures, taking them as small as desired.
By compactness, over a sufficiently small basic neighbourhood of the
image point the whole preimage lies in their union. Intersect this
preimage with each of the chosen neighbourhoods. Each resulting open
set has boundary in the preimage of the boundary of the basic
neighbourhood. The latter preimage has dimension at most $`n-1`$ by
induction. These open sets give a base, which can be reduced to a
countable one by second countability, taking countable subcovers of
the members of a fixed countable base.

**Ordinary perturbations.** On a space of dimension at most $`n\ge0`$,
a generic continuous real function has zero set of dimension at most
$`n-1`$. For zero dimension use nonzero locally constant approximations
on finite clopen partitions. For the inductive step impose the result
on each boundary of a countable base as above, using Tietze for
density of each pulled-back open condition. Intersect the base with
the zero set. The new boundaries lie in the old boundaries intersected
with the zero set and so have dimension at most $`n-2`$. This proves
the assertion. Consequently more than $`n`$ continuous functions can
be perturbed arbitrarily little to have no common zero. Perturb one at
a time on the zero set of the preceding ones. Absence of a common zero
on a compact space is an open condition.

**A perturbation through a two-to-one map.** Suppose $`L,M`$ are
compact metric spaces, $`\dim L\le n`$, $`n\ge1`$, and $`r:L\to M`$
is continuous with fibres of size at most two. For fixed continuous
$`v:L\to\mathbb R`$, a generic $`f:M\to\mathbb R`$ satisfies

```math
\dim\{x\in L:f(r(x))=v(x)\}\le n-1.
```

For $`n=1`$ choose a countable base on $`L`$ with zero-dimensional
boundaries on each of which $`r`$ is injective. To see that this is
possible, take any nested pair of basic open sets with the first
closure in the second, using a countable metric base. Choose a
continuous scalar function negative on the first closure and positive
outside the second. Make a small perturbation so the zeros have
dimension at most zero and no two distinct zeros share an image.
For the latter requirement take two disjoint compact neighbourhoods
from a countable family, for instance closed balls with dense centres
and rational radii. The pairs in these neighbourhoods with equal
image form a compact space projecting injectively to each coordinate,
by the fibre bound. Its dimension is at most one. Perturbing the two
values independently on the disjoint coordinate images excludes a
simultaneous zero by the preceding paragraph. These dense open
conditions over countably many choices handle all distinct pairs.
The negative sets give the desired base.

On each of these zero-dimensional boundaries we can now avoid
$`f\circ r=v`$ by a perturbation on its homeomorphic image and
extension to $`M`$. Missing all the boundaries gives the equality
set a clopen base. This proves the case $`n=1`$. For $`n\ge2`$
apply induction on each boundary of an ordinary dimension base of
$`L`$ and restrict the base to the equality set as before. The
argument also gives genericity when $`v`$ varies continuously with
other data in a uniform function space. Indeed the dense open tests
are the avoidance of equality on fixed compact subsets, independent
of $`v`$, and density holds with $`v`$ fixed.

## 2. Avoiding simultaneous zeros on a graph

Let $`Y,Z`$ be disjoint compact metric spaces of dimension at most
$`k\ge2`$. A compact subset $`P\subset Y\times Z`$ is viewed as a
simple bipartite graph. Suppose its degrees on both sides are at
most two.

**Avoidance lemma.** Let $`r,s`$ be positive integers with
$`r+s\gt k`$. Continuous maps $`a:Y\to\mathbb R^r`$ and
$`c:Z\to\mathbb R^s`$ can be perturbed arbitrarily little so that
there is no $`(y,z)\in P`$ with $`a(y)=0`$ and $`c(z)=0`$.

It suffices to use $`k+1`$ coordinates, retaining at least one from
each side. Relabel these numbers $`r,s`$ and interchange sides if
necessary so $`r\ge2`$. We will first impose $`r-1`$ zeros on one side
and $`s-1`$ on the other. Two scalar functions will remain.

### Path families

For a fixed length consider simple paths with successive vertices in
specified pairwise disjoint compact neighbourhoods. Countably many
such choices suffice to cover all simple paths of the length in
question. Each such path family is compact. Projection to any internal
vertex is injective. Indeed its two neighbours are forced, their
order follows from the prescribed neighbourhoods, and the path
continues uniquely in each direction because each vertex has at most
two neighbours. Thus an internal projection is a homeomorphism onto
its image. Projection to a terminal vertex has fibres of size at most
two, since the first step leaves at most one continuation at each
successive vertex. Projection to any specified edge, with its endpoints
in order, is injective too.

### Reduction to bounded components on an edge space of dimension one

Choose the first coordinate of $`a`$ generically so its zero set has
dimension at most $`k-1`$ and no simple path of length $`2k+4`$ has
all its internal $`Y`$ vertices in that zero set. Indeed every such
path has at least $`k+1`$ internal $`Y`$ vertices. In a path family
as above the parameter space has dimension at most $`k`$ by any
internal projection. The values at $`k+1`$ of these vertices can be
perturbed independently as continuous functions on the parameter
space. This excludes simultaneous zeros by dense open conditions.

Next perturb the other $`r-2`$ preliminary coordinates on $`Y`$
successively. The common zero set of the first $`r-1`$ coordinates
has dimension at most $`k-r+1=s`$. The compact edge set restricted
to these vertices has dimension at most $`s`$ by its projection to
$`Y`$ and the finite fibre property. Perturb the first $`s-1`$
coordinates on $`Z`$ successively, each time restricting to the
remaining edges. The last perturbation result of Section 1 applies
to the projection of those edges to $`Z`$ with $`v=0`$. Thus the
final compact edge set $`C`$ has dimension at most one.

Use the graph with this edge set on the disjoint union of the original
vertex spaces. There is a uniform bound on the length of its simple
paths by the first choice. The components have bounded size since the
degree is at most two. Component equivalence is closed. In fact it is
the finite union of the diagonal and the relations of being joined
by a walk of each length up to the bound, each compact by projection.
In particular the component quotient is compact Hausdorff.

### The last two coordinates

Write $`b(y)`$ and $`f(z)`$ for the two remaining scalar functions.
Consider their sum on the edge space,

```math
u(y,z)=b(y)+f(z).
```

We claim that for generic $`b,f`$ the set $`D=\{e\in C:u(e)=0\}`$ has
dimension at most zero and meets each graph component in at most one
edge. The dimension bound follows from Section 1 using the projection
to $`Y`$ with $`v(y,z)=-f(z)`$.

To verify the second assertion, first take two adjacent edges sharing
$`y`$. In a path family $`(z_1,y,z_2)`$ as above the parameter space
has dimension at most one by its projection to either edge of $`C`$.
The projection to $`z_1`$ is at most two-to-one. Perturb $`f`$ on
the first terminal neighbourhood, leaving it fixed on the last.
By Section 1 the locus $`f(z_1)=f(z_2)`$ can be made of dimension at
most zero. Its projection to $`y`$ is a homeomorphism onto its image.
Perturb $`b`$ there to avoid $`b(y)=-f(z_1)`$ throughout that locus.
Thus simultaneous zeros of $`u`$ on those edges are excluded by a
dense open condition. The same proof works for a shared $`z`$.

Two nonincident edges in one component are the end edges of a simple
path, by joining them with a shortest path between their endpoint
sets. In a path family for this longer path take the internal vertex
of the first edge and the internal vertex of the last edge. They are
distinct. Their projections are injective and their neighbourhoods
disjoint. Varying the corresponding scalar functions there allows
independent perturbation of both end sums on a parameter space of
dimension at most one. Again simultaneous zeros are excluded by
a dense open condition. Countably many path families suffice in
both arguments, proving the claim by Baire.

Let $`[v]`$ denote the component of a vertex. The map
$`(y,z)\mapsto[y]=[z]`$ on $`D`$ is continuous and injective into
the component quotient. Its image is homeomorphic to $`D`$ and hence
has dimension at most zero. On this image choose an arbitrarily small
continuous scalar correction $`h`$ so $`b(y)+h([y])`$ is never zero
on $`D`$. Extend it to the compact Hausdorff quotient by Tietze and
replace the last two coordinates by

```math
b(y)+h([y]),\qquad f(z)-h([z]).
```

Their sum is unchanged on $`C`$, and on its zero set the first
coordinate is now nonzero. All the preliminary coordinates have
been kept fixed in this last step. This proves the avoidance lemma.

## 3. Where two neighbours can lie

We can suppose $`X`$ has a pair at distance one. The body

```math
K=\bigcap_{x\in X}\overline B(x,1)
```

contains $`X`$ and has nonempty interior. Indeed the midpoint of a
unit pair is within $`\sqrt3/2`$ of every point of $`X`$ by the
parallelogram identity. The boundary $`S=\partial K`$ is homeomorphic
by radial projection from an interior point to the unit sphere of
dimension $`d-1`$. The set of endpoints of unit pairs is compact by
projection and is contained in $`S`$.

Put $`B=\partial_S(X\cap S)`$, the boundary relative to $`S`$.
It is closed and nowhere dense in $`S`$. In particular

```math
\dim S\le d-1,\qquad \dim B\le d-2 .
```

Here is an elementary dimension justification. In a coordinate chart
take small balls with closures inside the chart. Their boundaries are
spheres of one lower dimension, giving the first bound by induction.
For a closed nowhere dense subset, at any fixed centre the radii where
a relatively open patch of the boundary sphere is contained in that
subset form a meagre set. Indeed for each fixed closed angular patch
with nonempty interior the set of radii having that entire patch in
the closed subset is relatively closed and contains no interval.
A countable choice of such patches inside every open angular set
suffices. Choosing dense sets of the remaining radii at countably
many dense centres gives a base. The boundary of each member restricted
to the closed subset is contained in a closed nowhere dense subset of
a sphere of one lower dimension, so induction proves the second bound.
The zero-dimensional sphere is finite.

Suppose $`N(x)=\{y,z\}`$. Then both $`y`$ and $`z`$ lie in $`B`$.
Indeed let $`w`$ be a strict convex combination of $`y-x,z-x`$.
The two unit vectors are distinct and not opposite, so $`0\lt |w|\lt1`$.
For any $`a\in X`$, both unit vectors have scalar product at least
$`|a-x|^2/2`$ with $`a-x`$. The same therefore holds for $`w/|w|`$.
Consequently

```math
x+w/|w|\in K\cap\partial\overline B(x,1)\subset S .
```

These intermediate points are outside $`X`$ since they would give
a third neighbour of $`x`$. They approach both endpoints, proving
the assertion.

## 4. Extending the compact cover

Set $`m=\max\{b_s(F),3s+d-2\}`$. Start with a compact cover of
$`F`$ padded to $`m`$ classes, allowing empty ones. Enlarge each
nonempty class by a sufficiently small closed neighbourhood in
$`X`$, retaining diameters below one. The union of the regions
covered at least $`s`$ times is a compact neighbourhood of $`F`$.
Intersect the classes with this neighbourhood to obtain a cover
of it. When $`F`$ is empty start with the empty set.

The compact remainder of the unit-pair endpoints outside the interior
of this neighbourhood is a finite union of compact sets $`T`$ of
diameter below one disjoint from $`F`$. Add these successively.
Once all endpoints are covered, slightly enlarge the classes to
cover a compact neighbourhood of the covered set at least $`s`$
times as before. The compact remainder outside its interior has
no endpoints, so adding it to every class keeps all diameters
strictly below one.

Suppose, then, that $`H`$ is compact with a cover by $`m`$ compact
classes $`A_i`$ and that we wish to add $`T`$. For sufficiently
small $`\varepsilon\gt0`$ the closed $`\varepsilon`$-neighbourhoods
of the nonempty classes have diameters below one. Define continuous
scores on $`H`$ by

```math
f_i(x)=\max\{0,\varepsilon-\mathop{\mathrm{dist}}(x,A_i)\},
```

using zero for empty classes. Perturb by less than
$`\varepsilon/4`$ in uniform norm to scores $`g_i`$ chosen below.
With $`g_{(s)}`$ the $`s`$-th largest value, put

```math
C_i=\{x\in H:g_i(x)\ge g_{(s)}(x)\}.
```

This gives compact classes of diameter below one covering $`H`$
at least $`s`$ times. Indeed the threshold is at least
$`3\varepsilon/4`$ everywhere, so every winner has positive original
score. If $`t`$ scores tie at the threshold, that point belongs to at
most $`s+t-1`$ classes.

Choose the scores with the following properties.

* At every point of $`H\cap S`$ at most $`d`$ scores tie, and on
  $`H\cap B`$ at most $`d-1`$ tie. These conditions can be imposed
  by ordinary perturbations from Section 1, applied to independent
  score differences.
* If $`x\in T`$ has distinct neighbours $`y,z\in H`$, and the
  respective tie sizes at the threshold are $`t_y,t_z`$, then
  $`t_y+t_z-2\le d-2`$.

To impose the second condition use disjoint compact neighbourhoods
for $`y,z`$, with countably many choices covering all ordered
distinct pairs. Intersect these neighbourhoods with $`H\cap B`$ to
obtain the two vertex spaces $`Y,Z`$. By Section 3 they contain the
relevant endpoints. The graph of pairs in $`Y\times Z`$ having a
common neighbour in $`T`$ is compact by projection. Each such common
neighbour has exactly those two neighbours by the first hypothesis of
the extension theorem. The second hypothesis bounds both graph degrees
by two.

Write $`k=d-2`$. A violation of the second score condition under the
first would have $`t_y-1,t_z-1`$ both positive and sum greater than
$`k`$. Prescribe the two groups of tied indices. On each vertex
space subtract one reference score of its group from all the other
scores in that group. Apply the avoidance lemma to the two lists of
differences. They can be perturbed independently, even if the groups
share indices, by the disjoint location of the vertex spaces and
Tietze extension. Absence of simultaneous vanishing for each such
prescription is dense open, by compactness. Baire therefore gives all
the score conditions at once.

For $`x\in T`$ having just one neighbour in $`H`$, at most
$`s+d-1\le m-s`$ classes meet that neighbour. For two neighbours
in $`H`$ the number of classes meeting them is at most

```math
2s+t_y+t_z-2\le 2s+d-2\le m-s .
```

Consequently the relatively open sets

```math
U_i=\{x\in T:N(x)\cap C_i=\varnothing\}
```

cover $`T`$ at least $`s`$ times. For each point choose a relative
neighbourhood with closure in $`s`$ of these sets. A finite subcover
yields compact subsets $`T_i\subset U_i`$ still covering $`T`$ at
least $`s`$ times, by taking the corresponding unions of closures.
The sets $`C_i\cup T_i`$ are compact and contain no unit pair, so
their diameters are strictly below one. This completes the extension
and the proof.

## Source and scope

* The problem in four dimensions is an instance of Borsuk's question,
  <https://doi.org/10.4064/fm-20-1-177-190>. See also
  <https://www.proofatlas.ai/open-problems/#problem-borsuk-partition-conjecture-in-dimension-4>.
* Alexander Kolpakov, *Borsuk partitions, diameter chords and images
  of projective spaces*, <https://hexagonmath.org/abs/2612.08201v3>,
  sections “Reduction to points with several diameter neighbors” and
  “Several neighbors at once”. His score method gives the extension
  under bounds on Lipschitz parameter counts for the tuples, with
  separate arguments for semialgebraicity and uniform separation.
  We use his compact covering procedure in Section 4. Sections 1–3
  supply the replacement for the tuple hypotheses in the degree-two
  case.
* Siyuan Li, *Cantor sets meeting products of separators with acyclic
  coordinate fibres*,
  <https://github.com/SatoriYoukai/borsuk-cantor/blob/9ac25226340920f1725ede2ee9b5b33ec5647e06/main.tex#L45-L77>.
  His two-factor example shows why the graph lemma cannot simply
  start at $`k=1`$. Two scalar functions with prescribed opposite
  signs on his respective compact pairs have simultaneous zeros
  on the graph, even after small perturbations. In our lemma the
  preliminary coordinate that bounds the component sizes is essential
  to the proof.
* Li's *Borsuk partitions from diameter forests and sharp examples
  of constant width*,
  <https://github.com/SatoriYoukai/borsuk-diameter-forests/tree/57ecb92ed0beec2fb318b7062f21f256b0eefb0e>,
  treats in particular forests of uniformly bounded path length with
  arbitrary degrees. The degree-two result here permits cycles and
  arbitrarily long paths in the original graph.

In particular a compact counterexample to five parts in four dimensions
must have a point with at least three diameter neighbours. The relative
version can further discard some points even in the presence of larger
degrees. Neither statement gives a cover of all high-degree sets.
