# Hasse diagrams, induced trees and directed paths of equal length

[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/320)
· [Initial reduction](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7651561799)

**Partial theorem.** Let $`D`$ be the upward Hasse diagram of a
nonempty finite poset. Write $`G`$ for the underlying simple graph.
For a rooted tree $`T`$ with $`t\ge2`$ vertices and height $`h`$ in
edges, suppose $`G`$ has no induced $`T`$. Define

* $`P`$ as the maximum number of directed paths of one specified
  length between the same ordered pair, maximized also over the length.
  Include length zero.
* $`B_r`$, for an integer $`r\ge1`$, as the graph on the same vertices
  joining two vertices when there are more than $`r`$ directed paths
  of length two from one to the other.

Then, with $`q=2t^2`$,

```math
 \chi(G)\le hqr\chi(B_r)
 \le hqr\bigl(1+\lfloor\log_{r+1}P\rfloor\bigr).
```

In fact the first bound needs only the absence of an induced copy
with every tree edge directed away from the root. It suffices to
root an excluded tree at its centre. An excluded forest reduces to
an excluded tree by joining its components with fresh vertices, each
adjacent to one vertex in each of two components, until connected.

In particular, it is enough to bound the number of common intermediate
vertices of two-step paths, with no restriction on longer paths.
Even that local bound can be replaced by a bound on $`\chi(B_r)`$.
The result permits arbitrarily long semi-induced half-graphs.

This concerns the Hasse question of [Davies and Yuditsky, Problem 4.3,
p. 45](https://igt.centre-mersenne.org/item/10.5802/igt.17.pdf#page=9)
([preprint Problem 10](https://arxiv.org/pdf/2407.16882v1#page=7)).
It leaves the unrestricted question open. All Hasse diagrams are
triangle-free, so the full goal for each fixed tree is a constant
independent of both size and path counts.

## A weighted choice of the last step

A directed path of positive length in $`D`$ is a chain of cover
relations. An arc cannot have a parallel directed path of length at
least two, since the interior vertices would contradict the cover
relation.

Write $`N^+(x)`$ and $`N^-(x)`$ for out- and in-neighbors. For
$`Y\subseteq V(D)`$ and $`x\in Y`$, call a distribution on
$`N^+(x)\cap Y`$ admissible if

* each point has mass at most $`1/q`$, and
* for every $`z\in V(D)`$, the mass on $`N^-(z)`$ is at most $`1/q`$.

Put $`Z_0=V(D)`$ and let $`Z_{j+1}`$ be the set of vertices of
$`Z_j`$ admitting such a distribution in $`Z_j`$.

**Claim.** If $`Z_h`$ is nonempty, there is an induced copy of the
rooted tree with all arcs directed away from the root.

Map the root to any vertex of $`Z_h`$. At depth $`i`$ use vertices of
$`Z_{h-i}`$. Given a parent's image, choose each child's image from
one fixed admissible distribution in the next layer, with independent
randomness at the different tree vertices. Distributions may depend
on the parent image and the layer. Allow collisions in this random
experiment.

For vertices comparable in the rooted tree there are no collisions or
unwanted edges, by acyclicity and the cover property. For incomparable
tree vertices $`u,v`$, condition on the images of the parent of $`u`$
and of $`v`$. This does not reveal the random choice at $`u`$, since
neither conditioned vertex is in the subtree at $`u`$. The probability
of a collision is at most $`1/q`$. The probability of an arc from
the image of $`u`$ to the image of $`v`$ is also at most $`1/q`$.
Indeed the image of $`u`$ would have to belong to the in-neighborhood
of the image of $`v`$. This is the only step of the random path to
$`u`$ that we have to control.

Interchanging $`u,v`$ gives the same bound for the reverse arc.
The union bound over unordered incomparable pairs is at most
$`3\binom{t}{2}/q\lt1`$. With positive probability the map is
injective and induced, proving the claim.

## The chromatic estimate

First suppose every ordered pair has at most $`r`$ two-step paths.
Whenever $`x`$ has at least $`qr`$ out-neighbors still in $`Z_j`$,
the uniform distribution on them is admissible. Each in-neighborhood
contains at most $`r`$ such candidates.

By the claim $`Z_h`$ is empty. The $`h`$ differences
$`Z_j\setminus Z_{j+1}`$, for $`0\le j\lt h`$, each induce an
orientation of maximum outdegree less than $`qr`$. Color each difference in reverse topological order with
$`qr`$ colors. All previously colored neighbors are out-neighbors.
This gives $`hqr`$ colors in total.

For the general case, apply this bound separately on each color class of
$`B_r`$. Keep the original arcs with both ends in that class. They
still have no bypasses, and the two-step counts within the class
are bounded by $`r`$. Do not take new cover relations after removing
vertices.

Finally orient $`B_r`$ upwards in the poset. A directed path of
length $`s`$ in this orientation yields at least $`(r+1)^s`$
different directed paths of length $`2s`$ between its endpoints in
$`D`$. Choose any of the available intermediates in each interval
independently. All the choices concatenate by strict increase in the
poset, and two different choices give different paths. Color $`B_r`$
by longest directed path length ending at each vertex. This proves

```math
 \chi(G)\le hqr\left(1+\left\lfloor\log_{r+1}P\right\rfloor\right).
```

## A local covering alternative without a path-count assumption

There is a structural conclusion even when the path counts and
$`\chi(B_r)`$ are unrestricted. There are constants $`a,b`$ depending
only on $`T`$ such that $`V(D)`$ is a union of at most $`h`$ parts
$`X`$ with the following property. At each $`x\in X`$, all but at
most $`a`$ of the out-neighbors in $`X`$ lie in the in-neighborhoods
of at most $`b`$ vertices of $`D`$. The vertices used in this cover
may be outside $`X`$. They may depend on $`x`$.

To see this, take a layer difference $`X=Z_j\setminus Z_{j+1}`$.
An admissible distribution on $`Y=N^+(x)\cap X`$ would work in
$`Z_j`$, so none exists. Maximize the total nonnegative weight on
$`Y`$ subject to

```math
 w_y\le1\quad(y\in Y),\qquad
 \sum_{y\in Y\cap N^-(z)}w_y\le1\quad(z\in V(D)).
```

The optimum is less than $`q`$ by normalization. Finite linear
programming duality gives a fractional cover of cost less than $`q`$
by the singleton sets and the traces of in-neighborhoods. In other
words, there are nonnegative numbers $`c_y,d_z`$ with

```math
 \sum_{y\in Y}c_y+\sum_{z\in V(D)}d_z\lt q,\qquad
 c_y+\sum_{z\in N^+(y)}d_z\ge1\quad(y\in Y).
```

Fewer than $`2q`$ vertices have $`c_y\ge1/2`$. For all the others,
$`N^+(y)`$ has mass greater than $`1/(2q)`$ under the distribution
obtained by normalizing the $`d_z`$. If there are no such remaining
vertices we are done.

The out-neighborhood system on $`V(D)`$ has VC dimension at most
$`t`$. In fact, suppose $`S`$ of size $`t+1`$ were shattered, meaning
every subset is the trace of an out-neighborhood. A vertex realizing
all of $`S`$ shows that $`S`$ is an antichain. For a bipartition
$`A,B`$ of $`T`$, choose distinct elements of $`S`$ for the vertices
of $`A`$, one extra common marker, and one private marker per vertex
of $`B`$. For each $`v\in B`$ choose as its image a vertex whose
out-neighborhood trace consists of the images of its tree neighbors
and the common and private markers. These witnesses are distinct by
the private markers, incomparable since all lie immediately below
the common marker, and outside $`S`$. No edge can point from $`S`$
to a witness, since it would put two members of $`S`$ in a strict
chain. The selected vertices induce $`T`$, a contradiction.

The finite VC ε-net theorem of
[Haussler and Welzl, Theorem 3.7](https://doi.org/10.1007/BF02187876)
now gives a set of at most $`b=b(t,1/(2q))`$ vertices meeting all
the out-neighborhoods of mass greater than $`1/(2q)`$. For the
weighted version take a rational optimal dual solution and duplicate
points proportionally to their masses. Duplicate points do not
increase VC dimension. The in-neighborhoods of the selected vertices
give the required cover with $`a=2q`$.

Apply the same argument to the reversed order and intersect the two
partitions. There are at most $`h^2`$ parts in which both the forward
and backward covers hold. Each assertion also applies starting in any
induced subdigraph, using only vertices of that subdigraph for the
cover. The VC argument in this section uses exclusion of the
**undirected** induced tree.

## Common predecessors and successors on a subgraph

Here is a consequence with constants independent of the size of the
poset. It avoids both exceptional arcs and reuse of certificates.
If the class of $`T`$-free Hasse diagrams has unbounded chromatic
number, then for any fixed $`m,k`$ there is one with a **subgraph**
$`H`$ of chromatic number greater than $`k`$ with these properties.

* At each vertex $`x`$ of $`H`$ with a successor in $`H`$, there is
  a set $`S_x`$ of $`m`$ distinct vertices outside $`V(H)`$.
  Every out-neighbor of $`x`$ in $`H`$ has an arc in $`D`$ to
  every member of $`S_x`$.
* At every vertex $`y`$ with a predecessor in $`H`$, there is a set
  $`R_y`$ of $`m`$ distinct vertices outside $`V(H)`$.
  Every member of $`R_y`$ has an arc in $`D`$ to every in-neighbor
  of $`y`$ in $`H`$.

The certificates obtained in different rounds belong to disjoint
sets. No disjointness is claimed between certificates of different
vertices in one round, or between their in- and out-assignments.

For the proof start a round with a vertex set $`U`$ and any subgraph
$`J`$ on it. Use the two partitions above on $`D[U]`$, retaining
their intersection part with largest chromatic number in $`J`$.
This costs a factor at most $`h^2`$. The cover witnesses belong to
$`U`$ and the arcs of $`J`$ are among those covered or excepted.
Choose the witnesses only for nonempty traces, so they never equal
the vertex to which they are assigned. Make an auxiliary graph on
the retained part by joining each vertex to any of its witnesses
still in the part, and including the exceptional edges in either
assignment. Each edge can be charged to one of its endpoints, with
at most $`2a+2b`$ charges at each vertex. Thus at most
$`4a+4b+1`$ colors suffice, by the same edge bound on every induced
subgraph. Retain the class with largest chromatic number in $`J`$.

Every remaining arc of $`J`$ now has a covering witness at each
end. Number the at most $`b`$ witnesses per direction locally at
each vertex and give the arc the pair of indices used for it.
Choose one pair giving the largest chromatic number as an edge
class. The product of proper colorings of all edge classes colors
their union, so this largest chromatic number is at least

```math
 \left(\frac{\chi(J)}{h^2(4a+4b+1)}\right)^{1/b^2}
```

where we may take $`b\ge1`$. For that class, each tail uses one
common witness for all its outgoing arcs, and each head one common
witness for all its incoming arcs. All used witnesses are in $`U`$
outside the retained vertices.

Start with $`J=D`$ and iterate for $`m`$ rounds, taking the selected
edge class on the retained vertices as the new $`J`$. At each
round apply the covering result to the full induced subdigraph on
these vertices. This matters because deleting edges need not
preserve induced tree exclusion. Earlier certificates remain valid
for surviving arcs and cannot occur in a later round. For fixed
$`m`$, iterating the displayed increasing unbounded function still
gives an unbounded lower bound. This proves the consequence.

## Limits and provenance

A path multiplicity bound does not follow from exclusion of an induced
tree. For example, replace each vertex of a path by an independent
pair and each path edge by all four edges between its pairs. Orient
from one layer to the next. This is a Hasse diagram. It is bipartite
and excludes the induced star with five leaves by its maximum degree
of four. Paths between specified vertices in the end layers have
independent binary choices in all internal layers. The graph $`B_1`$
here is bipartite as well, illustrating the difference between the
two estimates. Even the chromatic number of
$`B_1`$ need not be bounded in terms of the excluded tree. Start
from any linear order on $`n`$ vertices. For each $`i\lt j`$
make two paths of length two from $`i`$ to $`j`$, each with its
own new intermediate vertex. Use only these arcs. This is acyclic
and every arc either enters a vertex of indegree one or leaves a
vertex of outdegree one. Thus no arc is bypassed. The underlying
graph is bipartite and has no two adjacent vertices of degree at
least three. It excludes the tree consisting of two adjacent
degree-three vertices with two private leaves each. But the original
vertices form a clique of size $`n`$ in $`B_1`$. The covering
conclusion and the common witnesses still leave open how to bound
the chromatic number of the original graph.

For reproducible diagnostics, run `python3 check.py` with assertions
enabled in the directory of the [checker](check.py). For all 5,231
strict orders on one through six vertices compatible with the given
linear order, it computed the covers, enumerated directed paths and
checked the two-step counts and the longest-path color classes for
thresholds one through three. Among 846 nonempty threshold graphs
the exponential path-count inequality was tight 785 times. It also
checks the path and two-step counts of small examples in this section.
These computations concern path counts. The probabilistic and
covering arguments are written proofs.

[Pach and Tomon, Theorem 4](https://arxiv.org/pdf/1908.08250#page=3)
study uniquely generated posets, in which there is a unique saturated
chain between each comparable pair. They give logarithmic upper and
lower bounds in the order, with large girth possible. [Suk and
Tomon](https://arxiv.org/abs/2001.09901) obtain polynomial growth
examples for more general Hasse diagrams. [Davies and Yuditsky,
Section 2](https://arxiv.org/abs/2407.16882) use directed gradings to
produce trees with restrictions on ancestor edges. Here the covering
orientation already controls those edges. The weighted two-step
condition controls edges across different branches.

The specific [campaign screen](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7651351883)
supplements the [general searches](https://github.com/1337isnot1337/solved-conjectures/blob/6ddfcbc0c7c52cbbe60182e9388d9bc445906313/research/gyarfas-sumner/edge-stable/AUDIT.md).
Additional queries used directed path multiplicity, uniquely generated
orders, common intermediate vertices, induced trees and Hasse diagrams.
I did not find a matching theorem in this bounded search. Some
citation listings were rate-limited. This is a written research
reduction by the Cinna Davis repository campaign, 12 December 2026,
without independent review or Lean verification.
