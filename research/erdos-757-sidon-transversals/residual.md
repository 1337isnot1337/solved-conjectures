# Which unmatched components can cost slack?

This is a structural bound toward [Erdős 757](README.md). The hypergraph is
linear, 3-uniform and subcubic. There is **no density hypothesis** here.
The result gives a sufficient condition for the proposed bound and leaves
two kinds of obstruction.

## The inequality

Use the [star identity and notation](pairing.md). Maximize $`|I|-d(I)`$,
then maximize $`h=|I|`$ among the maximizers. This ordering of the two
objectives is from [Gilson, Case (A), sections 3.2–3.6](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889f/explorer/erdos757/aprime/CASEA.md).
Write $`R`$ for the triples remaining after removing the stars at $`I`$,
and $`D,A,C`$ for the Gallai–Edmonds sets of their intersection graph.
Use $`a=|A|`$, $`c=|C|`$ and $`\Delta=n-m`$. Let $`K`$ run through
the components on $`D`$. Write $`k_K`$ for the number of triples of $`K`$
and $`j_K`$ for the number of points lying in exactly one of these triples.
Finally write $`N_C`$ for the number of distinct points of the triples in
$`C`$.

**Theorem.** With $`s=3n+m-9\tau(H)`$,

```math
2s\ \ge\ 3\Delta+5a+3N_C-4c
-\sum_K \left(9-\frac{k_K+3j_K}{2}\right).
```

Only components on **at most 13 triples** can give positive summands in
the sum being subtracted. For $`k_K=1,3,5,7,9,11,13`$ the respective upper
bounds on these summands are $`4,3,5,4,3,2,1`$.

**A sufficient condition.** In particular, if $`2N_C\ge 3c`$ and the
positive summands total at most $`3\Delta+5a+c/2`$, then $`9\tau\le3n+m`$.
Below we give a parity test implying $`2N_C\ge 3c`$ and a restriction valid
even when that test fails.

## Why the remaining cubic points are restricted

No minimum transversal of $`R`$ contains a point of degree three in $`R`$.
Indeed, the star identity gives an optimal cover by $`I`$ together with
an optimal cover of $`R`$. If the latter contains such a point, assign all
three of its triples to it, retain the stars at $`I`$ and assign the other
triples arbitrarily to covering points. The resulting optimal partition
has more three-triple groups, contradicting the choice of $`h`$.

A maximum matching of the intersection graph of $`R`$ gives a minimum
transversal of $`R`$ by taking each pair's common point and an arbitrary
point of each missed triple. Consequently

- every point on a triple of $`D`$ has degree at most two in $`R`$, since
  that triple can be missed,
- the common point of any pair used by a maximum matching has degree
  exactly two in $`R`$.

In particular each $`K`$ has $`(3k_K+j_K)/2`$ distinct points.
The integer $`j_K`$ is odd, hence at least one. For a single triple it
equals three. For three triples it is at least three by linearity.
This gives the stated list of upper bounds.

## Counting

For a point outside $`I`$ count $`3-\deg_R(x)`$ unused incidences. The
total is $`6h+3\Delta`$. The sets of points of different components on
$`D`$ are disjoint, as are the points of $`D`$ from the points of $`C`$.
When counting unused incidences on these sets one must allow for the
triples of $`A`$ as well. Together these consume at most $`3a`$ incidences.
The remaining points contribute nonnegatively. Thus

```math
6h+3\Delta\ \ge
\sum_K \frac32(k_K+j_K)+3N_C-3c-3a.
```

Let $`q`$ be the number of components on $`D`$. We have
$`m=3h+a+c+\sum_K k_K`$ and $`m-2\tau=h-q+a`$. Substitution gives

```math
2s=6h+6\Delta-9q+8a-c-\sum_K k_K.
```

Combining these equations proves the theorem. $`\square`$

## A parity test in the perfectly matched part

Choose any perfect matching of the graph on $`C`$. The common point of
each pair occurs in just those two triples of $`R`$. From the triples
of $`C`$ erase the $`c/2`$ common points. The resulting pairs form an
ordinary simple graph $`P`$ with $`c`$ edges on $`N_C-c/2`$ points. This
construction uses the matching, independently of any midpoint labels.
Every vertex cover of $`P`$ covers the triples of $`C`$, and so a vertex
cover of size at most $`c/2`$ cannot contain a cubic point of $`R`$.
Otherwise it would replace the chosen pairs in an optimum cover, contrary
to the restriction above.

If every component of $`P`$ has an even number of edges, orient all edges
so that every indegree is even. This is possible by first orienting edges
outside a spanning tree and then working from the leaves to the root,
whose parity follows from the edge count. The points of indegree two
give a vertex cover of size $`c/2`$. A degree-three vertex of $`P`$ on a
cycle could always be given indegree two. If its indegree is zero, reverse
the entire cycle. This preserves all parities. Such a vertex is cubic in
$`R`$, which is impossible. Thus every component containing a cycle is
itself a cycle, and all other components are trees. In particular

```math
N_C-c/2=|V(P)|\ge |E(P)|=c.
```

There is a slightly stronger test. Call an odd-edge component good if
it has a vertex of degree three whose deletion leaves every component
with an even number of edges. Write $`g`$ for the number of good components
and $`b`$ for the number of other odd-edge components. Whenever $`g>0`$,
necessarily $`b\ge g+2`$. Indeed, in each good component take that vertex
and pair off the remaining edges by even orientations. This uses
$`(e-1)/2`$ points for $`e`$ edges. In each other odd component use at
most $`(e+1)/2`$ points, by allowing one root of odd indegree in the tree
procedure. Together this costs at most $`(c+b-g)/2`$ and uses a cubic
point. It must exceed $`c/2`$, and $`b+g`$ is even.

## A restriction without the parity test

Fix the same matching. Let $`X`$ be any set of points of degree three in
$`R`$. Take the $`t`$ matched pairs in $`C`$ whose two triples both meet
$`X`$. Each of these $`2t`$ triples meets $`X`$ in one or two points, as
its common point with its mate is unavailable. Suppose $`t>0`$. Write
$`z`$ for the number with just one point in $`X`$ and $`f`$ for the
number of **distinct** such singleton choices. Then the number $`u`$ of
incidences from $`X`$ outside the $`2t`$ triples satisfies

```math
u\ \ge\ 4+z-f.
```

Indeed $`3|X|=4t-z+u`$. Select the $`f`$ forced points and discard the
triples they meet. The remaining requirements are pairs on at most
$`|X|-f`$ points, in a graph of maximum degree at most three. A greedy
four-colouring allows omission of the largest colour class. Thus all the
requirements can be met by a nonempty subset of $`X`$ of size at most

```math
f+\frac34(|X|-f)=t+\frac{u-z+f}{4}.
```

This subset must have size at least $`t+1`$, since otherwise it can
replace the $`t`$ matched pairs in an optimal cover. That proves the claim.

In particular, for $`X`$ all remaining cubic points, write $`z_0`$ for
the number of triples of $`C`$ containing none of them. A triple of
$`A`$ meets at least two distinct components of $`D`$, since a maximum
matching can be chosen to miss a triple in any prescribed such component.
It therefore contains at most one remaining cubic point. None lies on
$`D`$, and each one-sided matched pair in $`C`$ contributes at most two
incidences to $`u`$. Thus $`a+2z_0\ge 4`$ whenever $`t>0`$.

These tests leave open the simultaneous control of the small components
and the odd-edge parts of $`P`$. They do not require $`I`$ to be
inclusion-maximal among admissible sets.

## Why the extra density condition needs proof

Even for a connected progression system of a genuine $(4,5)$-set, the
inequality $2N_C\ge 3c$ can fail. Here is an example with 52 points and
36 triples. The proposed Sidon bound holds on it.

Start with 0, 2, 16, 26. In lexicographic order of their six unordered
pairs use the following third points and scale factors.

```text
point     1   32  -26    9   50    21
scale    36  120  242  339  822  1193
```

For each column with point $p$ and scale $d$, include the eight numbers
$p+d(x-10)$ with $x$ running through this ordered list.

```text
10    0    5    4   -4   37   21  -29
```

The [integer checker](obstruction.py) verifies all 270,725 four-point
tests and the entire list of progressions. Besides the six initial
pairs with their third points, there are just five triples per column.
With positions in the displayed list numbered from zero, they are

```text
012   134   256   357   467
```

Each column needs at least three points, as each position lies on at
most two internal triples. The columns are disjoint. Positions 0, 3
and 6 cover the column and its initial triple. Thus $\tau=18$. In
particular no minimum transversal can contain any of the four starting
points, which are exactly the points of degree three. It follows that
the optimizing choice is $I=\varnothing$. There is a perfect matching
by pairing the initial triple to 012 and pairing 134 with 357 and 256
with 467 in each column. Therefore $C$ is the entire set of triples and
$2N_C=104$ while $3c=108$. The parity obstruction is unavoidable for
every perfect matching in this example.

The construction uses many points of degree two. It does not rule out
a density estimate in deletion-critical systems or in the much denser
circuits of Case (A).
