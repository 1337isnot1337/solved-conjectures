# Counting all pendant configurations

This answers [Question 3 of Dyer, Payne, Shalaby and Wicks, p. 170](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=20).
The order is the number of triangles. A hub belongs to $`q`$ triangles
called vanes. The other $`m`$ triangles, including those attached to
one another, are the pendants in the terminology of the paper.

## Formula and classification

Let $`R(z)=\sum_{j\ge0}r_jz^j`$ count unlabelled vertex-rooted
triangular cacti, including the one-vertex cactus. These counts are
[OEIS A003080](https://oeis.org/A003080). Define

```math
 D(z)=\frac{R(z)^2+R(z^2)}2=\sum_{j\ge0}d_jz^j .
```

For all $`q\ge m+2`$ the number of isomorphism classes is

```math
 A_m=[z^m]\prod_{j\ge1}(1-z^j)^{-d_j}.
\tag{1}
```

For a distinguished hub this count already stabilizes at $`q=m`$ for
$`m\ge1`$. The formula with a distinguished hub for any positive $`q`$ is

```math
 [z^m y^q]\frac1{1-y}\prod_{j\ge1}(1-yz^j)^{-d_j}.
\tag{2}
```

Indeed, the two corners other than the hub of each vane carry an
unordered pair of rooted triangular cacti. The coefficient $`d_j`$
counts the possible pairs containing $`j`$ triangles between them.
It includes an empty pair at $`j=0`$. Two configurations are isomorphic
preserving the hub exactly when these multisets of pairs coincide.
Necessity follows by deleting the hub and recognizing the two corners
of the vane in each component by their adjacency to the deleted hub.
Sufficiency follows by gluing the rooted isomorphisms. Recording the
sizes of the nonempty pairs gives a partition of $`m`$. Within each size
one records a multiset of the pair types. This is a complete
classification and proves (2).

There are at most $`m`$ nonempty pairs. Extra empty vanes are forced,
giving (1). Any other vertex belongs to at most one of the original
vanes and at most $`m`$ pendant triangles. Thus for $`q\ge m+2`$ the
hub is intrinsically recognizable and forgetting it changes nothing.

For computation one starts with $`r_0=1`$. After finding $`d_0,\ldots,d_j`$,
the multiset of branches at the root gives

```math
 r_{j+1}=[z^{j+1}]\prod_{i=0}^j (1-z^{i+1})^{-d_i}.
```

The shift counts the vane itself. In (1) only the pendants count
towards the size.

| Pendants $`m`$ | Types of one decorated vane $`d_m`$ | Stable count $`A_m`$ |
| --- | --- | --- |
| 0 | 1 | 1 |
| 1 | 1 | 1 |
| 2 | 3 | 4 |
| 3 | 7 | 11 |
| 4 | 21 | 38 |
| 5 | 60 | 119 |
| 6 | 189 | 409 |
| 7 | 595 | 1,373 |
| 8 | 1,948 | 4,764 |
| 9 | 6,455 | 16,542 |
| 10 | 21,804 | 58,228 |

For $`m=4`$ the five partitions $`4,3+1,2+2,2+1+1,1+1+1+1`$ contribute
$`21,7,6,3,1`$, as in [Shirazi, Proposition 3.1](https://doi.org/10.5281/zenodo.22905151).
The [checker](check.py) also counts types by attaching one triangle
at a time and identifying isomorphic configurations.

## An exact count for standard pivots

Let $`B_m`$ count the stable configurations obtainable using only
the first base form and its pivots for all sufficiently large orders.
It also counts those obtainable at arbitrarily large orders. By the
[standard pivot criterion](construction.md), each pendant triangle
must have a vertex in no other triangle, and this suffices.

In a rooted cactus on a non-hub corner, each child triangle therefore
has at least one trivial child. Discard one trivial child per triangle,
keeping a single child even when both were trivial. This gives an
ordinary unlabelled rooted tree, one edge per triangle. The inverse
adds one fresh vertex to each edge to make a triangle. If $`U(z)`$
counts these trees by edges, then the root multiset gives

```math
 U(z)=\exp\left(\sum_{j\ge1}\frac{z^j}{j}U(z^j)\right).
```

These are [OEIS A000081](https://oeis.org/A000081) with a shift
of one between edges and vertices. Thus (1) with $`U`$ in place
of $`R`$ in the formula for $`D`$ gives the exact numbers

```math
 (B_0,\ldots,B_{10})=(1,1,4,10,32,87,262,744,2186,6304,18371).
```

In particular the first missing configuration is the one with a
triangle supporting children on both of its new vertices, as in
[Alkasasbeh et al., Type (k)](https://arxiv.org/pdf/2006.16396v2#page=23).

## Pivot coverage within this family

Even among the stable configurations, the proportion that pivoting
can cover decreases exponentially in $`m`$. This holds if one may
choose the number of extra empty vanes separately for every
configuration and allow $`\epsilon m`$ exceptions for some $`\epsilon>0`$.

Use the rooted pattern $`F`$ and marked series from the
[proof of Questions 1 and 2](proof.md). Count occurrences separately
in the rooted cacti on the non-hub corners. They remain vertex-disjoint
in the full graph. The marked version of (1), with $`u=1/2`$ and

```math
 D(z,u)=(R(z,u)^2+R(z^2,u^2))/2,
```

is

```math
 \exp\left(\sum_{j\ge1}\frac{D(z^j,u^j)-1}{j}\right).
```

Its radius exceeds $`\rho`$, the radius of $`R(z)`$. Indeed the first
term in the exponent has this property by the marked-series proof.
The remaining terms converge locally uniformly for $`|z|<\sqrt\rho`$
by comparison with their unmarked versions and $`D(z)-1=O(z)`$.
On the other hand $`A_m\ge r_m`$ for $`m\ge1`$, by using one nonempty
pair with one trivial rooted cactus. The same coefficient bound with
$`2^{1+3\epsilon m}`$ as in that proof therefore gives the assertion.
It applies to any choice of the vertex receiving label zero, since
the obstruction only uses disjointness of the heavy triangles.
