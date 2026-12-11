# Rosa's conjecture for triangular cacti of diameter at most three

**Theorem.** Let $`G`$ be a triangular cactus of order $`n\ge1`$ and
diameter at most three. If $`n\equiv0,1\pmod4`$, then $`G`$ is graceful.
If $`n\equiv2,3\pmod4`$, then $`G`$ is near-graceful.

This is a computer-assisted partial result on
[Rosa's conjecture](https://arxiv.org/pdf/2006.16396v2#page=2).
The [labelling definitions](proof.md) use $`n`$ triangles and $`3n`$ edges.
The general construction below is written. A finite range uses the
[certificates](diameter-three.txt) and [Python checker](check_diameter.py).
No independent review or Lean verification.

## Geometry

Precisely the following graphs occur. Begin with one central triangle
and add $`a,b,c`$ triangles at its three vertices respectively. Each
addition uses two fresh vertices. We may suppose

```math
 a\ge b\ge c\ge0,\qquad a+b+c=n-1.
```

The diameter is at most three since two vertices can reach the
central triangle in at most one step each. Conversely take the
incidence tree whose nodes are the triangles and graph vertices.
Graph distances between vertices double in this tree. Indeed
a graph edge gives a two-step path and a two-step path between
distinct graph vertices gives a graph edge. The leaves of the tree
are graph vertices, so its diameter is at most six. If the diameter
is six, its central node is a triangle, three steps from a diametral
end. Every other triangle must be at distance two from it, since
triangle nodes have even distance from one another and the tree
has radius three. Each therefore shares a vertex with the centre.
The other two vertices are fresh by acyclicity of the incidence
tree. At tree diameter four the centre is a graph vertex on every
triangle. Any one of these triangles serves as the central triangle.
Tree diameter two is the single triangle.

## Infinite ranges

The [simultaneous attachment lemma](distributed.md) applies with
one pair of blocks. The following table gives the size $`d`$ of the
initial windmill at the corner that needs $`a`$ additions.

| Residue of $`n`$ modulo three | $`d`$ | Sufficient order |
| --- | --- | --- |
| 0 | 5 | $`n\ge129`$ |
| 1 | 9 | $`n\ge229`$ |
| 2 | 1 | $`n\ge29`$ |

Each $`d`$ is 0 or 1 modulo four, so an ordinary Skolem sequence
gives a graceful windmill of $`d`$ triangles with zero at the hub.
Designate any one of its triangles as central. In the notation of
the lemma use $`d`$ for its starting order and set

```math
 q=1,\quad s=(n+2d-1)/3,\quad t=s-3d,\quad L=2s+1.
```

Our choice makes $`s`$ integral, and $`n\ge25d+4`$ gives $`s\ge9d+1`$.
We have $`n=d+t+L`$. The preparation and the lemma together need
$`d-1+t=(n-4d-4)/3`$ of the $`a`$ additions at zero. These are
available since $`a\ge(n-1)/3`$. The remaining $`L`$ additions
can be made in the exact prescribed numbers at the three corners.
This proves every entry of the table for all larger orders in
the same residue class.

## Finite certificate

The unhandled orders are the positive integers below the indicated
thresholds in their own residue class. There are 127 such orders.
For each, the checker loops over $`0\le c\le\lfloor(n-1)/3\rfloor`$
and $`c\le b\le\lfloor(n-1-c)/2\rfloor`$, putting $`a=n-1-b-c`$.
This gives the required set of 132,261 pairs consisting of an order
and a sorted multiplicity triple.

For a direct witness the first label triple is the central triangle.
Every later one has one prescribed central label and two distinct
new labels. The checker verifies this rule, counts the added
triangles at each corner, and checks all labels are in range. It
sorts the $`3n`$ absolute edge differences and compares them with

```math
 1,\ldots,3n-1,M,\qquad
 M=\begin{cases}3n & n\equiv0,1\pmod4,\\3n+1 & n\equiv2,3\pmod4.\end{cases}
```

The certificate has three encodings. A space separates fields.
Commas separate the entries of a pair or triple.

### Explicit triangles

A `D` line gives the order and all the triples. There are 42
such lines.

### Lists of left positions

An `L` line gives $`n`$ and $`n-1`$ numbers $`u_i`$, indexed by
$`i=4,\ldots,n+2`$. Each following line consisting only of digits
specifies one witness with centre $`(0,1,3)`$. The digit at index
$`i`$ is $`2h+e`$ with $`e\in\{0,1\}`$. Let $`x`$ be entry $`h`$
of $`(0,1,3)`$ using zero-based indexing. Add the triangle

```math
 (x,x+y,x+n+2+u_i+i),\qquad
 y=\begin{cases}i&e=0,\\n+2+u_i&e=1.\end{cases}
```

The checker tests the resulting triples directly. The 48 lists of
positions encode 2,916 witnesses.

### Common templates at a fixed order

A `P` line gives $`n`$ and two lists of pairs separated by a
vertical bar. There are 85 such lines, one per remaining order.
Write $`d,t`$ for the two list lengths. Set

```math
 s=3d+t,\qquad L=2s+1,\qquad N=s+L.
```

For each first-list pair $`(u,v)`$ take the fixed triple $`(0,u,v)`$.
The very first one is $`(0,1,3)`$. For each second-list pair take
the fixed triple $`(0,v-u,N+2L+v)`$.

Make another $`L`$ triangles, initially at zero, as follows.
For $`-s\le j\le s`$ use

```math
 u=1+(j\bmod L),\qquad v=L+1+(2j\bmod L),
```

with nonnegative remainders. The triples are

```math
 \begin{cases}
 (0,N+v,v-u)&j\lt0,
 \\ (0,N+v,N+u)&j\ge0.
 \end{cases}
```

In order of increasing $`v`$, leave the first $`a-d-t+1`$ of
these triangles at zero, translate the next $`b`$ by one and
the remaining $`c`$ by three. The fixed triangles account for
the central triangle and $`d+t-1`$ of the additions at zero.
The checker verifies that all three lengths are nonnegative
and sum to $`L`$.

The triples at zero undergo the complete direct check before
translation. Translation leaves every edge difference unchanged.
Thus it only remains to check injectivity and the range of the
labels for each pair of cuts. Represent a set of nonnegative
labels by the integer whose set bits are exactly those labels.
The initial direct check ensures that the two nonzero labels on
each movable triangle never repeat. The exclusive-or of two prefix
sets therefore gives exactly the labels in the intervening interval.
Shifts by one and three translate these sets. Their union with the
unshifted and fixed labels must have $`2n+1`$ elements and maximum
at most $`M`$. This tests every cut, covering 129,303 cases.

The checker removes each validated order and multiplicity triple
from the required set, rejecting duplicates and checking that
nothing remains. This completes the proof.

## Reproduction and scope

From this directory run

```sh
python3 -B check_diameter.py
python3 -B check_diameter.py --direct
```

The second command also expands every translated example and
recomputes every difference. Both checks use only the standard
library. In a separate C++ replay I expanded all 132,261
configurations, comprising 20,957,032 triangles. The infinite
ranges in the table account for another 207,896 configurations
through order 228 and all orders thereafter.

The [source audit](audit.md) covers the earlier windmill results.
For example, [Alkasasbeh, Dyer and Shalaby, Theorem 4.1](https://arxiv.org/pdf/2006.16396v2#page=26)
and [Shirazi, Theorem 7.1](https://doi.org/10.5281/zenodo.22905151)
concern at most three and exactly four pendants outside a windmill
respectively. Here $`b+c`$ can grow without bound, even when no
vertex belongs to much more than one third of the triangles.
I also searched the terms triangular cactus, diameter three,
central triangle, friendship graphs, multiple centres and windmill
attachments. The searches included the 2026 Gallian survey,
arXiv, DataCite, Crossref, citing records and the project and
external indexes in the audit. I found no earlier general result
for this diameter. The search was bounded. The argument makes
no assertion of full coverage at larger diameters.
