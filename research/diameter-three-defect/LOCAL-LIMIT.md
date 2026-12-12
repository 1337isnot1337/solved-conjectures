# A limitation of the local approach to a linear diameter-three defect

[Problem and sources](README.md) · [Trace norm](TRACE-NORM.md) ·
[Local second moments](LOCAL.md) · [Issue 1499](https://github.com/1337isnot1337/solved-conjectures/issues/1499)

[Garbe, p. 21](https://arxiv.org/pdf/2611.26037v1#page=21) asks for a linear
saving at diameter three. The upper estimate in the trace norm argument
uses only short repetitions and the girth. This note shows why that
approach requires an extra hypothesis to reach a linear saving.

For a regular graph of degree $`d`$ and girth at least five, let $`R_{xy}`$
be the number of nonbacktracking walks of lengths zero to three from
$`x`$ to $`y`$ in excess of one, **truncated below at zero**. At diameter
three this is exactly the defect matrix, and the common row sum equals
the defect. Write $`A`$ for adjacency and $`n`$ for the number of vertices.

**Proposition.** For every prime $`q`$ there is a finite connected regular
graph of girth six and diameter **greater than three** with

```math
\begin{aligned}
 d&=q^6+q^2(q+1),& \sum_y R_{xy}&=q^5=:f,& \sum_y R_{xy}^2&=q^6,
 \\ \frac{nq^3}{\sqrt 3}&\le \|R\|_*\le nq^3,&
 \|AR-RA\|_F^2&\ge 2nq^{12}.
\end{aligned}
```

Here the norms are the sum of the singular values and the Frobenius
norm, respectively. Thus even for uniform local statistics and $`f=o(d)`$
the trace norm can have order $`n\sqrt d=n\Theta(f^{3/5})`$. In
particular no upper bound $`O(n f^\alpha)`$ with $`\alpha\lt 3/5`$ follows
just from regularity, girth at least five and the local row bound on
repetitions. The construction does not contradict the diameter-three
conjecture. There the matrix commutes with adjacency.

## A finite system of blocks

Put $`r=q^2`$, $`h=q^6`$, $`v=2(q^2+q+1)`$. Use a finite connected bipartite
incidence graph with one class consisting of ordinary vertices and the
other consisting of blocks. Each ordinary vertex belongs to $`r`$ plane
blocks of size $`v`$ and $`h`$ connector blocks of size two. Require girth
greater than twelve.

For existence, begin with $`v`$ ordinary vertices, $`r`$ plane blocks each
containing them all, and $`h`$ copies of a perfect matching, each matched
pair getting its own connector block. Distinct blocks have distinct
vertices in the incidence graph even if membership is identical.
To increase the girth of a finite simple graph with edge set $`S`$, use
copies of each vertex indexed by binary vectors on $`S`$. Traversing an
edge toggles its coordinate. The new graph covers the old one, preserving
all local incidence types. Any cycle of length at most the old girth
would project to a cyclically nonbacktracking closed walk of that length.
It must be a simple cycle, since a repeated vertex would give a shorter
cycle. Such a walk toggles some coordinate exactly once, so cannot close
upstairs. Iterating and taking a connected component gives the required
incidence graph.

On each plane block draw the point-line incidence graph of the projective
plane over the field of order $`q`$, assigning the vertices arbitrarily to
its points and lines. On each connector draw one edge. We retain just
the ordinary vertices, together with these edges. The resulting graph
is connected and simple, since each block graph is connected and two
blocks share at most one vertex. Its degree is $`r(q+1)+h`$.

Every simple cycle of length at most six lies in one block. Otherwise
group successive edges cyclically by block, obtaining at least two runs.
The successive runs and their change vertices give a nonbacktracking
closed walk of length at most twelve in the incidence graph. Its girth
excludes this. Each plane graph has girth six by bipartiteness, the unique
line through two points and the existence of noncollinear triples.

## Short walks and moments

Any two distinct nonbacktracking walks with the same endpoints and
lengths at most three must be disjoint internally, both of length three.
Indeed they are simple, and their union contains a cycle of length at
most six. Thus they lie in one plane block. The block is uniquely
determined by the endpoints. In a plane, a point to a nonincident line
has $`q+1`$ such paths, one through each point on that line. All other
pairs have at most one short path. Each ordinary vertex therefore has
$`r q^2`$ repeat partners of weight $`q`$, yielding the two row identities.

For a fixed root, the graph on its repeat partners joining pairs with
a common neighbor consists of $`r`$ disjoint cliques of order $`q^2`$.
Within a block this is the plane property. Across distinct blocks the
two partners are joined through the root by two successive block steps.
A second route of at most two block steps would have to coincide with
this one, by the incidence girth. Such a route of two original edges
through the root cannot exist, since repeat partners are nonadjacent
to the root. The common neighbor within a plane lies at distance two
from the root. Thus even the smaller local graph in the [harmonic
bound](LOCAL.md) has spectral radius $`q^2-1`$.

We have $`\mathop{\mathrm{tr}}R^2=nq^6`$. To count closed four-step
walks in the repeat graph, first consider just one plane. From a given
vertex there are $`q^2`$ unweighted return walks of two steps, and
$`q^2-q`$ two-step walks to any other vertex on the same side. This
counts lines missing two points or its dual.

A four-step closed walk with edges in different blocks has to consist
cyclically of two two-step returns. In fact the graph of block incidences
visited by the walk is a tree, since the incidence walk has length eight.
Every used block has at least two distinct ordinary vertices on the walk.
Each of its incident edges in that tree is traversed at least twice in
the closed incidence walk, so there are at most two blocks. In the
two-block case the walk switches at their unique common vertex. There
are two choices of the pairing of consecutive steps around the cycle.
Consequently at any vertex $`x`$,

```math
 (R^4)_{xx}=q^4\big[r\big(q^4+(q^2+q)(q^2-q)^2\big)
                      +2 r(r-1)q^4\big]\le 3q^{12}.
```

For the pairing crossing the start, first go to a repeat partner,
make a return there through a second block and retrace the first step.
This has the same count as the pairing with two returns at the start.
For the inequality use $`q^4+(q^2+q)(q^2-q)^2=q^6-q^5+q^3`$.
Hölder applied to the singular values gives

```math
 \|R\|_*\ge
 \frac{(\mathop{\mathrm{tr}}R^2)^{3/2}}{(\mathop{\mathrm{tr}}R^4)^{1/2}},
 \qquad
 \|R\|_*\le \sqrt{n\mathop{\mathrm{tr}}R^2},
```

which proves both bounds.

## Why the example fails at diameter three

Whenever $`x`$ goes by connector to $`u`$ and then by a repeat to $`y`$,
the route between $`x,y`$ using two blocks is unique, again by the
incidence girth. Thus $`(AR)_{xy}\ge q`$ and $`(RA)_{xy}=0`$.
These ordered pairs are distinct for different choices of the route.
There are $`nh r q^2`$ of them, and their reversals give the opposite
discrepancy. This gives the stated commutator bound. At diameter three,
$`R=A^3+A^2-2(d-1)A-(d-1)I-J`$ for the all-ones matrix $`J`$, and so
$`AR=RA`$ by regularity.

This is a research obstruction to a method. The [finite checks](check_limit.py)
verify the local block counts and mixed returns, without constructing
the large covers. No independent review or Lean verification.
