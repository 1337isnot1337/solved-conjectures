# Boundary concentration persists at five-edge connectivity

**Partial tensor result, November 29, 2026.** There are five-port
fragments whose closures are simple, 5-regular, 5-edge-connected graphs
and whose normalized 3-flow tensors converge to
$`(1/2,1/2,0,0,0)`$. Permuting ports gives disjoint two-coordinate
limits. Consequently even this connectivity class admits no uniform
positive angle between boundary tensors and no containing closed convex
cone with strictly positive pairings between all its nonzero elements.

Every finite tensor in this construction has **all five coordinates
positive**. The result does not refute finite nonvanishing or a
nonclosed invariant class. The graphs have nontrivial five-edge cuts;
no claim is made about essentially 6-edge-connected cores. This is a
strengthening of the [four-port cone obstruction](CONE-OBSTRUCTION.md),
not a proof or disproof of Tutte's conjecture. Priority is unestablished.

## Six-port block and exact transfer matrices

Use the nine-vertex five-port fragment $H$ and eighteen-vertex four-port
fragment $K$ from the preceding note, with their displayed labels.
The five-port minority counts of $H$ are
$`(108,88,68,88,60)`$, at endpoints $`(0,1,3,4,7)`$.
The four ordered ports of $K$ are at $`(3,7,12,16)`$.

Delete the internal edge $03$ from $K$ and expose its two ends as
additional ports. The resulting six-port block $F$ has ordered
endpoints $`(3,7,12,16,0,3)`$; repeated endpoints denote distinct
ports. Its internal graph is 3-edge-connected, and its six-port closure
is 5-edge-connected. Also, $H$ is internally 4-edge-connected and its
five-port closure is 5-edge-connected. These finite assertions are
certified by exhaustive integer cut enumeration in
[core_cone.py](core_cone.py).

Take the left triple of $F$ to be positions $`(0,1,5)`$ and the
right triple to be positions $`(2,3,4)`$. As before, a transfer
matrix uses inward signs on the left and negatives of inward signs
on the right. Conservation modulo three separates it into three charge
blocks. The charge-zero states are $`---,+++`$; the charge-one states
are $`-++,+-+,++-`$. The matrices are

```math
M_0=16\begin{pmatrix}1122&1068\\1068&1122\end{pmatrix},
\qquad
M_1=16B,
\qquad
B=\begin{pmatrix}
205&211&575
\\299&309&805
\\205&211&575
\end{pmatrix}.
```

The charge-two block is $16JBJ$, where $J$ reverses the three state
indices. All entries are positive. The eigenvalues of $M_0/16$ are
2190 and 54. The largest column sum of $B$ is 1955, strictly less than
2190. Thus the charge-zero sector grows faster than either charged
sector under repeated composition. Internal 3-edge connectivity alone
does not force the opposite spectral dominance.

The checker obtains the entire six-port tensor in two ways: direct
contraction, and gluing two independent orientation censuses on its
nine-vertex halves, with respectively $2^{19}$ and $2^{20}$ internal
orientations. This verifies the displayed integers without floating-point
spectral calculations.

## A simple five-connected chain

Start with a copy of $H$. Its first three ports feed the left triple of
the first block $F$. Join each block's right triple to the next block's
left triple in the displayed order. Leave the last right triple and
the last two ports of $H$ open. Close those five ports at one new vertex
$w$. For $k\ge1$ blocks, the closed graph has $`18k+10`$ vertices,
all of degree five.

It is simple. The internal graphs of the blocks are simple. The two
coincident left port endpoints of $F$ are attached to two distinct
vertices of $H$ or of the previous right triple. The two bypass ports
of $H$ have distinct endpoints, and the last right triple also has
distinct endpoints. Thus neither chain joins nor closing at $w$ create
parallel edges or loops.

Here is a cut proof of 5-edge connectivity for every $k$. Contract the
fragments to obtain a cycle: one edge bundle has size two, and every
other bundle has size three. Its minimum cut is five. A cut that
partially crosses two fragments already contains at least six internal
edges, because each fragment is internally at least 3-edge-connected.
A cut crossing no fragment is a cut of the quotient cycle. If exactly
one fragment is partially crossed and all other quotient vertices lie
on the same side, its closure has cut size at least five. Otherwise,
deleting the partial vertex from the quotient cycle leaves a path with
all bundle sizes at least two. The cut therefore has at least two
edges between fully included and fully excluded fragments, in addition
to at least three internal edges of the partial fragment. This exhausts
the possibilities. Since every vertex has degree five, connectivity is
exactly five.

## Exact concentration and its scope

Order the remaining five ports as the two bypass ports followed by
the last right triple. Let $a_{k,i}$ count orientations with minority
at port $i$. Transfer multiplication gives

```math
(a_{k,0},a_{k,1})
=16^k\left(74\cdot2190^k+14\cdot54^k,
            74\cdot2190^k-14\cdot54^k\right),
```

and

```math
(a_{k,2},a_{k,3},a_{k,4})=16^k(108,88,68)B^k.
```

Indeed, the two bypass minorities enter the charge-zero block with
weights 88 and 60, whose symmetric and antisymmetric parts are 74 and
14. The remaining three minorities enter the charged block with weights
108, 88 and 68. Reversing the charge-two state order gives the displayed
charged formula.

All five entries remain positive. The column-sum bound gives
$`a_{k,i}\le16^k\cdot108\cdot1955^k`$ for $`2\le i\le4`$,
whereas the first two coordinates are asymptotic to
$`16^k\cdot74\cdot2190^k`$. Hence

```math
\frac{a_k}{\|a_k\|_1}\longrightarrow(1/2,1/2,0,0,0).
```

Port relabeling gives another such family with limit
$`(0,0,1/2,1/2,0)`$. Their normalized inner products tend to zero.
Any closed convex cone containing all these actual five-connected
signatures contains both nonzero, orthogonal limits. This rules out
pairwise strict positivity on the whole closed cone. It does **not**
rule out strict positivity of pairings between finite graph tensors:
every entry of each tensor constructed here is positive.

The computation and proof specifically eliminate a proposed repair of
the earlier cone argument by excluding nontrivial four-edge cuts.
They leave open a support argument with more graph information, or a
restriction excluding nontrivial five-edge cuts as well.
In fact, the second nine-vertex half of every block has exactly three
edges to its first half and two edges to the next stage, giving an
explicit nontrivial five-edge cut throughout this family.

```sh
python3 research/tutte-three-flow/core_cone.py
```

In addition to the primitive certificates, the checker contracts the
complete open chains for $k=1,2$, verifies all five displayed counts,
and checks simplicity and degree five after closure. The cut and
transfer arguments prove the assertions for every $k\ge1$.
