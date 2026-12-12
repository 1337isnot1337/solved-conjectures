# Affine lines and orthogonal spheres

[Davies and Yuditsky, *Polynomial Gyárfás–Sumner conjecture for graphs
of bounded boxicity*, p. 45](https://igt.centre-mersenne.org/item/10.5802/igt.17.pdf#page=9)
ask two questions in Problem 4.1 and a further one in Problem 4.2.

**Corollary.** For every fixed dimension $`d`$ and every finite forest
$`F`$, each of the following graph families, restricted to graphs
without an induced copy of $`F`$, is polynomially χ-bounded.

1. Intersection graphs of finite families of affine lines in
   $`\mathbb R^d`$.
2. Orthogonality graphs of finite families of $`d`$-spheres of positive
   radius in $`\mathbb R^{d+1}`$.

This answers **the line question of Problem 4.1 and all of Problem
4.2**. The second question in Problem 4.1 concerns segments. It is
outside the conclusion. These statements apply the
[edge-stable theorem](https://github.com/1337isnot1337/solved-conjectures/blob/6ddfcbc0c7c52cbbe60182e9388d9bc445906313/research/gyarfas-sumner/edge-stable/PROOF.md)
with a rank bound that depends only on the dimension.

## A rank bound for Boolean combinations of zero tests

Allow a fixed number $`m`$ of tests, each of the form

```math
 \langle a_i(x),b_i(z)\rangle=0,
 \qquad a_i(x),b_i(z)\in K_i^{s_i}.
```

Here each $`K_i`$ is a field. The pairing is the sum of coordinate
products. The output is any fixed Boolean function of the answers.
The maps on the two arguments may differ. To obtain a graph we
require a symmetric output and no loops. If a formula specifies
adjacency only for distinct vertices, suppress loops using one extra
zero test for equality of distinct rational labels assigned to
vertices. The two vectors for labels $`u,v`$ are $`(u,1)`$ and
$`(1,-v)`$.

If this output shatters a binary test tree of height $`h`$, then

```math
 2^h \le \prod_{i=1}^{m}
 \left(\sum_{j=0}^{s_i}\binom{h}{j}\right).
```

Indeed, take any path and one vertex $`x`$ realizing it. At the start
let $`U_i=K_i^{s_i}`$. At a node testing against $`z`$, predict zero
for test $`i`$ exactly when $`b_i(z)`$ annihilates $`U_i`$. Retain
the invariant $`a_i(x)\in U_i`$. An error can only mean that the
pairing vanishes despite the prediction of a nonzero value. In that
case intersect $`U_i`$ with the kernel of the functional, retaining
$`a_i(x)`$ and dropping the dimension by one. Leave it unchanged on
a correct prediction.

For each $`i`$, record the set of depths of the errors, of size at
most $`s_i`$. These records alone recover the path. At a node the
current subspaces determine the predictions, the records determine
the corrections and updates, and the Boolean function gives the next
branch. This argument uses an encoding of each realized path, so it
does not require inferring the individual answers from the Boolean
output. Counting encodings gives the inequality. The right side has
polynomial growth for fixed test sizes, so the height is bounded.
For a single zero test one also has the direct height bound $`s_1`$.

A polynomial equation in two fixed-length data vectors is such a test.
Collect the monomials in the first vector and take the corresponding
coefficients, evaluated at the second vector, as the other input to the
pairing. Thus Boolean combinations of a bounded number of polynomial
equalities of bounded degree in a bounded number of variables give
a uniform rank bound. The fields and graph orders may vary.

## Lines

Represent a line by a point $`p`$ and a nonzero direction $`u`$.
Two lines $`p+\mathbb R u`$ and $`q+\mathbb R v`$ intersect exactly
when $`q-p`$ is in the span of $`u,v`$. Equivalently,

```math
 \mathrm{rank}[u\ v]=\mathrm{rank}[u\ v\ (q-p)].
```

These ranks are determined by which minors vanish. For fixed $`d`$
there are boundedly many such tests, of degrees at most three. This
covers parallel, coincident, skew and intersecting lines, including
dimensions where some cases cannot arise. It makes no general-position
assumption. More generally, testing whether two affine subspaces meet
uses the same argument with bases of their direction spaces, padded
with zeros to fixed length.

## Spheres

Let the centres be $`p,q`$ and the radii $`r,s\gt0`$. For $`d\ge1`$,
the two spheres are orthogonal exactly when

```math
 \lVert p-q\rVert^2=r^2+s^2.
```

At a common point the two radius vectors are normals, so orthogonality
implies the equality. Conversely the equality gives
$`\lvert r-s\rvert\lt \lVert p-q\rVert\lt r+s`$.
In a plane through the centres there is a triangle with these side
lengths. Its third vertex is on both spheres. At every common point
the two radius vectors have dot product zero by the equality.
If zero-dimensional spheres in the real line are included, nonzero
normal vectors there cannot be perpendicular.

For $`d\ge1`$ this is just one zero pairing, on vectors of length
$`d+3`$,

```math
 (p,\lVert p\rVert^2-r^2,1),\qquad
 (-2q,1,\lVert q\rVert^2-s^2).
```

A sphere paired with itself gives $`-2r^2\ne0`$, so no loop correction
is needed here. One can use $`D=d+3`$ directly in the rank recurrence.

Thus the neighborhood ranks in both applications are uniformly bounded
and the edge-stable theorem proves the corollary.

## Why this leaves the segment question

Intersection of the supporting lines does not ensure that an
intersection point lies on both segments. In fact, use the horizontal
segments from $`(0,i)`$ to $`(i,i)`$ and the vertical segments from
$`(j,0)`$ to $`(j,n)`$ for $`1\le i,j\le n`$. They meet exactly for
$`j\le i`$, so the family has unbounded half-graph length already
in the plane. The uniform rank hypothesis used here cannot hold on
all segment graphs.
