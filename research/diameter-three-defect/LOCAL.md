# Local restrictions on a sublinear Moore defect

[Issue #1499](https://github.com/1337isnot1337/solved-conjectures/issues/1499) · [Garbe's question on page 21](https://arxiv.org/pdf/2611.26037v1#page=21) · [Global bounds](README.md) · [Finite checks](check_local.py)

**Research checkpoint, 12 December 2026.** The question asks for a defect of at least a constant times the maximum degree for diameter three. Here are necessary local conditions on any counterexample sequence. The unconditional [four-fifths bound](TRACE-NORM.md) remains stronger than the unconditional exponent derived below.

## Statement

Suppose the maximum degree is at most $`d`$, the diameter is at most three and the number of vertices is

```math
n=1+d+d(d-1)+d(d-1)^2-f .
```

For vertices $`x,y`$ let $`E_{xy}`$ be the number of nonbacktracking walks of lengths zero through three from $`x`$ to $`y`$, less one. Call $`y`$ a repeat at $`x`$ if $`E_{xy}\gt0`$. On the set of repeats at $`x`$, join two distinct vertices when they have a common neighbor in the original graph. Let $`\rho_x`$ be the spectral radius of this auxiliary graph, taken as zero for an empty graph. Write

```math
B_x=\sum_y E_{xy}^2,\qquad
s=\frac1n\sum_x B_x,\qquad b=\min_x B_x .
```

**Theorem.** Along any sequence with $`d\to\infty`$ and $`f=o(d)`$,

```math
b=(1-o(1))s\ge (1/8-o(1))d .
```

In addition, the following finite bound holds whenever the graph is regular of degree $`d`$, has girth at least five, and $`f\gt0`$.

```math
\frac1n\sum_x\frac1{\rho_x+6b/f}
\le \left(\frac{f}{b}\right)^2 . \tag{1}
```

In particular, putting $`u=b/f`$, the fraction of roots with $`\rho_x\le \eta u^2`$ is at most $`\eta+6/u`$ for every $`\eta\ge0`$. Along a sublinear sequence $`u\to\infty`$. The same restriction holds if one replaces the spectral radius by maximum degree, or even by the number of repeats. Thus the repeated paths cannot concentrate on a small set of roots, and their endpoints must exhibit substantial overlap at distance two.

## Spreading the second moment

In the sublinear setting, for all sufficiently large $`d`$ the graph is regular of degree $`d`$ with girth at least five, by the [walk count](TRACE-NORM.md#1-the-setting). We work under these two finite hypotheses. With $`A`$ the adjacency matrix and $`J`$ the all-ones matrix,

```math
E=A^3+A^2-2(d-1)A-(d-1)I-J,\qquad H=A^2-dI .
```

Thus $`E`$ is nonnegative and symmetric with row sums $`f`$, and commutes with $`A`$. Also $`H`$ is the zero-one matrix for distance two. Define

```math
Q_x=(EHE)_{xx},\qquad 0\le Q_x\le \min(f^2,\rho_x B_x).
```

The second upper bound follows by restricting the row of $`E`$ to its support and applying the Rayleigh quotient there.

The upper bound $`Q_x\le f^2`$ is also noted in [the coordination comment on #1499](https://github.com/1337isnot1337/solved-conjectures/issues/1499#issuecomment-7648040659). View $`B`$ as a column vector. Nonnegativity and commutation give

```math
(AB)_x
\le\sum_y (AE)_{xy}^2
=\sum_y (EA)_{xy}^2=d B_x+Q_x.
```

Iterating $`AB\le d B+f^2\mathbf1`$ three times and using $`J\le A^3+A^2`$ entrywise gives

```math
ns\le(d^3+d^2)b+(3d^2+2d)f^2 .
```

On a sublinear sequence the [shifted determinant and second-moment comparison](ENTROPY.md#3-the-shifted-determinant) give $`s\ge (1/8-o(1))d`$. That calculation only needs $`f=o(d)`$ here. Indeed its scaled root equation has perturbation $`O(d^{-1/2})`$ as before, and the principal contribution $`d^2 f^2`$ to the energy comparison is $`o(nd^2)`$. Since $`n\sim d^3`$ and $`f^2/d=o(d)`$, the minimum is at least $`(1-o(1))s`$, as claimed.

## An involution on pairs of paths

If $`e=E_{xy}\gt0`$, the $`e+1`$ walks are simple paths of length two or three with disjoint interiors. Indeed, a path of length zero or one cannot have a different such walk by the girth. Any two distinct such paths sharing an internal vertex would produce a triangle or a quadrangle. There is at most one path of length two.

Let $`\mathcal C_x`$ consist of the choices of $`y`$ and an ordered pair of different paths $`p,q`$ from $`x`$ to $`y`$ as above. There are $`B_x+f`$ choices. Write $`a`$ for the first vertex after $`x`$ on $`p`$ and $`c`$ for the last vertex before $`y`$ on $`q`$. The cycle has two paths from $`a`$ to $`c`$.

- Follow the edge from $`a`$ to $`x`$, then $`q`$ up to $`c`$.
- Follow the rest of $`p`$ to $`y`$, then the edge to $`c`$.

In that order these have the lengths of $`q,p`$. Hence $`e'=E_{ac}\ge1`$. This operation is an involution of the disjoint union of all the $`\mathcal C_x`$. The new first step goes to $`x`$ and the new penultimate vertex on the second path is $`y`$. This includes cycles of length five.

For a fixed pair $`x,y`$ the first neighbors on the paths are distinct, and so are the last neighbors. Thus in the block of $`E`$ on the neighbors of $`x`$ and the neighbors of $`y`$, the entries $`e'`$ for all ordered choices occupy distinct positions. Each of the $`e+1`$ selected rows has $`e`$ such positions. Every other row has sum at least $`e`$, since for $`a\sim x`$ its sum is

```math
(EA)_{ay}=(AE)_{ay}\ge E_{xy}.
```

The whole block has sum $`(AEA)_{xy}=d e+(HE)_{xy}`$. Subtracting the baseline of $`e`$ per row and multiplying by $`e`$ gives, after summing over $`y`$,

```math
\sum_{\mathcal C_x} e(e'-1)\le \sum_y E_{xy}(HE)_{xy}=Q_x . \tag{2}
```

**A sharper choice of graph.** The proof works even if one retains an edge between repeats only when the common neighbor is at distance at most two from $`x`$. To see this, sum first by the selected columns $`c`$, each of which already contains $`e`$ selected entries. Its excess over $`e`$ equals

```math
(AE)_{xc}-e=(EA)_{xc}-e=\sum_{z\sim c,\ z\ne y}E_{xz}.
```

Every selected $`c`$ lies on a path from $`x`$ to $`y`$ at distance one or two from $`x`$. The positive summands therefore correspond to edges $`y,z`$ in the smaller graph, counted once because of the girth. Thus in (2), and in the argument below, one may use the quadratic form on the smaller graph in place of $`Q_x`$. The spreading step still uses the full $`Q_x`$.

This is where the diameter constraint matters. Without coverage of every ordered pair, truncating negative entries to zero need not preserve commutation.

## A harmonic bound

Put $`P_x=\sum_{\mathcal C_x} 1/(e'+1)`$. Since $`\sum_{\mathcal C_x}1/(e+1)=f`$, the involution gives $`\sum_x P_x=nf`$. For each choice,

```math
1-\frac1{e+1}-\frac2{e'+1}
\le \left(\frac{e(e'-1)}{(e+1)(e'+1)}\right)^{1/3}.
```

Indeed the product inside the root is at least the left side and belongs to $`[0,1]`$. Summing, then applying Hölder's inequality with (2), yields

```math
B_x-2P_x\le (Q_x f P_x)^{1/3}.
```

The inequality $`(1-r)^3\ge1-3r`$ for $`0\le r\le1`$ now implies

```math
B_x^3\le (Q_x f+6B_x^2) P_x.
```

When $`2P_x\gt B_x`$ this follows directly. For $`f\gt0`$ all $`B_x`$ are positive, so

```math
P_x\ge\frac{B_x^2}{\rho_x f+6B_x}
\ge\frac{b^2}{\rho_x f+6b} .
```

The last function of $`b`$ is increasing. Summing proves (1). Alternatively, summing before cubing and using $`Q_x\le f^2`$ gives $`s\le 2f+f^{4/3}`$. This recovers the three-quarters exponent by a short weighted count.

## Scope

The argument does not give a uniform upper bound on $`\rho_x`$. For example in the incidence graph of a projective plane of order $`q`$, the repeats at a point are the $`q^2`$ nonincident lines. They are mutually at distance two. Here $`u=q`$ and $`\rho_x=q^2-1`$, illustrating the square in the estimate. This family has large defect and does not resolve Garbe's question.

Written argument by OpenAI Codex for Cinna Davis's collection. Run `python3 -B check_local.py` in this directory. The [companion check](check_local.py) enumerates the involution and tests the finite estimates with exact arithmetic on ten graphs, including a cubic example with two different values of the second moment. It tests (1) with the smaller Rayleigh quotient in place of the spectral radius. It is a cross-check of the reasoning. There is no independent review, Lean verification or external refereeing of this checkpoint.
