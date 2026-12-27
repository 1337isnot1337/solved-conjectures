# An odd prime-power obstruction for quadrangle lifts

For any finite field $`F=\mathbb F_q`$ of characteristic $`p\ge5`$, let the points and lines both be copies of $`F^4`$, with coordinates $`(x,u,v,z)`$ and $`(y,s,t,r)`$. Join them when

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g_y(x).
```

[Hughes, Theorem 1](https://doi.org/10.5281/zenodo.25618738) proves that this graph always contains an eight-cycle over a prime field with $`p\ge5`$. The question for arbitrary functions over proper odd extensions is expressly left open. We obtain the following case over extensions of **every degree**.

**Proposition.** Suppose the column functions have the form

```math
g_y(x)=a_y x^2+B_y(x)+c_y+f(x),
```

where the $`B_y:F\to F`$ are arbitrary additive maps and $`f`$ is any common function. Then the graph contains a simple eight-cycle.

This is partial progress on the lift question. It leaves both [Lazebnik and Wang, Problem 11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds28/pdf/#page=15) and the lower bound in [Erdős problem 572](https://www.erdosproblems.com/572) open. The additive maps may be linear over the prime field without being linear over the full field. The hypothesis on the quadratic part is substantive.

## 1. Reducing the quadratic coefficients

Absorb $`c_y`$ into the line coordinate and $`f(x)`$ into the point coordinate. Suppose there is no eight-cycle. In a point-to-point step along a line of direction $`y`$, changing the first point coordinate by $`b`$ adds $`b(1,y,y^2)`$ to the first three point coordinates and adds $`g_y(x+b)-g_y(x)`$ to the last. A closed word of four such steps with nonzero increments and cyclically different consecutive directions gives a simple eight-cycle. In the first three coordinates two consecutive steps cannot return since the two direction vectors are independent. A coincidence of opposite lines would also give a two-step return, using their intervening step and the common line.

The map $`y\mapsto a_y`$ is injective. Otherwise alternating the two directions with increments $`b,c,-b,-c`$, for any $`b,c\ne0`$, gives a closed word. The additive parts cancel and the common quadratic telescopes.

For four distinct directions $`y_i`$, take a nonzero relation

```math
\sum_{i=1}^4 b_i(1,y_i,y_i^2)=0.
```

All $`b_i`$ are nonzero by Vandermonde independence. The final change in the fourth coordinate is affine in the initial $`x`$ with linear coefficient $`2\sum_i b_i a_{y_i}`$. If this coefficient were nonzero one could choose $`x`$ to close the word. Thus the $`a_{y_i}`$ satisfy every such relation. Interpolating on three fixed directions gives $`a_y`$ as a polynomial of degree at most two. In odd characteristic an injective such polynomial must have degree one. We may absorb its constant term times $`x^2`$ into the point coordinate and scale the last coordinates, obtaining

```math
g_y(x)=yx^2+B_y(x)
```

with possibly changed additive maps.

## 2. Paths between two directions

Fix distinct directions $`y,z`$. Start at a line of direction $`y`$. For a third direction $`w\notin\{y,z\}`$ use two successive line-to-line steps with intermediate line of direction $`w`$ and final line of direction $`z`$. Choose the first point coordinates

```math
x=\frac{\lambda}{y-w},\qquad x'=\frac{\lambda}{z-w},\qquad
\lambda\in\mathbb F_p^\times.
```

These are distinct. In the second and third line coordinates the total changes are

```math
(w-y)x+(z-w)x'=0,\qquad
(w^2-y^2)x+(z^2-w^2)x'=(z-y)\lambda .
```

The negative of the last-coordinate change is

```math
(g_y-g_w)(x)-(g_z-g_w)(x')
=\lambda^2 A_w+\lambda D_w,\qquad
A_w=\frac1{y-w}-\frac1{z-w},
```

where $`D_w`$ is independent of $`\lambda`$ by prime-field linearity. For fixed $`\lambda`$ the $`q-2`$ values must be distinct. Indeed two paths with the same endpoint have four different line directions. The first points of these paths have different first coordinates, as do the second points. A first point cannot coincide with a second point from the other path, since that would give a point incident with the initial and final lines. Their equal second coordinate would force its first coordinate to be zero, which is impossible. Thus a collision gives a simple eight-cycle.

## 3. Two missing values

Let $`h_3`$ be the third complete homogeneous symmetric polynomial, the coefficient of $`T^3`$ in $`\prod_w(1-X_w T)^{-1}`$. Any $`q-2`$ distinct values in $`F`$ satisfy $`h_3=0`$. Indeed if the missing values are $`a,b`$, the product of inverses equals

```math
\frac{(1-aT)(1-bT)}{1-T^{q-1}},
```

and $`q-1>3`$. Dividing the path values by $`\lambda`$ shows that $`h_3((D_w+\lambda A_w)_w)`$ vanishes for all $`p-1\ge4`$ nonzero elements of the prime field. This polynomial of degree at most three is identically zero. In particular $`h_3((A_w)_w)=0`$.

But writing $`w=y+(z-y)u`$ gives $`A_w=-(z-y)^{-1}c_u`$ with $`c_u=1/(u(1-u))`$ for $`u\notin\{0,1\}`$. The power sums of this last list are

```math
S_1=-2,\qquad S_2=-6,\qquad S_3=-20 .
```

For example, for $`j=1,2,3`$ use

```math
c_u^j=\sum_{i=1}^j\binom{2j-i-1}{j-1}
\big(u^{-i}+(1-u)^{-i}\big),
```

by the principal parts at zero and one. Each reciprocal power sums to $`-1`$ on the punctured list since $`i\lt q-1`$. Consequently

```math
6 h_3((c_u)_u)=S_1^3+3 S_1 S_2+2 S_3=-12 .
```

The right side is nonzero in every characteristic under consideration. This contradicts the vanishing and proves the proposition.
