# Line sums and ternary rank for Conway's 99-graph

[Tracking issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Arithmetic checks](check.py) · [Scope and sources](SOURCES.md)

**Research result, 12 December 2026.** Suppose a simple graph with parameters $`(99,14,1,2)`$ exists. Let $`A`$ be its adjacency matrix and $`B`$ its point-by-triangle incidence matrix. Define $`L=\ker B^\mathsf{T}`$ over the field of three elements, with $`\ell=\dim L`$. Thus each triangle is either monochromatic or has all three colors for each labeling in $`L`$.

* The code $`L`$ is totally isotropic. At every vertex the subcode zero on its closed neighborhood has dimension at most three. The argument here gives $`1\le\ell\le11`$ and the ternary rank of $`B`$ is at least 88.
* For the triangle intersection graph with adjacency $`K=B^\mathsf{T}B-3I`$, the ternary rank of $`K-K^2`$ is exactly $`45-2\ell`$. In particular it is odd and at least 23.

The [character argument](FOURIER.md) improves these bounds to $`\ell\le10`$, incidence rank at least **89** and centered rank at least **25**. The [integer certificate](check_fourier.py) checks the finite optimization.

This removes low ranks in the [centered code formulation](https://github.com/YesterdaysLemon/conway-99-research/tree/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave171-pq-centered-code). It does not eliminate the high ranks. The constants alone would give $`\ell=1`$ and rank 43. No automorphism or absence of prisms is assumed.

The [two-code test](MOD33.md) gives a separate equivalence using minimum vectors of a pair of lattices built from the full ternary and eleven-element projections. The existence of a passing pair is open. The [two projected triangle lattices](PROJECTIONS.md) give a limitation of the approach. After separate membership tests, matching the two projections of an integer combination has only a seven-primary obstruction.

The [entry restrictions](ELEVEN.md) refine the 466 bound from [c9912's first note in PR #1966](https://github.com/1337isnot1337/solved-conjectures/blob/d09b69c8e2a16bfca1759a0d15a6fa48f986c95a/research/conway-99-positive-glue/README.md). In every maximal seven-extension of the positive projection lattice at least 466 additional labels remain after restricting all entries to the interval from minus one to two.

## 1. Lift the point labels

Each edge is in one triangle, so each vertex lies in seven and there are 231 triangles. Put $`G=BB^\mathsf{T}=A+7I`$. The integer identity $`A^2+A=12I+2J`$ gives

```math
G^2=13G-30I+2J.
```

Take any integral lift $`x`$ of a word of $`L`$. Then $`B^\mathsf{T}x`$ and $`Gx`$ are divisible by three. The coordinate sum of $`B^\mathsf{T}x`$ is seven times that of $`x`$, so the sum of $`x`$ is divisible by three. In the displayed identity paired against $`x`$ on both sides, the terms $`x^\mathsf{T}G^2x`$, $`x^\mathsf{T}Gx`$ and $`x^\mathsf{T}Jx`$ are therefore multiples of nine. It follows that $`3\mid x^\mathsf{T}x`$. Polarization proves total isotropy.

Over the ternary field, $`G^2=G-J`$ and $`GJ=JG=J^2=0`$. Hence $`E=G^2`$ is a symmetric idempotent of rank 54. Indeed, over the rationals the eigenvalues of $`G`$ are 21, 10 and 3 with multiplicities 1, 54 and 44 by trace and the adjacency identity. Reduction of the characteristic polynomial for $`G^2`$ gives the rank. Put $`V=\ker E`$, a nondegenerate 45-space. As $`U=\mathop{\mathrm{im}} B=L^\perp`$ contains the image of $`E`$, we have

```math
U=\mathop{\mathrm{im}} E\perp U_0,\qquad U_0=U\cap V,\qquad
U_0^\perp\cap V=L\subseteq U_0.
```

Each column of $`B`$ sums to zero in the field, so $`G=E+J`$ agrees with $`E`$ on $`U`$. Consequently $`K-K^2=B^\mathsf{T}(I-G)B=-B^\mathsf{T}AB`$ represents the pullback of the ordinary dot product on $`U_0`$ under a surjection. Its rank is $`\dim U_0-\dim L=45-2\ell`$. This uses the integer lift to specialize the rank calculation of [Wave 191](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave191-global-star-module-proof-b/derivation.md).

## 2. A word vanishing on a closed neighborhood

Fix a vertex $`p`$, its neighborhood $`D`$ of 14 points and the remaining set $`R`$ of 84. Let $`H\subseteq L`$ be the subcode vanishing on the closed neighborhood of $`p`$. For a nonzero word use the lift $`x\in\{0,1,-1\}^{99}`$. Each vertex of $`R`$ has two neighbors in $`D`$. The twelve neighbors in $`R`$ of each vertex of $`D`$ come in six pairs of opposite labels, since each pair completes a triangle with that vertex. So the positive and negative counts are both some $`m`$. By Section 1, $`3\mid m`$.

Let $`b`$ count triangles with all three labels, and let $`r_i`$ be the number of these triangles through vertex $`i`$. Then

```math
(Ax)_i=(14-3r_i)x_i,\qquad x^\mathsf{T}Ax=28m-6b.
```

Indeed at a nonzero point each monochromatic triangle contributes twice its label and each rainbow triangle contributes its negative. At a zero point the sum is zero. Since the lift sums to zero, its Rayleigh quotient lies between the restricted eigenvalues 3 and $`-4`$, so

```math
11m/3\lt b\le6m.
```

The lower bound is strict since equality would force $`Ax=3x`$ and $`14-3r_i=3`$ on the support. Write $`z=99-2m`$ for the size of the zero class. Its indicator has adjacency quadratic form $`14z-2b`$, at most $`3z+z^2/9`$ by the same spectral bound after removing its mean. Hence $`b\ge mz/9`$, giving $`z\le54`$ and $`m\ge24`$.

Exactly $`2m`$ rainbow triangles meet $`D`$, by counting incidences between the support and $`D`$. At a zero point of $`R`$, two of its seven triangles already contain a point of $`D`$ and so are monochromatic. Counting rainbow triangles by their unique zero point gives

```math
11m/3\lt b\le2m+5(84-2m).
```

Thus $`m\lt36`$. The possible values are 24, 27, 30 and 33.

## 3. Equality at half weight 24

Suppose $`m=24`$. Write $`S_0,S_1`$ for the sums of $`r_i^2`$ on the zeros and on the support respectively. Squaring $`Ax`$ from Section 2 and using $`A^2=12I+2J-A`$ gives

```math
9S_1=174b-198\cdot48.
```

For the indicator of the 51 zeros, the neighbor count is $`14-2r_i`$ on a zero and $`r_i`$ on the support. The same identity gives

```math
4S_0+S_1=2\cdot51^2-198\cdot51+58b,
\qquad S_0=29b/3-960.
```

On $`D`$ the 14 counts sum to 48. On the 36 zeros in $`R`$ they sum to $`b-48`$. Use $`(r_i-3)(r_i-4)\ge0`$ on the former and $`(r_i-2)(r_i-3)\ge0`$ on the latter to obtain

```math
29b/3-960=S_0\ge 7\cdot48-12\cdot14+5(b-48)-6\cdot36=5b-288.
```

Thus $`b\ge144`$, with equality by Section 2. Every inequality is tight. We have $`Ax=-4x`$, so $`r_i=6`$ on the support. At a zero of $`R`$ we have $`r_i\in\{2,3\}`$ and on $`D`$ we have $`r_i\in\{3,4\}`$.

## 4. No three minimum directions on a projective line

A projective point of $`H`$ is a pair of nonzero words opposite to one another. Write $`m_f`$ for the half weight of such a word. We show that the points with $`m_f=24`$ form a cap, meaning no three are collinear.

Suppose $`f,g,f+g`$ are three distinct minimum directions, choosing signs of the independent words $`f,g`$ as needed. Put $`s=m_{f-g}`$. Label the vertices by the ordered pairs of their values under $`f,g`$. On $`R`$ the multiplicities of opposite labels coincide by the pairing through $`D`$. Half the number of vertices with nonzero pair is $`(72+s)/3`$, since each nonzero pair contributes to three of the four words. Write $`x_f`$ for the signed lift. Then

```math
(x_f+x_g-x_{f+g})/3
```

is a $`-4`$ eigenvector supported on the labels $`(1,1),(-1,-1)`$, with values 1 and $`-1`$ there. Each of its signs occurs $`(72+s)/3-s`$ times. This is positive. If each sign occurs $`k`$ times, a positive site needs at least four negative neighbors. Counting common positive neighbors of pairs of negative sites gives $`6k\le2\binom{k}{2}`$. Hence $`k\ge7`$, forcing $`s=24`$.

Now each of the four projective directions of nonzero pair labels contains eight vertices of each sign. Each triangle has either a constant pair label or the three points of an affine line over the field of three elements. Indeed any two distinct pair labels force the third, because all three sum to zero. In the nonconstant case exactly three of the four words are rainbow on it. Index the four words by their kernel directions in the pair-label plane. At a vertex let $`h`$ count incident nonconstant triangles and $`h_j`$ those of direction $`j`$. The four rainbow counts are $`h-h_j`$, with sum $`3h`$.

* At a nonzero pair label in direction $`i`$ three counts are six and the remaining one is two or three. Divisibility by three forces the latter to be three. Thus $`h=7`$, $`h_i=4`$ and the other three direction counts equal one. This point sees four neighbors of the opposite label, none of its own label and one of each of the six labels off direction $`i`$.
* At a zero pair label in $`R`$ each count is two or three. The sum is nine or twelve, giving $`h=3`$ or 4 and each $`h_j\le1`$.
* On $`D`$ each count is three or four. The sum is twelve or fifteen, so $`h=4`$ or 5 and each $`h_j`$ is one or two.

Fix a nonzero pair label and its class of eight points. The class is independent, so its pairs have $`2\binom82=56`$ common-neighbor incidences. The eight opposite points give $`8\binom42=48`$. No other point of $`R`$ sees more than one class member. On $`D`$ the class has sixteen incidences, with one or two per point, giving two further pairs. The root sees none. This accounts for only 50, a contradiction.

## 5. Excluding four dimensions after shortening

Suppose a four-dimensional subspace $`F\subseteq H`$ exists. Write $`a,c`$ for the numbers among its 40 projective points with half weights 24 and 30 respectively. The points counted by $`a`$ form a cap by Section 4. A cap in the projective plane over the ternary field has size at most four. Indeed, four lines through a cap point give an upper bound of five. With five points every line meeting the cap would contain two cap points, impossible by counting them on the lines through any exterior point. Thus $`a\le10`$ in projective three-space, by counting on the four planes through a secant.

Use evaluation labels in $`F^*`$ on $`R`$. Join the two points of each pair through $`D`$. This gives a simple 2-regular graph since a repeated edge would have two common neighbors completing it to triangles. A cycle of length three would also use an edge twice in triangles. Opposite evaluation labels alternate on each cycle. Consequently for each projective label $`j`$, the multiplicity $`u_j`$ of **each** sign is zero or at least two. The zero label occurs either zero times or at least four times. Put

```math
n=\sum_j u_j,\qquad Q=\sum_j u_j^2.
```

Thus $`n=42`$ or $`n\le40`$, and $`Q\ge2n`$. In the sum for $`m_f`$ a label contributes $`u_j`$ just when it does not annihilate $`f`$. A given label contributes for 27 projective words, and two distinct ones contribute together for 18. Hence

```math
\sum_f m_f=27n,\qquad \sum_f m_f^2=18n^2+9Q.
```

Summing $`(m_f-27)(m_f-33)/9`$ gives

```math
3a-c=2n^2-180n+3960+Q.
```

For $`n\le40`$ the right side is at least 40, impossible. Hence $`n=42`$. Let $`e=a+c`$ count even half weights, and $`s`$ count labels of odd multiplicity. Then

```math
e=4a+72-Q,\qquad Q=84+\sum_j u_j(u_j-2)\ge84+3s.
```

Thus $`a\le e\le4a-12-3s`$, so $`s\le6`$ because $`a\le10`$. Also $`s`$ is even. If $`s=0`$ then $`e=40`$ is impossible. For $`s=2`$, exactly 18 points have odd half weight, so $`e=22`$ forces $`a=10`$. The points of even half weight lie in the union of two planes. Indeed the two odd labels take equal or opposite values on those points. These planes contain at most eight cap points together.

It remains to consider $`s=4,6`$. Here $`e\le4a-24\le16`$ and $`a\ge8`$. First suppose the odd labels have a common projective zero $`w`$. The parity of $`m_f`$ is constant away from $`w`$ on each line through $`w`$, since it depends only on which odd labels vanish. Hence $`e=1+3t`$ for some $`t\le5`$, and the cap is on those $`t`$ lines together with $`w`$. If $`a=8`$, then $`e=8`$, impossible. For $`a\ge9`$ we need all five lines and cannot use $`w`$. Some three of these lines lie in a plane, since the directions through $`w`$ form a projective plane and five directions cannot be a cap. Their plane and the two remaining lines contain at most eight cap points.

Finally suppose the odd labels span $`F^*`$. Their evaluations form a ternary linear code $`C`$ of length $`s`$ and dimension four. Its parity sum is

```math
4e-79=\sum_{y\in C}(-1)^{\mathrm{wt}(y)}
=\frac{1}{3^{s-4}}\sum_{z\in C^\perp}(-1)^{s-\mathrm{wt}(z)}2^{\mathrm{wt}(z)}.
```

The first equality includes the zero word and both signs of each projective point. The second follows by averaging the additive characters of the dual code. The one-coordinate sum of the signs is $`-1`$ for the trivial character and 2 otherwise. For $`s=4`$ this gives $`e=20`$, too large. For $`s=6`$ the sum divided by nine is at least $`(1-8\cdot32)/9`$, while $`e\le4a-30\le10`$ gives $`4e-79\le-39`$. This is impossible.

We conclude $`\dim H\le3`$. A restriction to a closed neighborhood is specified by the root value and one value on each of seven matched pairs. Hence $`\ell\le3+8=11`$, completing the proof.

This is a partial theorem with a self-audit. No independent mathematical review, formal verification or external refereeing has been obtained.
