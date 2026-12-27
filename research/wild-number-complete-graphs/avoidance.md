# Counting starting layouts at order 33

This is a refinement of Krystian Boruszewski's [one-failure argument](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure). It supplies the starting layouts for [repairs](repair.md). Use a one-factorization on 34 points with prescribed root and a uniform partition of the other 33 points into eleven triples. A colour succeeds if its matching is connected after contracting the triples, as in the [triple criterion](order-39/README.md).

Write $`W`$ for the event that every colour succeeds. Write $`E`$ for the event that just one fails, with exactly two components, each containing at least two triples. A rooted label consists of a colour and the triple formed from its root mate and one of its ordinary edges. Let $`m`$ count the distinct labelled triples after forgetting their colours.

**Claim.** The following lower bounds apply, in parts per million.

| Range | $`2\Pr(W)+\Pr(E)`$ | $`\Pr(W\cup E)`$ |
| --- | ---: | ---: |
| All $`m`$ | 66,520 | 33,260 |
| $`m\le311`$ | 101,610 | 50,805 |
| $`m=176`$ | 262,620 | 131,310 |

The prior count gives 25,898 for the last column without the restriction on $`m`$. We use the same reduction, avoidance recurrence and support means. The additional estimate relates the number of disjoint pairs of forbidden triples to the multiplicity of their pair incidences. We also round the disjoint count to an even integer and optimize the recurrence on its full feasible range of means.

## Reduction and labels

Call the $`m`$ distinct triples forbidden. Let $`Z`$ say that none is a block of the partition. Let $`Y`$ count all choices of a colour and $`k=2,3,4,5`$ triples of the partition whose union, together with the root for odd $`k`$, is paired internally by the colour. On $`Z`$ any failed colour produces at least one such side, taking a smallest component. Three or more components give at least two, since at most one component can contain more than five triples. Thus on $`Z`$ we have $`Y=0`$ exactly on $`W`$ and $`Y=1`$ exactly on $`E`$. In particular,

```math
2\Pr(W)+\Pr(E)\ge 2\Pr(Z)-\mathbb E[Y\,1_Z].
```

There are $`33\cdot16=528`$ labels. Each ordinary pair occurs in exactly three, from the colour on that pair and the two colours joining its ends to the root. Each vertex occurs in 48 labels. Each forbidden triple has multiplicity between one and three. Hence $`176\le m\le528`$. Write

```math
a=528-m,\qquad b=3m-528.
```

In any subfamily of $`h`$ forbidden triples the number $`y`$ of labels satisfies

```math
\max(h,3h-b)\le y\le\min(3h,h+a).
```

For a region of $`q`$ points with complement of size $`p=33-q`$, let $`h,h'`$ count forbidden triples wholly on the two sides and $`y,y'`$ their label counts. Every crossing label uses exactly two crossing pairs, so

```math
y+y'=C=528-3pq/2,\qquad C-a\le h+h'\le\min(C,(C+b)/3).
```

Also $`y\le\binom q2`$, since each label uses three pairs and each pair has only three labels. The checker uses

```math
\begin{aligned}
h&\ge\max\left(0,\frac{C-\binom p2}{3},C-a-\min\left(\binom p2,\binom p3\right)\right),
\\ h&\le\min\left(m-\frac{528-C}3,\binom q2,\binom q3,C,\frac{C+b}3\right).
\end{aligned}
```

The first upper bound subtracts the distinct crossing triples from $`m`$.

## Disjoint pairs inside a region

Take $`h>0`$. For a point $`v`$ let $`d_v`$ count forbidden triples of the region containing it. For a pair $`P`$ write $`t_P`$ for the analogous count and $`g_P`$ for its count with labels. Set

```math
A=\sum_v d_v^2,\qquad B=\sum_P t_P^2.
```

The ordered count $`D`$ of disjoint pairs of forbidden triples is

```math
D=h(h-1)-A+B.
```

Indeed inclusion and exclusion on the common points counts a triple paired with itself with weight zero after subtracting the final $`h`$. Since $`t_P\le g_P\le3`$, with $`g_P=0`$ when $`t_P=0`$, we have $`t_P^2\le4t_P-g_P`$. Consequently

```math
B\le T=12h-3\max\left(h,3h-b,C-\binom p2\right).
```

For $`q\ge6`$ this yields the following two bounds.

```math
h(h-1)-\frac{9h^2}{2(q-1)}-\frac{q-6}{4}T
\le D\le
h(h-1)-\frac{9h^2}q+T .
```

The upper bound uses $`A\ge9h^2/q`$. For the lower bound set $`w_v=d_v-3h/q`$. Then

```math
2\sum_v w_v^2
=\sum_{P=\{v,u\}}(w_v+w_u)\left(t_P-\frac{3h}{\binom q2}\right).
```

The squared norm of the first factor is $`(q-2)\sum_v w_v^2`$ since the $`w_v`$ sum to zero. Cauchy–Schwarz gives

```math
A\le\frac{9h^2}q+\frac{q-2}4\left(B-\frac{9h^2}{\binom q2}\right).
```

Substitute in the identity for $`D`$. The coefficient of $`B`$ is now nonpositive.

We also use the prior spectral upper bound

```math
D\le(q-5)h+\left(\binom{q-3}3-(q-5)\right)\frac{h^2}{\binom q3}.
```

For completeness, the disjointness matrix on triples takes a containment indicator of an $`i`$-set to $`\binom{q-3-i}{3-i}`$ times the indicator of avoiding that set. The spans of the containment indicators are nested by summing over one-point extensions. By inclusion and exclusion the induced action modulo the preceding span is multiplication by $`(-1)^i\binom{q-3-i}{3-i}`$. Symmetry gives this action on the orthogonal difference. The largest eigenvalue off the constants is $`q-5`$. Apply the quadratic form to the forbidden-family indicator.

## The recurrence

In a uniform partition of a region $`Q`$ of size $`q`$ into triples let $`N`$ count the forbidden blocks. Define $`f_0(Q)=\Pr(N=0)`$ and $`f_j(Q)=\mathbb E[1/(j+N)]`$ for $`j\ge1`$. If $`T`$ is a uniform forbidden triple in $`Q`$ then

```math
\max(1,j) f_j(Q)
=1-\frac{h}{\binom{q-1}2}\mathbb E_T f_{j+1}(Q\setminus T).
```

For $`j=0`$ expand the indicator of $`N>0`$ as the sum of $`1/N`$ over forbidden blocks. For $`j>0`$ expand $`N/(j+N)`$ similarly. Each specified triple is a block with probability $`1/\binom{q-1}2`$ and conditional on this event the remaining partition is uniform. For $`h=0`$ the right side is one.

Let $`H_T`$ count forbidden triples in $`Q\setminus T`$. Its mean is $`D/h`$. To bound its range use $`r\le d_v\le s`$ with

```math
r=\max(0,q-17,3(q-17)-a),\qquad
s=\min\left(\binom{q-1}2,\frac{3(q-1)}2,\frac{\lfloor 3(q-1)/2\rfloor+b}3\right).
```

Indeed the label count through $`v`$ inside $`Q`$ is at least $`48-3p`$ and at most $`3(q-1)/2`$. Apply the multiplicity bounds. By inclusion and exclusion on $`T`$,

```math
H_T=h-\sum_{v\in T} d_v+\sum_{P\subset T,\ |P|=2}t_P-1.
```

Thus $`h-3s+2\le H_T\le\min(h-1,h-3r+8)`$. Also $`H_T\ge h-136`$. Over the full vertex set $`3\cdot48-3\cdot3`$ labels intersect $`T`$ in just one or two points, and the labels on $`T`$ add only one distinct triple.

At each step intersect this range with the region bounds at $`q-3`$. The mean lies in the resulting interval, further restricted by the bounds on $`D`$, rounding $`D`$ to even integers as it counts both orders. To bound an expectation from below use the lower convex envelope of the child lower bounds over this interval of means. For an upper bound negate the child upper bounds before applying the same operation and negate the answer. This follows from Jensen's inequality. If the constraints have no feasible child distribution the state is impossible. The recurrence alternates upper and lower bounds, using the negative sign of the expectation.

## Applying the tables

Compute a lower bound on $`\Pr(Z)`$ at $`(q,h)=(33,m)`$. To bound $`\mathbb E[Y\,1_Z]`$ fix $`k`$ and set $`q=3k,\ e=\lfloor q/2\rfloor`$. There are $`L=33\binom{16}e`$ colour-labelled supports of size $`q`$, obtained by taking $`e`$ ordinary matching edges and including the root mate if $`q`$ is odd. Each is realized as a union of $`k`$ blocks with probability $`\binom{11}k/\binom{33}q`$. Conditional on realization, the two partitions are independent. Hence the avoidance probability is bounded above by the product of the upper tables at $`(q,h)`$ and $`(33-q,h')`$.

The means of $`h,h'`$ over the supports follow by fixing a forbidden triple and a colour. Let $`u`$ indicate presence of that colour's root mate in the triple and $`i`$ presence of one of its ordinary edges. The four frequencies over all such pairs in order $`(0,0),(0,1),(1,0),(1,1)`$ are

```math
27m+528,\quad 3m-528,\quad 3m-528,\quad 528.
```

Indeed each triple meets three root mates and contains three edges, and simultaneous occurrence counts the labels. This triple meets $`d=3-u-i`$ ordinary matching edges. Its number of containing supports in this colour is $`\binom{16-d}{e-d}`$ unless $`u=1`$ and $`q`$ is even, when it is zero. Its number of disjoint supports is $`\binom{16-d}e`$ unless $`u=1`$ and $`q`$ is odd, when it is zero. Sum with the displayed frequencies and divide by $`L`$.

In odd parity $`h\ge e`$ from the selected pairs with the root mate. At $`k=2`$ we have $`h\le12`$ since each forbidden triple needs an internal edge of its labelling colour. The three selected edges of the support colour cannot serve, and any other edge gives at most one such triple. Use these constraints along with the bounds on $`h+h'`$.

For a trial slope $`\lambda`$ and each possible $`h`$, maximize the upper-table product plus $`\lambda h'`$ over the allowed $`h'`$. Bound the mean of these maxima using their upper concave envelope at the known mean of $`h`$, then subtract $`\lambda`$ times the mean of $`h'`$. The resulting bound is valid for every slope, so the search for a low price need not find the optimum. Multiply by $`L\binom{11}k/\binom{33}q`$ and sum over $`k`$.

Run the [integer checker](avoidance.cpp) from this directory.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror avoidance.cpp -o avoidance
./avoidance
```

The checker tests all 353 integer values of $`m`$. Table entries use outward rounding at scale $`10^8`$. The minima through $`m=176,311,528`$ are respectively $`26262546,10161981,6652043`$ at that scale. The last occurs at $`m=406`$. These are certified lower bounds, with no assertion of sharpness. This is a written proof with a finite arithmetic check.
