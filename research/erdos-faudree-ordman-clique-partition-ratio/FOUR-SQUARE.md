# The sharp bound for four covering cliques

**Theorem.** The supremum of the unbounded profile objective
$`x^TYx/2`$ on four covering labels is $`1/14`$. In particular, on
graphs with edge clique cover number four, the sharp limiting value
of the ratio of the partition number to four times the squared
order is $`1/56`$.

The [lower certificate and transfer](REDUCTION.md) give the lower
bound and the passage to graphs. For the upper bound take a
maximizing mass distribution $x$ for any fixed feasible $Y$. Suppose
$`x^TYx\gt t=1/7`$. By the [four-cover alternative](FOUR-GRAM.md)
and [exclusion of high stars](FOUR-STAR.md), there is an active
square with every cross score at least 0.527. We rule this out.

## Notation and the weighted bound

The square consists of opposite pairs $`0,1`$ and $`2,3`$ of
complementary doubletons. Write $S$ for the square. Each singleton
$L$ meets two endpoints of a square edge. Each other outside type
$T$ meets all of $S$. This follows by listing the third pair of
complementary doubletons and the types of size at least three.

Use the [weighted cap criterion](FOUR-STAR.md#a-weighted-form-of-the-capped-score-argument).
For the stationary equations take $`W=\max(Y,-10)`$ entrywise
and further raise diagonal entries on $S$ to at least $`-2`$.
The criterion uses only $`W\ge Y`$ in these equations. It uses
the original matrix for the clique inequality.

Put $`p_{ij}=W_{ij}`$ on a square edge, $`h_i=-W_{ii}`$
and $`A_k=\sum_{i\in S}W_{ki}`$ for any active $k$. Then
$`h_i\ge2p_{ij}-1`$ on square edges. All square profiles of
size up to five remain valid for $W$. To check a reduction to
$`h_i=2`$, only at least two copies of $i$ need consideration.
For two copies and $`b=1,2,3`$ copies of $j$, use
$`2b p_{ij}-2-\binom b2 h_j\le1`$ by the preceding bound.
For three or more copies, the penalty at $i$ alone suffices.
The same two-type inequalities with equal occupancies three
or four also remain valid, by $`h_i+h_j\ge 1+2p_{ij}`$
when one penalty was set to two.

Use the vectors of the [star proof](FOUR-STAR.md#inner-products)
with label entries 0.51627 for both doubletons and triples.
All intersecting pairs have inner product at least
$`1/2`$. For a doubleton and a triple with one common label this
follows from

```math
 r^2+\sqrt{(2/3)(1-2r^2)(1-3r^2)}\gt1/2,
 \qquad r=0.51627 .
```

For a square vertex and a singleton we use the stronger bound
$`g=0.51627`$. In every other case take $`g=1/2`$.

To recall the criterion, take $`\theta\ge0`$ and $`z\ge0`$
supported on $S$, not both zero. Put

```math
 r_i=t(\theta+\|z\|_1)-(Wz)_i,\qquad
 H(a,b)=\tfrac12(\sqrt a+\sqrt b)^2 .
```

A contradiction follows if $`r_i\ge0`$ on all active types and
for every positive score $`p=W_{ij}`$,

```math
 H(r_i,r_j)\ge\theta B_g(p),\qquad
 B_g(p)=\frac{p-g\max(p,2p-0.5858)}{\min(2p,1)}. \tag{1}
```

In particular $`B_{1/2}(p)`$ is 0.25 up to $`1/2`$ and
$`\min(p/2,0.2929)`$ thereafter. The maximum of
$`B_{0.51627}`$ is $`(1-0.51627)\cdot0.5858`$.

## The uniform test

First suppose $`A_i+A_j\le0.93`$ on every square edge. Take
$`\theta=1`$ and $`z_i=1/20`$ on the square. Every $`A_i\le1`$
by the two-copy inequalities on $S$ and the triangle inequalities
on a matching seen by an outside type. Hence
$`r_i\ge m=t-(1-4t)/20`$. For $`A_i+A_j\le M`$ we have

```math
 H(r_i,r_j)\ge H\left(m,\ 2t+(8t-M)/20-m\right).
```

Indeed $H$ is increasing in both arguments and, for fixed sum, is
smallest at the most unequal allocation. This bound for
$`M=0.93,0.973,1.473`$ is at least $`0.2929,0.2715,0.25`$,
respectively, by squaring.

For other positive edges of score $p$ the following estimates apply.

* For two outside types take a matching on the square. For $T,T'$
  add the two four-position inequalities with the endpoints of
  each matching edge. For $L,T$ take the matching containing
  the edge seen by $L$, use the four positions on that edge and
  the triangle with $T$ on the other. In either case the two
  $A$ values sum to at most $`2-2(0.527)-p`$. Distinct
  singletons are disjoint.
* For $`i\in S`$ and $T$, take the two square neighbors $k,l$
  in order $`p_{ik}\ge p_{il}`$. Write $`i'`$ for the opposite
  vertex. Add the inequalities on $`(i,i,k,T)`$ and
  $`(i',l,T)`$ to get
  $`A_i+A_T\le2-p_{ik}+p_{il}-p_{i'l}-p\le1.473-p`$.
  For $i,L$ with $L$ meeting the edge $ik$ and $l$ the remaining
  neighbor, the first inequality alone gives
  $`A_i+A_L\le1-p_{ik}+p_{il}-p\le1.473-p`$.
  The four-position bound survives a reduction to $`h_i=2`$
  by the triangle and $`p+p_{ik}\le2`$.

For $`p\le0.5`$ use the bound for $`M=1.473`$. For
$`0.5\lt p\le0.543`$ use $`M=0.973`$, and for larger scores use
$`M=0.93`$. This proves (1).

## A test from the optimizing square distribution

It remains that on some square edge $ij$,

```math
 A_i+A_j\ge0.93. \tag{2}
```

Choose a probability vector $v$ maximizing $`v^TW_Sv=s`$ on the
square alone. By the [four-cycle bound](TRIANGLE-FREE.md#profile-constraints-and-a-spectral-bound)
using two-type profiles through size five, $`s\le t`$.

Every square type has positive $v$-mass. Otherwise, for an omitted
type with total mass $a$ on the opposite side, the row against $v$
is at most $s$ by maximality. Thus $`0.527a\le s\le t`$ and
$`a\lt1/2`$. The other vertex on the same side has mass $`1-a`$
and row value $s$. With $b$ its larger cross score we would have

```math
 0.527a\le s\le ba-(2b-1)(1-a).
```

This is impossible since $`2b-1\gt b-0.527\ge0`$.
Consequently all four rows against $v$ equal $s$.

Put $`D=t-s`$ and $`Q_k=\sum_{i\in S}W_{ki}v_i`$.
The finite argument below proves the following outside row bounds.

| Types | Condition | Upper bound |
| --- | --- | --- |
| $`L`$ | always | $`Q_L\le t+0.9D`$ |
| $`T`$ | always | $`Q_T\le t+0.4D`$ |
| $`T,T'`$ | score at least 0.51 | $`Q_T+Q_{T'}\le2t-0.45D`$ |
| $`L,T`$ | score at least 0.51 | $`Q_L+Q_T\le2t`$ |
| $`L,T`$ | score at least 0.56 | $`Q_L+Q_T\le2t-0.45D`$ |

Take $`\theta=D,\ z=0.022v`$. If $`D=0`$, the first two bounds
give $`r_i\ge0`$ and suffice. Otherwise the lower bounds on
$`r_i/D`$ for square, singleton and remaining outside types are

```math
 a=t+0.022,\qquad b=t-0.9(0.022),\qquad c=t-0.4(0.022)
```

respectively. On the square the value equals $a$. The following
scalar inequalities follow by squaring and are also checked by
[four_square.py](four_square.py).

```math
 \begin{aligned}
 H(a,c)&\ge0.2929,\qquad H(a,b)\ge(1-0.51627)\cdot0.5858,
 \\ H(b,c)&\ge0.255,\qquad H(b,2t-b)\ge0.28,
 \\ H(b,2t+0.45(0.022)-b)&\ge0.2929 .
 \end{aligned}
```

The first line covers all positive pairs meeting $S$. The second
covers outside scores through 0.51 and then through 0.56, using
the lower bound on the sum of the two normalized $r$ values and
the individual lower bound $b$. The last covers higher scores.
This proves (1) subject to the table.

## Certifying the outside rows

The [integer checker](four_square.py) uses the two roles # The sharp bound for four covering cliques

**Theorem.** The supremum of the unbounded profile objective
$`x^TYx/2`$ on four covering labels is $`1/14`$. In particular, on
graphs with edge clique cover number four, the sharp limiting value
of the ratio of the partition number to four times the squared
order is $`1/56`$.

The [lower certificate and transfer](REDUCTION.md) give the lower
bound and the passage to graphs. For the upper bound take a
maximizing mass distribution $x$ for any fixed feasible $Y$. Suppose
$`x^TYx\gt t=1/7`$. By the [four-cover alternative](FOUR-GRAM.md)
and [exclusion of high stars](FOUR-STAR.md), there is an active
square with every cross score at least 0.527. We rule this out.

## Notation and the weighted bound

The square consists of opposite pairs $`0,1`$ and $`2,3`$ of
complementary doubletons. Write $S$ for the square. Each singleton
$L$ meets two endpoints of a square edge. Each other outside type
$T$ meets all of $S$. This follows by listing the third pair of
complementary doubletons and the types of size at least three.

Use the [weighted cap criterion](FOUR-STAR.md#a-weighted-form-of-the-capped-score-argument).
For the stationary equations take $`W=\max(Y,-10)`$ entrywise
and further raise diagonal entries on $S$ to at least $`-2`$.
The criterion uses only $`W\ge Y`$ in these equations. It uses
the original matrix for the clique inequality.

Put $`p_{ij}=W_{ij}`$ on a square edge, $`h_i=-W_{ii}`$
and $`A_k=\sum_{i\in S}W_{ki}`$ for any active $k$. Then
$`h_i\ge2p_{ij}-1`$ on square edges. All square profiles of
size up to five remain valid for $W$. To check a reduction to
$`h_i=2`$, only at least two copies of $i$ need consideration.
For two copies and $`b=1,2,3`$ copies of $j$, use
$`2b p_{ij}-2-\binom b2 h_j\le1`$ by the preceding bound.
For three or more copies, the penalty at $i$ alone suffices.
The same two-type inequalities with equal occupancies three
or four also remain valid, by $`h_i+h_j\ge 1+2p_{ij}`$
when one penalty was set to two.

Use the vectors of the [star proof](FOUR-STAR.md#inner-products)
with label entries 0.51627 for both doubletons and triples.
All intersecting pairs have inner product at least
$`1/2`$. For a doubleton and a triple with one common label this
follows from

```math
 r^2+\sqrt{(2/3)(1-2r^2)(1-3r^2)}\gt1/2,
 \qquad r=0.51627 .
```

For a square vertex and a singleton we use the stronger bound
$`g=0.51627`$. In every other case take $`g=1/2`$.

To recall the criterion, take $`\theta\ge0`$ and $`z\ge0`$
supported on $S$, not both zero. Put

```math
 r_i=t(\theta+\|z\|_1)-(Wz)_i,\qquad
 H(a,b)=\tfrac12(\sqrt a+\sqrt b)^2 .
```

A contradiction follows if $`r_i\ge0`$ on all active types and
for every positive score $`p=W_{ij}`$,

```math
 H(r_i,r_j)\ge\theta B_g(p),\qquad
 B_g(p)=\frac{p-g\max(p,2p-0.5858)}{\min(2p,1)}. \tag{1}
```

In particular $`B_{1/2}(p)`$ is 0.25 up to $`1/2`$ and
$`\min(p/2,0.2929)`$ thereafter. The maximum of
$`B_{0.51627}`$ is $`(1-0.51627)\cdot0.5858`$.

## The uniform test

First suppose $`A_i+A_j\le0.93`$ on every square edge. Take
$`\theta=1`$ and $`z_i=1/20`$ on the square. Every $`A_i\le1`$
by the two-copy inequalities on $S$ and the triangle inequalities
on a matching seen by an outside type. Hence
$`r_i\ge m=t-(1-4t)/20`$. For $`A_i+A_j\le M`$ we have

```math
 H(r_i,r_j)\ge H\left(m,\ 2t+(8t-M)/20-m\right).
```

Indeed $H$ is increasing in both arguments and, for fixed sum, is
smallest at the most unequal allocation. This bound for
$`M=0.93,0.973,1.473`$ is at least $`0.2929,0.2715,0.25`$,
respectively, by squaring.

For other positive edges of score $p$ the following estimates apply.

* For two outside types take a matching on the square. For $T,T'$
  add the two four-position inequalities with the endpoints of
  each matching edge. For $L,T$ take the matching containing
  the edge seen by $L$, use the four positions on that edge and
  the triangle with $T$ on the other. In either case the two
  $A$ values sum to at most $`2-2(0.527)-p`$. Distinct
  singletons are disjoint.
* For $`i\in S`$ and $T$, take the two square neighbors $k,l$
  in order $`p_{ik}\ge p_{il}`$. Write $`i'`$ for the opposite
  vertex. Add the inequalities on $`(i,i,k,T)`$ and
  $`(i',l,T)`$ to get
  $`A_i+A_T\le2-p_{ik}+p_{il}-p_{i'l}-p\le1.473-p`$.
  For $i,L$ with $L$ meeting the edge $ik$ and $l$ the remaining
  neighbor, the first inequality alone gives
  $`A_i+A_L\le1-p_{ik}+p_{il}-p\le1.473-p`$.
  The four-position bound survives a reduction to $`h_i=2`$
  by the triangle and $`p+p_{ik}\le2`$.

For $`p\le0.5`$ use the bound for $`M=1.473`$. For
$`0.5\lt p\le0.543`$ use $`M=0.973`$, and for larger scores use
$`M=0.93`$. This proves (1).

## A test from the optimizing square distribution

It remains that on some square edge $ij$,

```math
 A_i+A_j\ge0.93. \tag{2}
```

Choose a probability vector $v$ maximizing $`v^TW_Sv=s`$ on the
square alone. By the [four-cycle bound](TRIANGLE-FREE.md#profile-constraints-and-a-spectral-bound)
using two-type profiles through size five, $`s\le t`$.

Every square type has positive $v$-mass. Otherwise, for an omitted
type with total mass $a$ on the opposite side, the row against $v$
is at most $s$ by maximality. Thus $`0.527a\le s\le t`$ and
$`a\lt1/2`$. The other vertex on the same side has mass $`1-a`$
and row value $s$. With $b$ its larger cross score we would have

```math
 0.527a\le s\le ba-(2b-1)(1-a).
```

This is impossible since $`2b-1\gt b-0.527\ge0`$.
Consequently all four rows against $v$ equal $s$.

Put $`D=t-s`$ and $`Q_k=\sum_{i\in S}W_{ki}v_i`$.
The finite argument below proves the following outside row bounds.

| Types | Condition | Upper bound |
| --- | --- | --- |
| $`L`$ | always | $`Q_L\le t+0.9D`$ |
| $`T`$ | always | $`Q_T\le t+0.4D`$ |
| $`T,T'`$ | score at least 0.51 | $`Q_T+Q_{T'}\le2t-0.45D`$ |
| $`L,T`$ | score at least 0.51 | $`Q_L+Q_T\le2t`$ |
| $`L,T`$ | score at least 0.56 | $`Q_L+Q_T\le2t-0.45D`$ |

Take $`\theta=D,\ z=0.022v`$. If $`D=0`$, the first two bounds
give $`r_i\ge0`$ and suffice. Otherwise the lower bounds on
$`r_i/D`$ for square, singleton and remaining outside types are

```math
 a=t+0.022,\qquad b=t-0.9(0.022),\qquad c=t-0.4(0.022)
```

respectively. On the square the value equals $a$. The following
scalar inequalities follow by squaring and are also checked by
[four_square.py](four_square.py).

```math
 \begin{aligned}
 H(a,c)&\ge0.2929,\qquad H(a,b)\ge(1-0.51627)\cdot0.5858,
 \\ H(b,c)&\ge0.255,\qquad H(b,2t-b)\ge0.28,
 \\ H(b,2t+0.45(0.022)-b)&\ge0.2929 .
 \end{aligned}
```

The first line covers all positive pairs meeting $S$. The second
covers outside scores through 0.51 and then through 0.56, using
the lower bound on the sum of the two normalized $r$ values and
the individual lower bound $b$. The last covers higher scores.
This proves (1) subject to the table.

## Certifying the outside rows

The [integer checker](four_square.py) L`$ and
# The sharp bound for four covering cliques

**Theorem.** The supremum of the unbounded profile objective
$`x^TYx/2`$ on four covering labels is $`1/14`$. In particular, on
graphs with edge clique cover number four, the sharp limiting value
of the ratio of the partition number to four times the squared
order is $`1/56`$.

The [lower certificate and transfer](REDUCTION.md) give the lower
bound and the passage to graphs. For the upper bound take a
maximizing mass distribution $x$ for any fixed feasible $Y$. Suppose
$`x^TYx\gt t=1/7`$. By the [four-cover alternative](FOUR-GRAM.md)
and [exclusion of high stars](FOUR-STAR.md), there is an active
square with every cross score at least 0.527. We rule this out.

## Notation and the weighted bound

The square consists of opposite pairs $`0,1`$ and $`2,3`$ of
complementary doubletons. Write $S$ for the square. Each singleton
$L$ meets two endpoints of a square edge. Each other outside type
$T$ meets all of $S$. This follows by listing the third pair of
complementary doubletons and the types of size at least three.

Use the [weighted cap criterion](FOUR-STAR.md#a-weighted-form-of-the-capped-score-argument).
For the stationary equations take $`W=\max(Y,-10)`$ entrywise
and further raise diagonal entries on $S$ to at least $`-2`$.
The criterion uses only $`W\ge Y`$ in these equations. It uses
the original matrix for the clique inequality.

Put $`p_{ij}=W_{ij}`$ on a square edge, $`h_i=-W_{ii}`$
and $`A_k=\sum_{i\in S}W_{ki}`$ for any active $k$. Then
$`h_i\ge2p_{ij}-1`$ on square edges. All square profiles of
size up to five remain valid for $W$. To check a reduction to
$`h_i=2`$, only at least two copies of $i$ need consideration.
For two copies and $`b=1,2,3`$ copies of $j$, use
$`2b p_{ij}-2-\binom b2 h_j\le1`$ by the preceding bound.
For three or more copies, the penalty at $i$ alone suffices.
The same two-type inequalities with equal occupancies three
or four also remain valid, by $`h_i+h_j\ge 1+2p_{ij}`$
when one penalty was set to two.

Use the vectors of the [star proof](FOUR-STAR.md#inner-products)
with label entries 0.51627 for both doubletons and triples.
All intersecting pairs have inner product at least
$`1/2`$. For a doubleton and a triple with one common label this
follows from

```math
 r^2+\sqrt{(2/3)(1-2r^2)(1-3r^2)}\gt1/2,
 \qquad r=0.51627 .
```

For a square vertex and a singleton we use the stronger bound
$`g=0.51627`$. In every other case take $`g=1/2`$.

To recall the criterion, take $`\theta\ge0`$ and $`z\ge0`$
supported on $S$, not both zero. Put

```math
 r_i=t(\theta+\|z\|_1)-(Wz)_i,\qquad
 H(a,b)=\tfrac12(\sqrt a+\sqrt b)^2 .
```

A contradiction follows if $`r_i\ge0`$ on all active types and
for every positive score $`p=W_{ij}`$,

```math
 H(r_i,r_j)\ge\theta B_g(p),\qquad
 B_g(p)=\frac{p-g\max(p,2p-0.5858)}{\min(2p,1)}. \tag{1}
```

In particular $`B_{1/2}(p)`$ is 0.25 up to $`1/2`$ and
$`\min(p/2,0.2929)`$ thereafter. The maximum of
$`B_{0.51627}`$ is $`(1-0.51627)\cdot0.5858`$.

## The uniform test

First suppose $`A_i+A_j\le0.93`$ on every square edge. Take
$`\theta=1`$ and $`z_i=1/20`$ on the square. Every $`A_i\le1`$
by the two-copy inequalities on $S$ and the triangle inequalities
on a matching seen by an outside type. Hence
$`r_i\ge m=t-(1-4t)/20`$. For $`A_i+A_j\le M`$ we have

```math
 H(r_i,r_j)\ge H\left(m,\ 2t+(8t-M)/20-m\right).
```

Indeed $H$ is increasing in both arguments and, for fixed sum, is
smallest at the most unequal allocation. This bound for
$`M=0.93,0.973,1.473`$ is at least $`0.2929,0.2715,0.25`$,
respectively, by squaring.

For other positive edges of score $p$ the following estimates apply.

* For two outside types take a matching on the square. For $T,T'$
  add the two four-position inequalities with the endpoints of
  each matching edge. For $L,T$ take the matching containing
  the edge seen by $L$, use the four positions on that edge and
  the triangle with $T$ on the other. In either case the two
  $A$ values sum to at most $`2-2(0.527)-p`$. Distinct
  singletons are disjoint.
* For $`i\in S`$ and $T$, take the two square neighbors $k,l$
  in order $`p_{ik}\ge p_{il}`$. Write $`i'`$ for the opposite
  vertex. Add the inequalities on $`(i,i,k,T)`$ and
  $`(i',l,T)`$ to get
  $`A_i+A_T\le2-p_{ik}+p_{il}-p_{i'l}-p\le1.473-p`$.
  For $i,L$ with $L$ meeting the edge $ik$ and $l$ the remaining
  neighbor, the first inequality alone gives
  $`A_i+A_L\le1-p_{ik}+p_{il}-p\le1.473-p`$.
  The four-position bound survives a reduction to $`h_i=2`$
  by the triangle and $`p+p_{ik}\le2`$.

For $`p\le0.5`$ use the bound for $`M=1.473`$. For
$`0.5\lt p\le0.543`$ use $`M=0.973`$, and for larger scores use
$`M=0.93`$. This proves (1).

## A test from the optimizing square distribution

It remains that on some square edge $ij$,

```math
 A_i+A_j\ge0.93. \tag{2}
```

Choose a probability vector $v$ maximizing $`v^TW_Sv=s`$ on the
square alone. By the [four-cycle bound](TRIANGLE-FREE.md#profile-constraints-and-a-spectral-bound)
using two-type profiles through size five, $`s\le t`$.

Every square type has positive $v$-mass. Otherwise, for an omitted
type with total mass $a$ on the opposite side, the row against $v$
is at most $s$ by maximality. Thus $`0.527a\le s\le t`$ and
$`a\lt1/2`$. The other vertex on the same side has mass $`1-a`$
and row value $s$. With $b$ its larger cross score we would have

```math
 0.527a\le s\le ba-(2b-1)(1-a).
```

This is impossible since $`2b-1\gt b-0.527\ge0`$.
Consequently all four rows against $v$ equal $s$.

Put $`D=t-s`$ and $`Q_k=\sum_{i\in S}W_{ki}v_i`$.
The finite argument below proves the following outside row bounds.

| Types | Condition | Upper bound |
| --- | --- | --- |
| $`L`$ | always | $`Q_L\le t+0.9D`$ |
| $`T`$ | always | $`Q_T\le t+0.4D`$ |
| $`T,T'`$ | score at least 0.51 | $`Q_T+Q_{T'}\le2t-0.45D`$ |
| $`L,T`$ | score at least 0.51 | $`Q_L+Q_T\le2t`$ |
| $`L,T`$ | score at least 0.56 | $`Q_L+Q_T\le2t-0.45D`$ |

Take $`\theta=D,\ z=0.022v`$. If $`D=0`$, the first two bounds
give $`r_i\ge0`$ and suffice. Otherwise the lower bounds on
$`r_i/D`$ for square, singleton and remaining outside types are

```math
 a=t+0.022,\qquad b=t-0.9(0.022),\qquad c=t-0.4(0.022)
```

respectively. On the square the value equals $a$. The following
scalar inequalities follow by squaring and are also checked by
[four_square.py](four_square.py).

```math
 \begin{aligned}
 H(a,c)&\ge0.2929,\qquad H(a,b)\ge(1-0.51627)\cdot0.5858,
 \\ H(b,c)&\ge0.255,\qquad H(b,2t-b)\ge0.28,
 \\ H(b,2t+0.45(0.022)-b)&\ge0.2929 .
 \end{aligned}
```

The first line covers all positive pairs meeting $S$. The second
covers outside scores through 0.51 and then through 0.56, using
the lower bound on the sum of the two normalized $r$ values and
the individual lower bound $b$. The last covers higher scores.
This proves (1) subject to the table.

## Certifying the outside rows

The [integer checker](four_square.py) T`$ above, with at most two outside types present in one system.
By symmetry an $L$ sees vertices 0 and 2. For (2) we then distinguish
the same edge, an adjacent edge, and the opposite edge. With just a
$T$ all edges are equivalent. The two-$T$ bound does not need (2).
This gives eleven systems.

Let $X$ have first coordinate one, then the four square diagonal
scores, four crossing scores, and all present scores involving an
outside type except its diagonal. The lists of rows $`L X\ge0`$
in the checker impose the following conditions, with the letter
$L$ here denoting a matrix.

* The square diagonals are at least minus two. Each square edge
  has score at least 0.527. Use its two-type inequalities through
  size five and for occupancies three and three or four and four.
* Each additional score is in $`[-10,1]`$. Append one outside
  type to any square edge it sees, allowing positive occupancies
  of sum at most four on that edge. For two outside types use
  the triangle and four-position constraints with one common
  square vertex or the endpoints of a common square edge.
* Use the relevant outside score threshold and (2) as specified.

For the appended lists we already justified the case with two
copies of a square endpoint and one of the other. Three and one
with a reduced penalty at the tripled type gives at most seven
positive pairs minus six. For two and two, if one penalty was reduced,
the score is at most $`4p-(1+2p)+2(1-p)=1`$ by the triangle,
where $p$ is the square edge score. This proves validity for the
modified matrix. Without a reduction the original list inequalities
apply, as truncating at minus ten preserves all lists of size at
most five.

For each table row let $E$ be the one or two outside types used.
The desired inequality is $`F(v,X)\le0`$ with

```math
 R_k=Q_k-t,\qquad F=\sum_{k\in E}R_k+\beta R_3,
```

where $`\beta`$, in table order, is $`0.9,0.4,-0.45,0,-0.45`$.
Use seven additional expressions $C$ given by both signs of
$`R_i-R_3`$ for $`i=0,1,2`$, and $`R_3`$ itself. These are
nonpositive at the optimizing $v$.

Starting with the probability simplex, the checker bisects an edge
at its midpoint and visits both resulting simplices whenever a
certificate has not yet been found. To certify a simplex with
vertices $`v^{(j)}`$, use **the same** nonnegative multipliers $d$
for $C$ at every vertex. The nonnegative multipliers $`\mu_j`$
for $L$ can depend on the vertex. Require

```math
 F(v^{(j)},X)-d^TC(v^{(j)},X)+\mu_j^T L X\le0
```

for every $X$ with first coordinate one and remaining absolute
values at most ten. Writing the left side as $`u^T X`$, the check is
$`u_0+10\sum_{i\gt0}|u_i|\le0`$. Interpolate over the simplex with
$X$ fixed. Since $F,C$ are affine in $v$ and $d$ is common to the
vertices, the resulting certificate proves $`F(v,X)\le0`$ whenever
$`C(v,X)\le0`$ and $`LX\ge0`$. The vertices themselves need not
be stationary.

HiGHS proposes multipliers and suggests which edge to bisect.
Only integer inequalities accept a simplex, using dyadic vertices
and multipliers rounded to multiples of $`10^{-11}`$. The checker
uses signed 64-bit arrays only for small input coefficients and
vertex numerators with denominator at most $`2^{24}`$. The scaled
row entries before conversion to Python integers are bounded by
$`1000\cdot2^{24}`$. The final residual checks use Python integers.

Run `python3 research/erdos-faudree-ordman-clique-partition-ratio/four_square.py`
from the repository root with `highspy==1.16.1` and NumPy (tested with
2.5.5). Our run certified 257 simplices across the eleven systems.
The number of subdivisions may depend on the proposed multipliers.

This settles four covers, including all fifteen membership types.
Five covers remain for the full [ratio question](RATIO-SOURCES.md).
Written work by Cinna Davis and GPT-6.3 Astra on
[issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990).
No independent review or Lean verification is claimed.
