# An edge of maximum degree sum must meet the maximum class

**Partial result for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** Fix the [optimized constant](optimization.md) $`y`$. Suppose a counterexample exists. Use the [finite maximizing reduction](regularization.md) and combine all minimum-degree vertices as described below.

**Theorem.** In this maximizing weighted graph every edge attaining the largest endpoint degree sum has an endpoint of maximum degree. Every tight triangle containing the minimum vertex therefore has the same three degrees. This is a necessary condition on the reduced counterexample. It does not give the covering property in the [two-neighborhood theorem](two-neighborhoods.md).

## Reduction in finite dimension

Use the notation of [the regularity criterion](regularization.md). Degrees are normalized. The matrix $`W`$ is symmetric with entries in $`[0,1]`$, positive entries are edges, and triangle tests count repeated positions. Write $`D,l`$ for the largest and smallest degrees under the maximizing probability vector $`x`$. The mean is greater than $`1/2`$. With $`u=y/3`$, the criterion gives
```math
 Wp=r\mathbf1,\quad W\nu=q,\quad b=\nu^\top q,\quad
 \lambda=(1-\tau)/\tau\gt1,\quad
 d=Wx=\frac{\lambda r+q}{1+\lambda},
 \quad b=u-\lambda(r-u).
```
Here $`p`$ is a strictly positive probability vector and $`\nu`$ is the law of a uniform position of a random tight triangle. In particular $`r-1/2\gt (1/2-u)/\lambda`$. Set $`t_i=\nu_i/p_i`$. The multiplier signs give $`t_i t_j\le\lambda^2`$ on positive entries and the reverse on incomplete entries that can be opened, including fractional entries.

We give the finite details of the [minimum-block reduction](minimum-block.md). Any two rows share a positive neighbor by $`r\gt1/2`$. Thus the largest edge sum is at most $`y-l`$. Also $`D+2l\lt y`$ since otherwise all neighbors of a maximum vertex have degree $`l`$, and the mean is at most
```math
 Dl+(1-D)D\le (2+y)^2/24\lt1/2 .
```
Merge the minimum vertices, averaging incident entries with weights $`x`$ and using the two-coordinate average inside the merged block. This preserves all degrees. Triangles created with one minimum position are allowed by the largest edge bound, and those with at least two by $`D+2l\lt y`$. The smaller graph remains maximizing by padding with isolated zero-mass vertices.

Denote the single minimum vertex by $`Z`$. Apply the criterion anew. If the largest edge sum were strictly smaller than $`y-l`$, all openings incident to $`Z`$ would have strict triangle margins and $`t_Z`$ would be zero. Its entire row would have to be one, contrary to regularity. In fact we can allow all such openings even at equality. Both endpoints of every edge of sum $`y-l`$ already see $`Z`$, since they have a common neighbor and every such neighbor is minimum. A newly created triangle through $`Z`$ with a previously positive opposite edge thus has strict margin, and a newly opened opposite edge has the ordinary strict margin from the criterion. This justifies rerunning the finite multiplier argument with the extra openings. Use the resulting $`p,\nu,q`$ throughout.

As in the minimum-block argument,
```math
 T=t_Z=\max_i t_i\ge\lambda,\qquad k=\lambda^2/T,\qquad
 W_{Zi}=1\ (t_i\lt k),\quad W_{Zi}=0\ (t_i\gt k).
```
Indeed, if $`T\lt\lambda`$, the points with $`W_{Zi}\lt1`$ have $`t_i\gt\lambda`$ and form an independent set. Its $`p`$-mass is at least $`1-r`$ by the row at $`Z`$ and at most $`1-r`$ by independence. Hence all its members miss $`Z`$ completely but must see their entire complement including $`Z`$. And a vertex with $`t_i\gt T`$ could only see points of price below $`k`$, giving a row dominated by that of $`Z`$. Equality of the row integrals under $`p`$ would make it minimum too.

## What a top edge would have to miss

Use the $`q`$ scale, which preserves all degree comparisons. Set
```math
 M=\max q,\quad L=q_Z,\quad F=3b-L=1+\delta,\quad P=F-M,\quad
 e=2r-1,\quad z=p_Z,\quad C=\nu_Z=Tz .
```
Then $`F`$ is the maximum edge sum, $`L\lt P\le M`$ and $`C\le1/3`$ since a tight triangle cannot use two minimum positions. For a top edge $`ij`$, outside $`Z`$ a vertex sees at most one endpoint. Consequently $`\delta\ge Te`$. Indeed
```math
 \delta-Te=\sum_v (T-t_v)p_v(1-W_{iv}-W_{jv})\ge0.
```
Also $`\delta\gt0.024`$ by $`y\lt1.464`$ and $`T\ge\lambda`$.

Suppose neither endpoint has value $`M`$. Both exceed $`P`$. Thus $`P\lt M`$, the class $`A=\{q=M\}`$ is independent, and **every member of it misses both endpoints**. Put
```math
 a=M-1/3,\qquad \alpha=\nu(A),\qquad V=T/k=(T/\lambda)^2.
```
We have $`M\gt r`$ by $`p^\top q=r`$ and nonconstancy, and $`\alpha\ge a`$ by the [largest-value test](regularization.md#restrictions-on-the-largest-value). A maximum vertex can see two positions of a tight triangle only if the omitted position is maximum. Counting the two rows at $`ij`$ under the two measures gives
```math
 C\ge\alpha+\delta,\qquad z\ge p(A)+e . \tag{1}
```
A fraction at least $`3(C+\alpha)-1`$ of the tight triangles contain both $`Z`$ and a maximum position, by inclusion-exclusion. Their maximum positions have price at most $`k`$. Thus
```math
 C\ge Te+T p(A)\ge 0.024+\alpha+(V-1)(C+\alpha-1/3).
```
Since $`a\gt1/6`$, this rules out $`V\ge2`$. Using $`C\le1/3`$ now gives
```math
 1\le V\le B=(1/3-0.024)/a,\qquad
 0.024\le\delta\le\min(2a-1/3,1/3-a). \tag{2}
```

## Two bounds from regularity

Write $`G=2-3b`$, so $`P-L=G+2\delta-M`$. All neighbors of a maximum vertex have value at most $`P`$. Hence $`p(q\gt P)\le1-r`$. From the $`p`$-mean, accounting separately for the minimum, we get
```math
 r\le(1-r)M+rP-z(P-L).
```
Multiplying by $`T`$ and rearranging yields
```math
 C(G+2\delta-M)+Te(M-\delta/2)\le T\delta/2 . \tag{3}
```
Also the mass missed by $`Z`$ costs at least $`k`$ per unit. The minimum vertex itself has price $`T`$ and is missed completely if $`T\gt k`$. Therefore
```math
 G+\delta=1-L\ge k(1-r)+(T-k)z.
```
Equivalently $`T/2\le Te/2+V(G+\delta)-(V-1)C`$. Substituting into (3) gives
```math
 C(G+\delta-M)+Te P\le \delta V(G+\delta-C). \tag{4}
```

We have $`G\ge 2-y+3(1+\lambda)(1/2-u)`$. If $`\lambda\le1.2`$, use $`G\ge0.608`$ and $`T\le1.2\sqrt B\le0.6(1+B)`$ in (3). By (1) its consequence is
```math
 (a+\delta)(0.608+2\delta-M)+0.024(M-\delta/2)-0.3\delta(1+B)\le0 . \tag{5}
```
Here $`0.608+2\delta-M\gt0`$ by (2).

If $`\lambda\ge1.2`$, use $`G\ge0.6152`$ in (4). First increase $`V`$ to $`B`$, since $`G+\delta\gt C`$. Moving all terms left, the coefficient of $`C`$ is positive by $`G+2\delta-M\gt0`$. The coefficient of $`G`$ is also positive since $`C\ge a+\delta`$, $`\delta\lt a`$ and $`B\lt2`$. We get
```math
 (a+\delta)(0.6152+\delta-M)+0.024P-\delta B(0.6152-a)\le0. \tag{6}
```

Both are impossible. For the short exact check, multiply each left side by $`a`$ and use barycentric coordinates $`h,i,j`$ for $`(a,\delta)`$ in the triangle (2), in vertex order
```math
 ((1/3+0.024)/2,0.024),\quad(1/3-0.024,0.024),\quad(2/9,1/9).
```
Homogenize to degree three with $`h+i+j=1`$. The smallest of the ten ordinary monomial coefficients is $`84506/52734375`$ in (5) and $`53476/263671875`$ in (6), both positive. The [exact expansion](check_top_edge.py) reproduces the calculation. This proves the theorem.

## Consequences

Every triangle with sum $`3b`$ containing $`Z`$ has values $`L,P,M`$. If $`M\gt P`$, then $`\nu(A)\ge C`$, and at least $`C`$ of the $`\nu`$-mass belongs to each of the two classes $`q=M,P`$ at price at most $`k`$. Still assuming # An edge of maximum degree sum must meet the maximum class

**Partial result for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** Fix the [optimized constant](optimization.md) $`y`$. Suppose a counterexample exists. Use the [finite maximizing reduction](regularization.md) and combine all minimum-degree vertices as described below.

**Theorem.** In this maximizing weighted graph every edge attaining the largest endpoint degree sum has an endpoint of maximum degree. Every tight triangle containing the minimum vertex therefore has the same three degrees. This is a necessary condition on the reduced counterexample. It does not give the covering property in the [two-neighborhood theorem](two-neighborhoods.md).

## Reduction in finite dimension

Use the notation of [the regularity criterion](regularization.md). Degrees are normalized. The matrix $`W`$ is symmetric with entries in $`[0,1]`$, positive entries are edges, and triangle tests count repeated positions. Write $`D,l`$ for the largest and smallest degrees under the maximizing probability vector $`x`$. The mean is greater than $`1/2`$. With $`u=y/3`$, the criterion gives
```math
 Wp=r\mathbf1,\quad W\nu=q,\quad b=\nu^\top q,\quad
 \lambda=(1-\tau)/\tau\gt1,\quad
 d=Wx=\frac{\lambda r+q}{1+\lambda},
 \quad b=u-\lambda(r-u).
```
Here $`p`$ is a strictly positive probability vector and $`\nu`$ is the law of a uniform position of a random tight triangle. In particular $`r-1/2\gt (1/2-u)/\lambda`$. Set $`t_i=\nu_i/p_i`$. The multiplier signs give $`t_i t_j\le\lambda^2`$ on positive entries and the reverse on incomplete entries that can be opened, including fractional entries.

We give the finite details of the [minimum-block reduction](minimum-block.md). Any two rows share a positive neighbor by $`r\gt1/2`$. Thus the largest edge sum is at most $`y-l`$. Also $`D+2l\lt y`$ since otherwise all neighbors of a maximum vertex have degree $`l`$, and the mean is at most
```math
 Dl+(1-D)D\le (2+y)^2/24\lt1/2 .
```
Merge the minimum vertices, averaging incident entries with weights $`x`$ and using the two-coordinate average inside the merged block. This preserves all degrees. Triangles created with one minimum position are allowed by the largest edge bound, and those with at least two by $`D+2l\lt y`$. The smaller graph remains maximizing by padding with isolated zero-mass vertices.

Denote the single minimum vertex by $`Z`$. Apply the criterion anew. If the largest edge sum were strictly smaller than $`y-l`$, all openings incident to $`Z`$ would have strict triangle margins and $`t_Z`$ would be zero. Its entire row would have to be one, contrary to regularity. In fact we can allow all such openings even at equality. Both endpoints of every edge of sum $`y-l`$ already see $`Z`$, since they have a common neighbor and every such neighbor is minimum. A newly created triangle through $`Z`$ with a previously positive opposite edge thus has strict margin, and a newly opened opposite edge has the ordinary strict margin from the criterion. This justifies rerunning the finite multiplier argument with the extra openings. Use the resulting $`p,\nu,q`$ throughout.

As in the minimum-block argument,
```math
 T=t_Z=\max_i t_i\ge\lambda,\qquad k=\lambda^2/T,\qquad
 W_{Zi}=1\ (t_i\lt k),\quad W_{Zi}=0\ (t_i\gt k).
```
Indeed, if $`T\lt\lambda`$, the points with $`W_{Zi}\lt1`$ have $`t_i\gt\lambda`$ and form an independent set. Its $`p`$-mass is at least $`1-r`$ by the row at $`Z`$ and at most $`1-r`$ by independence. Hence all its members miss $`Z`$ completely but must see their entire complement including $`Z`$. And a vertex with $`t_i\gt T`$ could only see points of price below $`k`$, giving a row dominated by that of $`Z`$. Equality of the row integrals under $`p`$ would make it minimum too.

## What a top edge would have to miss

Use the $`q`$ scale, which preserves all degree comparisons. Set
```math
 M=\max q,\quad L=q_Z,\quad F=3b-L=1+\delta,\quad P=F-M,\quad
 e=2r-1,\quad z=p_Z,\quad C=\nu_Z=Tz .
```
Then $`F`$ is the maximum edge sum, $`L\lt P\le M`$ and $`C\le1/3`$ since a tight triangle cannot use two minimum positions. For a top edge $`ij`$, outside $`Z`$ a vertex sees at most one endpoint. Consequently $`\delta\ge Te`$. Indeed
```math
 \delta-Te=\sum_v (T-t_v)p_v(1-W_{iv}-W_{jv})\ge0.
```
Also $`\delta\gt0.024`$ by $`y\lt1.464`$ and $`T\ge\lambda`$.

Suppose neither endpoint has value $`M`$. Both exceed $`P`$. Thus $`P\lt M`$, the class $`A=\{q=M\}`$ is independent, and **every member of it misses both endpoints**. Put
```math
 a=M-1/3,\qquad \alpha=\nu(A),\qquad V=T/k=(T/\lambda)^2.
```
We have $`M\gt r`$ by $`p^\top q=r`$ and nonconstancy, and $`\alpha\ge a`$ by the [largest-value test](regularization.md#restrictions-on-the-largest-value). A maximum vertex can see two positions of a tight triangle only if the omitted position is maximum. Counting the two rows at $`ij`$ under the two measures gives
```math
 C\ge\alpha+\delta,\qquad z\ge p(A)+e . \tag{1}
```
A fraction at least $`3(C+\alpha)-1`$ of the tight triangles contain both $`Z`$ and a maximum position, by inclusion-exclusion. Their maximum positions have price at most $`k`$. Thus
```math
 C\ge Te+T p(A)\ge 0.024+\alpha+(V-1)(C+\alpha-1/3).
```
Since $`a\gt1/6`$, this rules out $`V\ge2`$. Using $`C\le1/3`$ now gives
```math
 1\le V\le B=(1/3-0.024)/a,\qquad
 0.024\le\delta\le\min(2a-1/3,1/3-a). \tag{2}
```

## Two bounds from regularity

Write $`G=2-3b`$, so $`P-L=G+2\delta-M`$. All neighbors of a maximum vertex have value at most $`P`$. Hence $`p(q\gt P)\le1-r`$. From the $`p`$-mean, accounting separately for the minimum, we get
```math
 r\le(1-r)M+rP-z(P-L).
```
Multiplying by $`T`$ and rearranging yields
```math
 C(G+2\delta-M)+Te(M-\delta/2)\le T\delta/2 . \tag{3}
```
Also the mass missed by $`Z`$ costs at least $`k`$ per unit. The minimum vertex itself has price $`T`$ and is missed completely if $`T\gt k`$. Therefore
```math
 G+\delta=1-L\ge k(1-r)+(T-k)z.
```
Equivalently $`T/2\le Te/2+V(G+\delta)-(V-1)C`$. Substituting into (3) gives
```math
 C(G+\delta-M)+Te P\le \delta V(G+\delta-C). \tag{4}
```

We have $`G\ge 2-y+3(1+\lambda)(1/2-u)`$. If $`\lambda\le1.2`$, use $`G\ge0.608`$ and $`T\le1.2\sqrt B\le0.6(1+B)`$ in (3). By (1) its consequence is
```math
 (a+\delta)(0.608+2\delta-M)+0.024(M-\delta/2)-0.3\delta(1+B)\le0 . \tag{5}
```
Here $`0.608+2\delta-M\gt0`$ by (2).

If $`\lambda\ge1.2`$, use $`G\ge0.6152`$ in (4). First increase $`V`$ to $`B`$, since $`G+\delta\gt C`$. Moving all terms left, the coefficient of $`C`$ is positive by $`G+2\delta-M\gt0`$. The coefficient of $`G`$ is also positive since $`C\ge a+\delta`$, $`\delta\lt a`$ and $`B\lt2`$. We get
```math
 (a+\delta)(0.6152+\delta-M)+0.024P-\delta B(0.6152-a)\le0. \tag{6}
```

Both are impossible. For the short exact check, multiply each left side by $`a`$ and use barycentric coordinates $`h,i,j`$ for $`(a,\delta)`$ in the triangle (2), in vertex order
```math
 ((1/3+0.024)/2,0.024),\quad(1/3-0.024,0.024),\quad(2/9,1/9).
```
Homogenize to degree three with $`h+i+j=1`$. The smallest of the ten ordinary monomial coefficients is $`84506/52734375`$ in (5) and $`53476/263671875`$ in (6), both positive. The [exact expansion](check_top_edge.py) reproduces the calculation. This proves the theorem.

## Consequences

Every triangle with sum $`3b`$ containing $`Z`$ has values $`L,P,M`$. If $`M\gt P`$, then $`\nu(A)\ge C`$, and at least $`C`$ of the $`\nu`$-mass belongs to each of the two classes $`q=M,P`$ at price at most $`k`$. M\gt P`$, if some maximum vertex misses # An edge of maximum degree sum must meet the maximum class

**Partial result for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** Fix the [optimized constant](optimization.md) $`y`$. Suppose a counterexample exists. Use the [finite maximizing reduction](regularization.md) and combine all minimum-degree vertices as described below.

**Theorem.** In this maximizing weighted graph every edge attaining the largest endpoint degree sum has an endpoint of maximum degree. Every tight triangle containing the minimum vertex therefore has the same three degrees. This is a necessary condition on the reduced counterexample. It does not give the covering property in the [two-neighborhood theorem](two-neighborhoods.md).

## Reduction in finite dimension

Use the notation of [the regularity criterion](regularization.md). Degrees are normalized. The matrix $`W`$ is symmetric with entries in $`[0,1]`$, positive entries are edges, and triangle tests count repeated positions. Write $`D,l`$ for the largest and smallest degrees under the maximizing probability vector $`x`$. The mean is greater than $`1/2`$. With $`u=y/3`$, the criterion gives
```math
 Wp=r\mathbf1,\quad W\nu=q,\quad b=\nu^\top q,\quad
 \lambda=(1-\tau)/\tau\gt1,\quad
 d=Wx=\frac{\lambda r+q}{1+\lambda},
 \quad b=u-\lambda(r-u).
```
Here $`p`$ is a strictly positive probability vector and $`\nu`$ is the law of a uniform position of a random tight triangle. In particular $`r-1/2\gt (1/2-u)/\lambda`$. Set $`t_i=\nu_i/p_i`$. The multiplier signs give $`t_i t_j\le\lambda^2`$ on positive entries and the reverse on incomplete entries that can be opened, including fractional entries.

We give the finite details of the [minimum-block reduction](minimum-block.md). Any two rows share a positive neighbor by $`r\gt1/2`$. Thus the largest edge sum is at most $`y-l`$. Also $`D+2l\lt y`$ since otherwise all neighbors of a maximum vertex have degree $`l`$, and the mean is at most
```math
 Dl+(1-D)D\le (2+y)^2/24\lt1/2 .
```
Merge the minimum vertices, averaging incident entries with weights $`x`$ and using the two-coordinate average inside the merged block. This preserves all degrees. Triangles created with one minimum position are allowed by the largest edge bound, and those with at least two by $`D+2l\lt y`$. The smaller graph remains maximizing by padding with isolated zero-mass vertices.

Denote the single minimum vertex by $`Z`$. Apply the criterion anew. If the largest edge sum were strictly smaller than $`y-l`$, all openings incident to $`Z`$ would have strict triangle margins and $`t_Z`$ would be zero. Its entire row would have to be one, contrary to regularity. In fact we can allow all such openings even at equality. Both endpoints of every edge of sum $`y-l`$ already see $`Z`$, since they have a common neighbor and every such neighbor is minimum. A newly created triangle through $`Z`$ with a previously positive opposite edge thus has strict margin, and a newly opened opposite edge has the ordinary strict margin from the criterion. This justifies rerunning the finite multiplier argument with the extra openings. Use the resulting $`p,\nu,q`$ throughout.

As in the minimum-block argument,
```math
 T=t_Z=\max_i t_i\ge\lambda,\qquad k=\lambda^2/T,\qquad
 W_{Zi}=1\ (t_i\lt k),\quad W_{Zi}=0\ (t_i\gt k).
```
Indeed, if $`T\lt\lambda`$, the points with $`W_{Zi}\lt1`$ have $`t_i\gt\lambda`$ and form an independent set. Its $`p`$-mass is at least $`1-r`$ by the row at $`Z`$ and at most $`1-r`$ by independence. Hence all its members miss $`Z`$ completely but must see their entire complement including $`Z`$. And a vertex with $`t_i\gt T`$ could only see points of price below $`k`$, giving a row dominated by that of $`Z`$. Equality of the row integrals under $`p`$ would make it minimum too.

## What a top edge would have to miss

Use the $`q`$ scale, which preserves all degree comparisons. Set
```math
 M=\max q,\quad L=q_Z,\quad F=3b-L=1+\delta,\quad P=F-M,\quad
 e=2r-1,\quad z=p_Z,\quad C=\nu_Z=Tz .
```
Then $`F`$ is the maximum edge sum, $`L\lt P\le M`$ and $`C\le1/3`$ since a tight triangle cannot use two minimum positions. For a top edge $`ij`$, outside $`Z`$ a vertex sees at most one endpoint. Consequently $`\delta\ge Te`$. Indeed
```math
 \delta-Te=\sum_v (T-t_v)p_v(1-W_{iv}-W_{jv})\ge0.
```
Also $`\delta\gt0.024`$ by $`y\lt1.464`$ and $`T\ge\lambda`$.

Suppose neither endpoint has value $`M`$. Both exceed $`P`$. Thus $`P\lt M`$, the class $`A=\{q=M\}`$ is independent, and **every member of it misses both endpoints**. Put
```math
 a=M-1/3,\qquad \alpha=\nu(A),\qquad V=T/k=(T/\lambda)^2.
```
We have $`M\gt r`$ by $`p^\top q=r`$ and nonconstancy, and $`\alpha\ge a`$ by the [largest-value test](regularization.md#restrictions-on-the-largest-value). A maximum vertex can see two positions of a tight triangle only if the omitted position is maximum. Counting the two rows at $`ij`$ under the two measures gives
```math
 C\ge\alpha+\delta,\qquad z\ge p(A)+e . \tag{1}
```
A fraction at least $`3(C+\alpha)-1`$ of the tight triangles contain both $`Z`$ and a maximum position, by inclusion-exclusion. Their maximum positions have price at most $`k`$. Thus
```math
 C\ge Te+T p(A)\ge 0.024+\alpha+(V-1)(C+\alpha-1/3).
```
Since $`a\gt1/6`$, this rules out $`V\ge2`$. Using $`C\le1/3`$ now gives
```math
 1\le V\le B=(1/3-0.024)/a,\qquad
 0.024\le\delta\le\min(2a-1/3,1/3-a). \tag{2}
```

## Two bounds from regularity

Write $`G=2-3b`$, so $`P-L=G+2\delta-M`$. All neighbors of a maximum vertex have value at most $`P`$. Hence $`p(q\gt P)\le1-r`$. From the $`p`$-mean, accounting separately for the minimum, we get
```math
 r\le(1-r)M+rP-z(P-L).
```
Multiplying by $`T`$ and rearranging yields
```math
 C(G+2\delta-M)+Te(M-\delta/2)\le T\delta/2 . \tag{3}
```
Also the mass missed by $`Z`$ costs at least $`k`$ per unit. The minimum vertex itself has price $`T`$ and is missed completely if $`T\gt k`$. Therefore
```math
 G+\delta=1-L\ge k(1-r)+(T-k)z.
```
Equivalently $`T/2\le Te/2+V(G+\delta)-(V-1)C`$. Substituting into (3) gives
```math
 C(G+\delta-M)+Te P\le \delta V(G+\delta-C). \tag{4}
```

We have $`G\ge 2-y+3(1+\lambda)(1/2-u)`$. If $`\lambda\le1.2`$, use $`G\ge0.608`$ and $`T\le1.2\sqrt B\le0.6(1+B)`$ in (3). By (1) its consequence is
```math
 (a+\delta)(0.608+2\delta-M)+0.024(M-\delta/2)-0.3\delta(1+B)\le0 . \tag{5}
```
Here $`0.608+2\delta-M\gt0`$ by (2).

If $`\lambda\ge1.2`$, use $`G\ge0.6152`$ in (4). First increase $`V`$ to $`B`$, since $`G+\delta\gt C`$. Moving all terms left, the coefficient of $`C`$ is positive by $`G+2\delta-M\gt0`$. The coefficient of $`G`$ is also positive since $`C\ge a+\delta`$, $`\delta\lt a`$ and $`B\lt2`$. We get
```math
 (a+\delta)(0.6152+\delta-M)+0.024P-\delta B(0.6152-a)\le0. \tag{6}
```

Both are impossible. For the short exact check, multiply each left side by $`a`$ and use barycentric coordinates $`h,i,j`$ for $`(a,\delta)`$ in the triangle (2), in vertex order
```math
 ((1/3+0.024)/2,0.024),\quad(1/3-0.024,0.024),\quad(2/9,1/9).
```
Homogenize to degree three with $`h+i+j=1`$. The smallest of the ten ordinary monomial coefficients is $`84506/52734375`$ in (5) and $`53476/263671875`$ in (6), both positive. The [exact expansion](check_top_edge.py) reproduces the calculation. This proves the theorem.

## Consequences

Every triangle with sum $`3b`$ containing $`Z`$ has values $`L,P,M`$. If $`M\gt P`$, then $`\nu(A)\ge C`$, and at least $`C`$ of the $`\nu`$-mass belongs to each of the two classes $`q=M,P`$ at price at most $`k`$. Z`$, it sees no vertex of value # An edge of maximum degree sum must meet the maximum class

**Partial result for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** Fix the [optimized constant](optimization.md) $`y`$. Suppose a counterexample exists. Use the [finite maximizing reduction](regularization.md) and combine all minimum-degree vertices as described below.

**Theorem.** In this maximizing weighted graph every edge attaining the largest endpoint degree sum has an endpoint of maximum degree. Every tight triangle containing the minimum vertex therefore has the same three degrees. This is a necessary condition on the reduced counterexample. It does not give the covering property in the [two-neighborhood theorem](two-neighborhoods.md).

## Reduction in finite dimension

Use the notation of [the regularity criterion](regularization.md). Degrees are normalized. The matrix $`W`$ is symmetric with entries in $`[0,1]`$, positive entries are edges, and triangle tests count repeated positions. Write $`D,l`$ for the largest and smallest degrees under the maximizing probability vector $`x`$. The mean is greater than $`1/2`$. With $`u=y/3`$, the criterion gives
```math
 Wp=r\mathbf1,\quad W\nu=q,\quad b=\nu^\top q,\quad
 \lambda=(1-\tau)/\tau\gt1,\quad
 d=Wx=\frac{\lambda r+q}{1+\lambda},
 \quad b=u-\lambda(r-u).
```
Here $`p`$ is a strictly positive probability vector and $`\nu`$ is the law of a uniform position of a random tight triangle. In particular $`r-1/2\gt (1/2-u)/\lambda`$. Set $`t_i=\nu_i/p_i`$. The multiplier signs give $`t_i t_j\le\lambda^2`$ on positive entries and the reverse on incomplete entries that can be opened, including fractional entries.

We give the finite details of the [minimum-block reduction](minimum-block.md). Any two rows share a positive neighbor by $`r\gt1/2`$. Thus the largest edge sum is at most $`y-l`$. Also $`D+2l\lt y`$ since otherwise all neighbors of a maximum vertex have degree $`l`$, and the mean is at most
```math
 Dl+(1-D)D\le (2+y)^2/24\lt1/2 .
```
Merge the minimum vertices, averaging incident entries with weights $`x`$ and using the two-coordinate average inside the merged block. This preserves all degrees. Triangles created with one minimum position are allowed by the largest edge bound, and those with at least two by $`D+2l\lt y`$. The smaller graph remains maximizing by padding with isolated zero-mass vertices.

Denote the single minimum vertex by $`Z`$. Apply the criterion anew. If the largest edge sum were strictly smaller than $`y-l`$, all openings incident to $`Z`$ would have strict triangle margins and $`t_Z`$ would be zero. Its entire row would have to be one, contrary to regularity. In fact we can allow all such openings even at equality. Both endpoints of every edge of sum $`y-l`$ already see $`Z`$, since they have a common neighbor and every such neighbor is minimum. A newly created triangle through $`Z`$ with a previously positive opposite edge thus has strict margin, and a newly opened opposite edge has the ordinary strict margin from the criterion. This justifies rerunning the finite multiplier argument with the extra openings. Use the resulting $`p,\nu,q`$ throughout.

As in the minimum-block argument,
```math
 T=t_Z=\max_i t_i\ge\lambda,\qquad k=\lambda^2/T,\qquad
 W_{Zi}=1\ (t_i\lt k),\quad W_{Zi}=0\ (t_i\gt k).
```
Indeed, if $`T\lt\lambda`$, the points with $`W_{Zi}\lt1`$ have $`t_i\gt\lambda`$ and form an independent set. Its $`p`$-mass is at least $`1-r`$ by the row at $`Z`$ and at most $`1-r`$ by independence. Hence all its members miss $`Z`$ completely but must see their entire complement including $`Z`$. And a vertex with $`t_i\gt T`$ could only see points of price below $`k`$, giving a row dominated by that of $`Z`$. Equality of the row integrals under $`p`$ would make it minimum too.

## What a top edge would have to miss

Use the $`q`$ scale, which preserves all degree comparisons. Set
```math
 M=\max q,\quad L=q_Z,\quad F=3b-L=1+\delta,\quad P=F-M,\quad
 e=2r-1,\quad z=p_Z,\quad C=\nu_Z=Tz .
```
Then $`F`$ is the maximum edge sum, $`L\lt P\le M`$ and $`C\le1/3`$ since a tight triangle cannot use two minimum positions. For a top edge $`ij`$, outside $`Z`$ a vertex sees at most one endpoint. Consequently $`\delta\ge Te`$. Indeed
```math
 \delta-Te=\sum_v (T-t_v)p_v(1-W_{iv}-W_{jv})\ge0.
```
Also $`\delta\gt0.024`$ by $`y\lt1.464`$ and $`T\ge\lambda`$.

Suppose neither endpoint has value $`M`$. Both exceed $`P`$. Thus $`P\lt M`$, the class $`A=\{q=M\}`$ is independent, and **every member of it misses both endpoints**. Put
```math
 a=M-1/3,\qquad \alpha=\nu(A),\qquad V=T/k=(T/\lambda)^2.
```
We have $`M\gt r`$ by $`p^\top q=r`$ and nonconstancy, and $`\alpha\ge a`$ by the [largest-value test](regularization.md#restrictions-on-the-largest-value). A maximum vertex can see two positions of a tight triangle only if the omitted position is maximum. Counting the two rows at $`ij`$ under the two measures gives
```math
 C\ge\alpha+\delta,\qquad z\ge p(A)+e . \tag{1}
```
A fraction at least $`3(C+\alpha)-1`$ of the tight triangles contain both $`Z`$ and a maximum position, by inclusion-exclusion. Their maximum positions have price at most $`k`$. Thus
```math
 C\ge Te+T p(A)\ge 0.024+\alpha+(V-1)(C+\alpha-1/3).
```
Since $`a\gt1/6`$, this rules out $`V\ge2`$. Using $`C\le1/3`$ now gives
```math
 1\le V\le B=(1/3-0.024)/a,\qquad
 0.024\le\delta\le\min(2a-1/3,1/3-a). \tag{2}
```

## Two bounds from regularity

Write $`G=2-3b`$, so $`P-L=G+2\delta-M`$. All neighbors of a maximum vertex have value at most $`P`$. Hence $`p(q\gt P)\le1-r`$. From the $`p`$-mean, accounting separately for the minimum, we get
```math
 r\le(1-r)M+rP-z(P-L).
```
Multiplying by $`T`$ and rearranging yields
```math
 C(G+2\delta-M)+Te(M-\delta/2)\le T\delta/2 . \tag{3}
```
Also the mass missed by $`Z`$ costs at least $`k`$ per unit. The minimum vertex itself has price $`T`$ and is missed completely if $`T\gt k`$. Therefore
```math
 G+\delta=1-L\ge k(1-r)+(T-k)z.
```
Equivalently $`T/2\le Te/2+V(G+\delta)-(V-1)C`$. Substituting into (3) gives
```math
 C(G+\delta-M)+Te P\le \delta V(G+\delta-C). \tag{4}
```

We have $`G\ge 2-y+3(1+\lambda)(1/2-u)`$. If $`\lambda\le1.2`$, use $`G\ge0.608`$ and $`T\le1.2\sqrt B\le0.6(1+B)`$ in (3). By (1) its consequence is
```math
 (a+\delta)(0.608+2\delta-M)+0.024(M-\delta/2)-0.3\delta(1+B)\le0 . \tag{5}
```
Here $`0.608+2\delta-M\gt0`$ by (2).

If $`\lambda\ge1.2`$, use $`G\ge0.6152`$ in (4). First increase $`V`$ to $`B`$, since $`G+\delta\gt C`$. Moving all terms left, the coefficient of $`C`$ is positive by $`G+2\delta-M\gt0`$. The coefficient of $`G`$ is also positive since $`C\ge a+\delta`$, $`\delta\lt a`$ and $`B\lt2`$. We get
```math
 (a+\delta)(0.6152+\delta-M)+0.024P-\delta B(0.6152-a)\le0. \tag{6}
```

Both are impossible. For the short exact check, multiply each left side by $`a`$ and use barycentric coordinates $`h,i,j`$ for $`(a,\delta)`$ in the triangle (2), in vertex order
```math
 ((1/3+0.024)/2,0.024),\quad(1/3-0.024,0.024),\quad(2/9,1/9).
```
Homogenize to degree three with $`h+i+j=1`$. The smallest of the ten ordinary monomial coefficients is $`84506/52734375`$ in (5) and $`53476/263671875`$ in (6), both positive. The [exact expansion](check_top_edge.py) reproduces the calculation. This proves the theorem.

## Consequences

Every triangle with sum $`3b`$ containing $`Z`$ has values $`L,P,M`$. If $`M\gt P`$, then $`\nu(A)\ge C`$, and at least $`C`$ of the $`\nu`$-mass belongs to each of the two classes $`q=M,P`$ at price at most $`k`$. P`$ since that would be a top edge. It then sees **zero** positions on each tight triangle meeting # An edge of maximum degree sum must meet the maximum class

**Partial result for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** Fix the [optimized constant](optimization.md) $`y`$. Suppose a counterexample exists. Use the [finite maximizing reduction](regularization.md) and combine all minimum-degree vertices as described below.

**Theorem.** In this maximizing weighted graph every edge attaining the largest endpoint degree sum has an endpoint of maximum degree. Every tight triangle containing the minimum vertex therefore has the same three degrees. This is a necessary condition on the reduced counterexample. It does not give the covering property in the [two-neighborhood theorem](two-neighborhoods.md).

## Reduction in finite dimension

Use the notation of [the regularity criterion](regularization.md). Degrees are normalized. The matrix $`W`$ is symmetric with entries in $`[0,1]`$, positive entries are edges, and triangle tests count repeated positions. Write $`D,l`$ for the largest and smallest degrees under the maximizing probability vector $`x`$. The mean is greater than $`1/2`$. With $`u=y/3`$, the criterion gives
```math
 Wp=r\mathbf1,\quad W\nu=q,\quad b=\nu^\top q,\quad
 \lambda=(1-\tau)/\tau\gt1,\quad
 d=Wx=\frac{\lambda r+q}{1+\lambda},
 \quad b=u-\lambda(r-u).
```
Here $`p`$ is a strictly positive probability vector and $`\nu`$ is the law of a uniform position of a random tight triangle. In particular $`r-1/2\gt (1/2-u)/\lambda`$. Set $`t_i=\nu_i/p_i`$. The multiplier signs give $`t_i t_j\le\lambda^2`$ on positive entries and the reverse on incomplete entries that can be opened, including fractional entries.

We give the finite details of the [minimum-block reduction](minimum-block.md). Any two rows share a positive neighbor by $`r\gt1/2`$. Thus the largest edge sum is at most $`y-l`$. Also $`D+2l\lt y`$ since otherwise all neighbors of a maximum vertex have degree $`l`$, and the mean is at most
```math
 Dl+(1-D)D\le (2+y)^2/24\lt1/2 .
```
Merge the minimum vertices, averaging incident entries with weights $`x`$ and using the two-coordinate average inside the merged block. This preserves all degrees. Triangles created with one minimum position are allowed by the largest edge bound, and those with at least two by $`D+2l\lt y`$. The smaller graph remains maximizing by padding with isolated zero-mass vertices.

Denote the single minimum vertex by $`Z`$. Apply the criterion anew. If the largest edge sum were strictly smaller than $`y-l`$, all openings incident to $`Z`$ would have strict triangle margins and $`t_Z`$ would be zero. Its entire row would have to be one, contrary to regularity. In fact we can allow all such openings even at equality. Both endpoints of every edge of sum $`y-l`$ already see $`Z`$, since they have a common neighbor and every such neighbor is minimum. A newly created triangle through $`Z`$ with a previously positive opposite edge thus has strict margin, and a newly opened opposite edge has the ordinary strict margin from the criterion. This justifies rerunning the finite multiplier argument with the extra openings. Use the resulting $`p,\nu,q`$ throughout.

As in the minimum-block argument,
```math
 T=t_Z=\max_i t_i\ge\lambda,\qquad k=\lambda^2/T,\qquad
 W_{Zi}=1\ (t_i\lt k),\quad W_{Zi}=0\ (t_i\gt k).
```
Indeed, if $`T\lt\lambda`$, the points with $`W_{Zi}\lt1`$ have $`t_i\gt\lambda`$ and form an independent set. Its $`p`$-mass is at least $`1-r`$ by the row at $`Z`$ and at most $`1-r`$ by independence. Hence all its members miss $`Z`$ completely but must see their entire complement including $`Z`$. And a vertex with $`t_i\gt T`$ could only see points of price below $`k`$, giving a row dominated by that of $`Z`$. Equality of the row integrals under $`p`$ would make it minimum too.

## What a top edge would have to miss

Use the $`q`$ scale, which preserves all degree comparisons. Set
```math
 M=\max q,\quad L=q_Z,\quad F=3b-L=1+\delta,\quad P=F-M,\quad
 e=2r-1,\quad z=p_Z,\quad C=\nu_Z=Tz .
```
Then $`F`$ is the maximum edge sum, $`L\lt P\le M`$ and $`C\le1/3`$ since a tight triangle cannot use two minimum positions. For a top edge $`ij`$, outside $`Z`$ a vertex sees at most one endpoint. Consequently $`\delta\ge Te`$. Indeed
```math
 \delta-Te=\sum_v (T-t_v)p_v(1-W_{iv}-W_{jv})\ge0.
```
Also $`\delta\gt0.024`$ by $`y\lt1.464`$ and $`T\ge\lambda`$.

Suppose neither endpoint has value $`M`$. Both exceed $`P`$. Thus $`P\lt M`$, the class $`A=\{q=M\}`$ is independent, and **every member of it misses both endpoints**. Put
```math
 a=M-1/3,\qquad \alpha=\nu(A),\qquad V=T/k=(T/\lambda)^2.
```
We have $`M\gt r`$ by $`p^\top q=r`$ and nonconstancy, and $`\alpha\ge a`$ by the [largest-value test](regularization.md#restrictions-on-the-largest-value). A maximum vertex can see two positions of a tight triangle only if the omitted position is maximum. Counting the two rows at $`ij`$ under the two measures gives
```math
 C\ge\alpha+\delta,\qquad z\ge p(A)+e . \tag{1}
```
A fraction at least $`3(C+\alpha)-1`$ of the tight triangles contain both $`Z`$ and a maximum position, by inclusion-exclusion. Their maximum positions have price at most $`k`$. Thus
```math
 C\ge Te+T p(A)\ge 0.024+\alpha+(V-1)(C+\alpha-1/3).
```
Since $`a\gt1/6`$, this rules out $`V\ge2`$. Using $`C\le1/3`$ now gives
```math
 1\le V\le B=(1/3-0.024)/a,\qquad
 0.024\le\delta\le\min(2a-1/3,1/3-a). \tag{2}
```

## Two bounds from regularity

Write $`G=2-3b`$, so $`P-L=G+2\delta-M`$. All neighbors of a maximum vertex have value at most $`P`$. Hence $`p(q\gt P)\le1-r`$. From the $`p`$-mean, accounting separately for the minimum, we get
```math
 r\le(1-r)M+rP-z(P-L).
```
Multiplying by $`T`$ and rearranging yields
```math
 C(G+2\delta-M)+Te(M-\delta/2)\le T\delta/2 . \tag{3}
```
Also the mass missed by $`Z`$ costs at least $`k`$ per unit. The minimum vertex itself has price $`T`$ and is missed completely if $`T\gt k`$. Therefore
```math
 G+\delta=1-L\ge k(1-r)+(T-k)z.
```
Equivalently $`T/2\le Te/2+V(G+\delta)-(V-1)C`$. Substituting into (3) gives
```math
 C(G+\delta-M)+Te P\le \delta V(G+\delta-C). \tag{4}
```

We have $`G\ge 2-y+3(1+\lambda)(1/2-u)`$. If $`\lambda\le1.2`$, use $`G\ge0.608`$ and $`T\le1.2\sqrt B\le0.6(1+B)`$ in (3). By (1) its consequence is
```math
 (a+\delta)(0.608+2\delta-M)+0.024(M-\delta/2)-0.3\delta(1+B)\le0 . \tag{5}
```
Here $`0.608+2\delta-M\gt0`$ by (2).

If $`\lambda\ge1.2`$, use $`G\ge0.6152`$ in (4). First increase $`V`$ to $`B`$, since $`G+\delta\gt C`$. Moving all terms left, the coefficient of $`C`$ is positive by $`G+2\delta-M\gt0`$. The coefficient of $`G`$ is also positive since $`C\ge a+\delta`$, $`\delta\lt a`$ and $`B\lt2`$. We get
```math
 (a+\delta)(0.6152+\delta-M)+0.024P-\delta B(0.6152-a)\le0. \tag{6}
```

Both are impossible. For the short exact check, multiply each left side by $`a`$ and use barycentric coordinates $`h,i,j`$ for $`(a,\delta)`$ in the triangle (2), in vertex order
```math
 ((1/3+0.024)/2,0.024),\quad(1/3-0.024,0.024),\quad(2/9,1/9).
```
Homogenize to degree three with $`h+i+j=1`$. The smallest of the ten ordinary monomial coefficients is $`84506/52734375`$ in (5) and $`53476/263671875`$ in (6), both positive. The [exact expansion](check_top_edge.py) reproduces the calculation. This proves the theorem.

## Consequences

Every triangle with sum $`3b`$ containing $`Z`$ has values $`L,P,M`$. If $`M\gt P`$, then $`\nu(A)\ge C`$, and at least $`C`$ of the $`\nu`$-mass belongs to each of the two classes $`q=M,P`$ at price at most $`k`$. Z`$. The largest-value test strengthens to # An edge of maximum degree sum must meet the maximum class

**Partial result for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** Fix the [optimized constant](optimization.md) $`y`$. Suppose a counterexample exists. Use the [finite maximizing reduction](regularization.md) and combine all minimum-degree vertices as described below.

**Theorem.** In this maximizing weighted graph every edge attaining the largest endpoint degree sum has an endpoint of maximum degree. Every tight triangle containing the minimum vertex therefore has the same three degrees. This is a necessary condition on the reduced counterexample. It does not give the covering property in the [two-neighborhood theorem](two-neighborhoods.md).

## Reduction in finite dimension

Use the notation of [the regularity criterion](regularization.md). Degrees are normalized. The matrix $`W`$ is symmetric with entries in $`[0,1]`$, positive entries are edges, and triangle tests count repeated positions. Write $`D,l`$ for the largest and smallest degrees under the maximizing probability vector $`x`$. The mean is greater than $`1/2`$. With $`u=y/3`$, the criterion gives
```math
 Wp=r\mathbf1,\quad W\nu=q,\quad b=\nu^\top q,\quad
 \lambda=(1-\tau)/\tau\gt1,\quad
 d=Wx=\frac{\lambda r+q}{1+\lambda},
 \quad b=u-\lambda(r-u).
```
Here $`p`$ is a strictly positive probability vector and $`\nu`$ is the law of a uniform position of a random tight triangle. In particular $`r-1/2\gt (1/2-u)/\lambda`$. Set $`t_i=\nu_i/p_i`$. The multiplier signs give $`t_i t_j\le\lambda^2`$ on positive entries and the reverse on incomplete entries that can be opened, including fractional entries.

We give the finite details of the [minimum-block reduction](minimum-block.md). Any two rows share a positive neighbor by $`r\gt1/2`$. Thus the largest edge sum is at most $`y-l`$. Also $`D+2l\lt y`$ since otherwise all neighbors of a maximum vertex have degree $`l`$, and the mean is at most
```math
 Dl+(1-D)D\le (2+y)^2/24\lt1/2 .
```
Merge the minimum vertices, averaging incident entries with weights $`x`$ and using the two-coordinate average inside the merged block. This preserves all degrees. Triangles created with one minimum position are allowed by the largest edge bound, and those with at least two by $`D+2l\lt y`$. The smaller graph remains maximizing by padding with isolated zero-mass vertices.

Denote the single minimum vertex by $`Z`$. Apply the criterion anew. If the largest edge sum were strictly smaller than $`y-l`$, all openings incident to $`Z`$ would have strict triangle margins and $`t_Z`$ would be zero. Its entire row would have to be one, contrary to regularity. In fact we can allow all such openings even at equality. Both endpoints of every edge of sum $`y-l`$ already see $`Z`$, since they have a common neighbor and every such neighbor is minimum. A newly created triangle through $`Z`$ with a previously positive opposite edge thus has strict margin, and a newly opened opposite edge has the ordinary strict margin from the criterion. This justifies rerunning the finite multiplier argument with the extra openings. Use the resulting $`p,\nu,q`$ throughout.

As in the minimum-block argument,
```math
 T=t_Z=\max_i t_i\ge\lambda,\qquad k=\lambda^2/T,\qquad
 W_{Zi}=1\ (t_i\lt k),\quad W_{Zi}=0\ (t_i\gt k).
```
Indeed, if $`T\lt\lambda`$, the points with $`W_{Zi}\lt1`$ have $`t_i\gt\lambda`$ and form an independent set. Its $`p`$-mass is at least $`1-r`$ by the row at $`Z`$ and at most $`1-r`$ by independence. Hence all its members miss $`Z`$ completely but must see their entire complement including $`Z`$. And a vertex with $`t_i\gt T`$ could only see points of price below $`k`$, giving a row dominated by that of $`Z`$. Equality of the row integrals under $`p`$ would make it minimum too.

## What a top edge would have to miss

Use the $`q`$ scale, which preserves all degree comparisons. Set
```math
 M=\max q,\quad L=q_Z,\quad F=3b-L=1+\delta,\quad P=F-M,\quad
 e=2r-1,\quad z=p_Z,\quad C=\nu_Z=Tz .
```
Then $`F`$ is the maximum edge sum, $`L\lt P\le M`$ and $`C\le1/3`$ since a tight triangle cannot use two minimum positions. For a top edge $`ij`$, outside $`Z`$ a vertex sees at most one endpoint. Consequently $`\delta\ge Te`$. Indeed
```math
 \delta-Te=\sum_v (T-t_v)p_v(1-W_{iv}-W_{jv})\ge0.
```
Also $`\delta\gt0.024`$ by $`y\lt1.464`$ and $`T\ge\lambda`$.

Suppose neither endpoint has value $`M`$. Both exceed $`P`$. Thus $`P\lt M`$, the class $`A=\{q=M\}`$ is independent, and **every member of it misses both endpoints**. Put
```math
 a=M-1/3,\qquad \alpha=\nu(A),\qquad V=T/k=(T/\lambda)^2.
```
We have $`M\gt r`$ by $`p^\top q=r`$ and nonconstancy, and $`\alpha\ge a`$ by the [largest-value test](regularization.md#restrictions-on-the-largest-value). A maximum vertex can see two positions of a tight triangle only if the omitted position is maximum. Counting the two rows at $`ij`$ under the two measures gives
```math
 C\ge\alpha+\delta,\qquad z\ge p(A)+e . \tag{1}
```
A fraction at least $`3(C+\alpha)-1`$ of the tight triangles contain both $`Z`$ and a maximum position, by inclusion-exclusion. Their maximum positions have price at most $`k`$. Thus
```math
 C\ge Te+T p(A)\ge 0.024+\alpha+(V-1)(C+\alpha-1/3).
```
Since $`a\gt1/6`$, this rules out $`V\ge2`$. Using $`C\le1/3`$ now gives
```math
 1\le V\le B=(1/3-0.024)/a,\qquad
 0.024\le\delta\le\min(2a-1/3,1/3-a). \tag{2}
```

## Two bounds from regularity

Write $`G=2-3b`$, so $`P-L=G+2\delta-M`$. All neighbors of a maximum vertex have value at most $`P`$. Hence $`p(q\gt P)\le1-r`$. From the $`p`$-mean, accounting separately for the minimum, we get
```math
 r\le(1-r)M+rP-z(P-L).
```
Multiplying by $`T`$ and rearranging yields
```math
 C(G+2\delta-M)+Te(M-\delta/2)\le T\delta/2 . \tag{3}
```
Also the mass missed by $`Z`$ costs at least $`k`$ per unit. The minimum vertex itself has price $`T`$ and is missed completely if $`T\gt k`$. Therefore
```math
 G+\delta=1-L\ge k(1-r)+(T-k)z.
```
Equivalently $`T/2\le Te/2+V(G+\delta)-(V-1)C`$. Substituting into (3) gives
```math
 C(G+\delta-M)+Te P\le \delta V(G+\delta-C). \tag{4}
```

We have $`G\ge 2-y+3(1+\lambda)(1/2-u)`$. If $`\lambda\le1.2`$, use $`G\ge0.608`$ and $`T\le1.2\sqrt B\le0.6(1+B)`$ in (3). By (1) its consequence is
```math
 (a+\delta)(0.608+2\delta-M)+0.024(M-\delta/2)-0.3\delta(1+B)\le0 . \tag{5}
```
Here $`0.608+2\delta-M\gt0`$ by (2).

If $`\lambda\ge1.2`$, use $`G\ge0.6152`$ in (4). First increase $`V`$ to $`B`$, since $`G+\delta\gt C`$. Moving all terms left, the coefficient of $`C`$ is positive by $`G+2\delta-M\gt0`$. The coefficient of $`G`$ is also positive since $`C\ge a+\delta`$, $`\delta\lt a`$ and $`B\lt2`$. We get
```math
 (a+\delta)(0.6152+\delta-M)+0.024P-\delta B(0.6152-a)\le0. \tag{6}
```

Both are impossible. For the short exact check, multiply each left side by $`a`$ and use barycentric coordinates $`h,i,j`$ for $`(a,\delta)`$ in the triangle (2), in vertex order
```math
 ((1/3+0.024)/2,0.024),\quad(1/3-0.024,0.024),\quad(2/9,1/9).
```
Homogenize to degree three with $`h+i+j=1`$. The smallest of the ten ordinary monomial coefficients is $`84506/52734375`$ in (5) and $`53476/263671875`$ in (6), both positive. The [exact expansion](check_top_edge.py) reproduces the calculation. This proves the theorem.

## Consequences

Every triangle with sum $`3b`$ containing $`Z`$ has values $`L,P,M`$. If $`M\gt P`$, then $`\nu(A)\ge C`$, and at least $`C`$ of the $`\nu`$-mass belongs to each of the two classes $`q=M,P`$ at price at most $`k`$. M\le1/3+\alpha-2C`$. In particular, when # An edge of maximum degree sum must meet the maximum class

**Partial result for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** Fix the [optimized constant](optimization.md) $`y`$. Suppose a counterexample exists. Use the [finite maximizing reduction](regularization.md) and combine all minimum-degree vertices as described below.

**Theorem.** In this maximizing weighted graph every edge attaining the largest endpoint degree sum has an endpoint of maximum degree. Every tight triangle containing the minimum vertex therefore has the same three degrees. This is a necessary condition on the reduced counterexample. It does not give the covering property in the [two-neighborhood theorem](two-neighborhoods.md).

## Reduction in finite dimension

Use the notation of [the regularity criterion](regularization.md). Degrees are normalized. The matrix $`W`$ is symmetric with entries in $`[0,1]`$, positive entries are edges, and triangle tests count repeated positions. Write $`D,l`$ for the largest and smallest degrees under the maximizing probability vector $`x`$. The mean is greater than $`1/2`$. With $`u=y/3`$, the criterion gives
```math
 Wp=r\mathbf1,\quad W\nu=q,\quad b=\nu^\top q,\quad
 \lambda=(1-\tau)/\tau\gt1,\quad
 d=Wx=\frac{\lambda r+q}{1+\lambda},
 \quad b=u-\lambda(r-u).
```
Here $`p`$ is a strictly positive probability vector and $`\nu`$ is the law of a uniform position of a random tight triangle. In particular $`r-1/2\gt (1/2-u)/\lambda`$. Set $`t_i=\nu_i/p_i`$. The multiplier signs give $`t_i t_j\le\lambda^2`$ on positive entries and the reverse on incomplete entries that can be opened, including fractional entries.

We give the finite details of the [minimum-block reduction](minimum-block.md). Any two rows share a positive neighbor by $`r\gt1/2`$. Thus the largest edge sum is at most $`y-l`$. Also $`D+2l\lt y`$ since otherwise all neighbors of a maximum vertex have degree $`l`$, and the mean is at most
```math
 Dl+(1-D)D\le (2+y)^2/24\lt1/2 .
```
Merge the minimum vertices, averaging incident entries with weights $`x`$ and using the two-coordinate average inside the merged block. This preserves all degrees. Triangles created with one minimum position are allowed by the largest edge bound, and those with at least two by $`D+2l\lt y`$. The smaller graph remains maximizing by padding with isolated zero-mass vertices.

Denote the single minimum vertex by $`Z`$. Apply the criterion anew. If the largest edge sum were strictly smaller than $`y-l`$, all openings incident to $`Z`$ would have strict triangle margins and $`t_Z`$ would be zero. Its entire row would have to be one, contrary to regularity. In fact we can allow all such openings even at equality. Both endpoints of every edge of sum $`y-l`$ already see $`Z`$, since they have a common neighbor and every such neighbor is minimum. A newly created triangle through $`Z`$ with a previously positive opposite edge thus has strict margin, and a newly opened opposite edge has the ordinary strict margin from the criterion. This justifies rerunning the finite multiplier argument with the extra openings. Use the resulting $`p,\nu,q`$ throughout.

As in the minimum-block argument,
```math
 T=t_Z=\max_i t_i\ge\lambda,\qquad k=\lambda^2/T,\qquad
 W_{Zi}=1\ (t_i\lt k),\quad W_{Zi}=0\ (t_i\gt k).
```
Indeed, if $`T\lt\lambda`$, the points with $`W_{Zi}\lt1`$ have $`t_i\gt\lambda`$ and form an independent set. Its $`p`$-mass is at least $`1-r`$ by the row at $`Z`$ and at most $`1-r`$ by independence. Hence all its members miss $`Z`$ completely but must see their entire complement including $`Z`$. And a vertex with $`t_i\gt T`$ could only see points of price below $`k`$, giving a row dominated by that of $`Z`$. Equality of the row integrals under $`p`$ would make it minimum too.

## What a top edge would have to miss

Use the $`q`$ scale, which preserves all degree comparisons. Set
```math
 M=\max q,\quad L=q_Z,\quad F=3b-L=1+\delta,\quad P=F-M,\quad
 e=2r-1,\quad z=p_Z,\quad C=\nu_Z=Tz .
```
Then $`F`$ is the maximum edge sum, $`L\lt P\le M`$ and $`C\le1/3`$ since a tight triangle cannot use two minimum positions. For a top edge $`ij`$, outside $`Z`$ a vertex sees at most one endpoint. Consequently $`\delta\ge Te`$. Indeed
```math
 \delta-Te=\sum_v (T-t_v)p_v(1-W_{iv}-W_{jv})\ge0.
```
Also $`\delta\gt0.024`$ by $`y\lt1.464`$ and $`T\ge\lambda`$.

Suppose neither endpoint has value $`M`$. Both exceed $`P`$. Thus $`P\lt M`$, the class $`A=\{q=M\}`$ is independent, and **every member of it misses both endpoints**. Put
```math
 a=M-1/3,\qquad \alpha=\nu(A),\qquad V=T/k=(T/\lambda)^2.
```
We have $`M\gt r`$ by $`p^\top q=r`$ and nonconstancy, and $`\alpha\ge a`$ by the [largest-value test](regularization.md#restrictions-on-the-largest-value). A maximum vertex can see two positions of a tight triangle only if the omitted position is maximum. Counting the two rows at $`ij`$ under the two measures gives
```math
 C\ge\alpha+\delta,\qquad z\ge p(A)+e . \tag{1}
```
A fraction at least $`3(C+\alpha)-1`$ of the tight triangles contain both $`Z`$ and a maximum position, by inclusion-exclusion. Their maximum positions have price at most $`k`$. Thus
```math
 C\ge Te+T p(A)\ge 0.024+\alpha+(V-1)(C+\alpha-1/3).
```
Since $`a\gt1/6`$, this rules out $`V\ge2`$. Using $`C\le1/3`$ now gives
```math
 1\le V\le B=(1/3-0.024)/a,\qquad
 0.024\le\delta\le\min(2a-1/3,1/3-a). \tag{2}
```

## Two bounds from regularity

Write $`G=2-3b`$, so $`P-L=G+2\delta-M`$. All neighbors of a maximum vertex have value at most $`P`$. Hence $`p(q\gt P)\le1-r`$. From the $`p`$-mean, accounting separately for the minimum, we get
```math
 r\le(1-r)M+rP-z(P-L).
```
Multiplying by $`T`$ and rearranging yields
```math
 C(G+2\delta-M)+Te(M-\delta/2)\le T\delta/2 . \tag{3}
```
Also the mass missed by $`Z`$ costs at least $`k`$ per unit. The minimum vertex itself has price $`T`$ and is missed completely if $`T\gt k`$. Therefore
```math
 G+\delta=1-L\ge k(1-r)+(T-k)z.
```
Equivalently $`T/2\le Te/2+V(G+\delta)-(V-1)C`$. Substituting into (3) gives
```math
 C(G+\delta-M)+Te P\le \delta V(G+\delta-C). \tag{4}
```

We have $`G\ge 2-y+3(1+\lambda)(1/2-u)`$. If $`\lambda\le1.2`$, use $`G\ge0.608`$ and $`T\le1.2\sqrt B\le0.6(1+B)`$ in (3). By (1) its consequence is
```math
 (a+\delta)(0.608+2\delta-M)+0.024(M-\delta/2)-0.3\delta(1+B)\le0 . \tag{5}
```
Here $`0.608+2\delta-M\gt0`$ by (2).

If $`\lambda\ge1.2`$, use $`G\ge0.6152`$ in (4). First increase $`V`$ to $`B`$, since $`G+\delta\gt C`$. Moving all terms left, the coefficient of $`C`$ is positive by $`G+2\delta-M\gt0`$. The coefficient of $`G`$ is also positive since $`C\ge a+\delta`$, $`\delta\lt a`$ and $`B\lt2`$. We get
```math
 (a+\delta)(0.6152+\delta-M)+0.024P-\delta B(0.6152-a)\le0. \tag{6}
```

Both are impossible. For the short exact check, multiply each left side by $`a`$ and use barycentric coordinates $`h,i,j`$ for $`(a,\delta)`$ in the triangle (2), in vertex order
```math
 ((1/3+0.024)/2,0.024),\quad(1/3-0.024,0.024),\quad(2/9,1/9).
```
Homogenize to degree three with $`h+i+j=1`$. The smallest of the ten ordinary monomial coefficients is $`84506/52734375`$ in (5) and $`53476/263671875`$ in (6), both positive. The [exact expansion](check_top_edge.py) reproduces the calculation. This proves the theorem.

## Consequences

Every triangle with sum $`3b`$ containing $`Z`$ has values $`L,P,M`$. If $`M\gt P`$, then $`\nu(A)\ge C`$, and at least $`C`$ of the $`\nu`$-mass belongs to each of the two classes $`q=M,P`$ at price at most $`k`$. 2C\gt2/3-M`$, every maximum vertex sees $`Z`$ and $`p(A)\ge\alpha/k`$.

This is a structural reduction, with no independent review or Lean verification. The case where the top edges meet the maximum class but leave other vertices uncovered remains open here.
