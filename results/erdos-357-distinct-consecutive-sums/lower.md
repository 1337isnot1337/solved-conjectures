# Distinct consecutive sums beyond the square-root bound

Let $`f(N)`$ be the largest length of a strictly increasing sequence of positive integers at most $`N`$ for which all nonempty consecutive sums are distinct.

**Theorem.** There is an absolute constant $`c>0`$ such that, for all sufficiently large $`N`$,

```math
f(N)\ge c\sqrt{N\log N}.
```

In fact, every fixed valid finite list can be extended by at least this many new terms at most $`N`$, once $`N`$ is sufficiently large depending on the list. In particular one infinite valid sequence satisfies $`a_n=O(n^2/\log n)`$ along an infinite subsequence.

This settles the boundedness question at the end of Section 8 of [Snively's manuscript](https://github.com/dreadpiratechan/erdos-357/blob/58025bf3b27889103eb32ce4f39c8bf6610a5c76/manuscript/main.tex#L881-L886). The ratio $`f(N)/\sqrt N`$ tends to infinity. The main [Erdős–Harzheim question](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=54) whether $`f(N)=o(N)`$ remains open.

## Outline

Regard the terms as gaps between integer marks. A repeated sum gives two equal positive differences of marks. We first find strictly convex integer centers at which very few pairs of differences come close. We then replace each center by a short interval of choices. A matching theorem selects one mark in each interval while avoiding all exact equalities.

The crucial feature of the first step is uniformity. We need to bound the number of near equalities through **each** index and through **each** pair of indices. An estimate for the total number alone would allow a small set of indices with no usable choices.

## 1. A local count

Let $`z_0,\ldots,z_m`$ be strictly increasing with strictly increasing gaps. In three specified intervals of at most $`Q`$ consecutive indices each, the equation

```math
z_x+z_y-z_w=b
```

has $`O(Q^{5/3})`$ solutions, uniformly in the constant $`b`$. Intersections among the three intervals are allowed.

For fixed $`x`$, the solutions are strictly ordered in both $`y`$ and $`w`$. Write $`R=\lceil Q^{1/3}\rceil`$. Except for the last solution and at most $`2Q/R`$ others, the next solution increases both indices by positive integers $`p,q\le R`$. For such a step,

```math
z_{y+p}-z_y=z_{w+q}-z_w .
```

Given $`y,p,q`$, the right side is strictly increasing in $`w`$ and therefore determines it uniquely if possible. The original equation then determines $`x`$. This counts at most $`QR^2`$ solutions in addition to $`Q(1+2Q/R)`$ exceptions, as required.

## 2. Choosing integer centers

For all sufficiently large $`m`$, set $`P=\lceil\sqrt m\rceil`$. We claim there are integers $`z_0,\ldots,z_m`$ with gaps between $`80m`$ and $`160m`$, and second differences between 20 and 60, with the following property. A **hit** is a quadruple satisfying

```math
0\le i\lt j\lt k\lt l\le m,\qquad
|z_j+z_k-z_i-z_l|\le 2.
```

Each index belongs to $`O(m)`$ hits, each pair to $`O(P\log m)`$, and each triple to $`O(1)`$. All implied constants are absolute.

Take independent uniform random variables $`U_r`$ on $`[0,1]`$ for $`0\le r\le\lceil m/P\rceil`$. Put

```math
\begin{aligned}
\phi(v)&=\max(1-v^2,0)^2,
\\ G(x)&=100mx+20x^2,
\\ F(x)&=G(x)+P^2\sum_r U_r\phi(x/P-r),
\\ z_i&=\lfloor F(i)\rfloor.
\end{aligned}
```

The function $`\phi`$ is continuously differentiable, with piecewise second derivative of absolute value at most 8. At most two summands are active at a point. Thus $`24\le F''\le56`$ away from the finitely many breakpoints. Integrating twice gives the same bounds for unit second differences before flooring, which changes them by less than 2. Also $`0\le z_i-G(i)\le2P^2`$ and $`P^2\le4m`$, giving the asserted gap bounds. The triple count follows by specifying the roles of three indices and using the gap bound to determine the remaining mark within a window of length 4.

### Short intervals

Write $`a=j-i`$, $`b=l-k`$. In a hit, the larger of $`a,b`$ is at most three times the smaller by the gap bounds. If either is at most $`4P`$, both are at most $`12P`$. For a specified index and role, choosing $`a,b`$ fixes one interval. The other interval has at most one possible start since a fixed-length sum increases in steps of at least 20. This gives $`O(P^2)=O(m)`$ hits.

For two specified indices in the same interval we need only choose the length of the other interval. If in different intervals, choose the length of the first and use the gap bound to determine the missing endpoint of the second. This gives $`O(P)`$ hits per pair.

### Long intervals and a fresh variable

Suppose now that $`a,b>4P`$. Every positive-sign index in the hit equation is more than $`4P`$ from every negative-sign index. Before choosing any random variables, the only possible hits have

```math
|G(j)+G(k)-G(i)-G(l)|\le 2+8P^2.
```

Once three positions are given there are $`O(1)`$ possible fourth positions, since successive values of $`G`$ differ by at least $`100m`$. Call the quadruples satisfying this deterministic test and the length restrictions candidates.

Fix one or two distinct indices, called anchors, and let $`s\in\{1,2\}`$ be their number. There are at most $`C_0 m^{3-s}`$ candidates containing them. Consider ordered sequences of such candidates in which each successive candidate contains an index $`v`$ at distance greater than $`2P`$ from all anchors and from all indices in preceding candidates.

Choose the nearest integer $`r`$ to $`v/P`$, breaking ties consistently. The coefficient of $`U_r`$ at $`v`$ before flooring is at least $`9P^2/16`$. This variable occurs in none of the preceding candidates. Wherever else it occurs in the current candidate it has the same sign, by the long-interval separation. For fixed values of every other variable the unfloored signed sum is affine in $`U_r`$ with slope of absolute value at least $`9P^2/16`$. A hit forces this sum into $`[-6,6]`$. Thus its conditional probability is at most $`C_1/m`$.

In particular, for any fixed sequence of $`h`$ candidates satisfying the distance condition, the probability that all are hits is at most $`(C_1/m)^h`$. Integrate the fresh variable for the **last** candidate first, and continue backwards. The previous events do not involve that variable. There is no assumption of independence between nearby hits.

### Converting this count to simultaneous bounds

Take $`h=\lceil10\log m\rceil`$, with natural logarithms. For the fixed anchors the expected number of ordered sequences of $`h`$ hits satisfying the distance condition is at most

```math
(C m^{2-s})^h,\qquad C=C_0 C_1 .
```

At any intermediate step the forbidden neighborhoods of the anchors and previously used positions are covered by $`O(h)`$ intervals of length at most $`4P+1`$. For one anchor, at most

```math
O(h^3 P^{5/3})=o(m)
```

actual hits have all three remaining positions in this union. Indeed, choose their intervals, the roles, and the integer residual in $`[-2,2]`$, then use Section 1, reversing all signs when necessary. For two anchors at most $`O(hP)`$ hits have both remaining positions in the union, since one more position determines the last up to a constant number of choices.

For one anchor, if there were more than $`(2C+1)m`$ long hits, every step would have at least $`2Cm`$ choices. For two anchors, if there were more than $`C_2 hP+2C`$ long hits, with $`C_2`$ the constant in the preceding neighborhood bound, every step would have at least $`2C`$ choices. In either case the number of ordered sequences would be at least $`(2C m^{2-s})^h`$. Markov's inequality bounds the probability by $`2^{-h}`$. Summing over all $`O(m^2)`$ choices of anchors gives a quantity tending to zero. Together with the deterministic counts this proves the claim about the centers.

## 3. Selecting the marks

We use [Delcourt and Postle, *Finding an almost perfect matching in a hypergraph avoiding forbidden submatchings*, arXiv:2204.08981v4, Theorem 1.16, p. 7](https://arxiv.org/pdf/2204.08981v4#page=7). We spell out the application because both the size of the conflicts and the number of prescribed vertices matter.

Choose an absolute constant $`A`$ sufficiently large, and put

```math
D=\left\lceil\frac{A m}{\log m}\right\rceil,\qquad L=2D .
```

Given a fixed valid prefix, translate its last mark to zero. Its marks form a fixed finite set $`S`$ of nonpositive integers including zero. With the empty prefix take $`S=\{0\}`$. For $`1\le i\le m`$ make a list of $`L`$ choices

```math
X_i=L(z_i-z_0)+u_i,\qquad 0\le u_i\lt L,\quad u_i\in\mathbb Z.
```

Set $`X_0=0`$. Take $`m`$ large enough that the span of $`S`$ is less than $`L`$. The new gaps are positive, strictly increasing and larger than the entire old span regardless of the choices. This follows from the gap and second-difference bounds on the centers, since second differences of the offsets have absolute value less than $`2L`$.

Any repeated sum can be reduced by cancellation to two disjoint intervals, possibly adjacent. If the earlier one ends in the old prefix, the later one is either in the prefix too or is too large. So the equation to exclude is

```math
X_j+X_k=X_i+X_l,\qquad 1\le j\le k\lt l\le m,
```

where either $`1\le i\lt j`$ or the term $`X_i`$ is an old mark $`s\in S`$, in which case use index $`i=0`$ for the centers. Every equation requires

```math
|z_j+z_k-z_i-z_l|\le 2,
```

because the residual after multiplication by $`L`$ has absolute value less than $`3L`$, even allowing the old mark. The case $`j=k`$ uses the same choice twice.

Form a bipartite graph consisting of disjoint stars, one per new index. The $`L`$ edges at a star represent its choices and all leaves are private. On these edges make a configuration hypergraph by forbidding exactly the sets of new choices in the equations above. Each configuration is a matching, as each new index has only one choice in it. Use each forbidden set once. A configuration-free matching covering the star centers gives the desired sequence.

### Degrees

Write $`\Delta_r`$ for the maximum number of size-$`r`$ configurations containing a fixed choice, and $`\Delta_{r,q}`$ for the corresponding maximum with $`q`$ distinct prescribed choices. Write $`s_0=|S|`$. We have absolute implied constants in the following bounds.

| Configuration | One prescribed | Two prescribed | Three prescribed |
| --- | --- | --- | --- |
| Four new indices | $`O(mL^2)`$ | $`O(P\log m\cdot L)`$ | $`O(1)`$ |
| Three new indices, middle repeated | $`O(mL)`$ | $`O(1)`$ | |
| Three new indices and an old mark | $`O(s_0 P\log m\cdot L)`$ | $`O(s_0)`$ | |
| Two new indices and an old mark, middle repeated | $`O(s_0)`$ | | |

For the first row apply the one-, two- and three-index counts of Section 2. Once the indices and all but one offsets are fixed, the equation determines the remaining offset if it exists. In the third row index zero is an additional prescribed center, giving the two- and three-index bounds. In the rows with a repeated middle index the three-index equation has coefficients $`1,-2,1`$ up to overall sign. Given any two indices and their roles the third index is determined up to a constant number of possibilities by the gap bound. This also proves the last row by prescribing zero and the given index. For choices from the same star the codegree is zero.

### Matching hypotheses

Apply Theorem 1.16 with graph edge size 2, configuration bound 4 and $`\beta=1/4`$. Let $`\alpha>0`$ be its constant. The star centers have degree $`2D\ge(1+D^{-\alpha})D`$, the leaves degree one, and graph codegrees are at most one.

The required bounds are $`\Delta_r\le\alpha D^{r-1}\log D`$ for $`2\le r\le4`$. In the first two rows, $`m/(D\log D)\to 1/A`$, so one absolute choice of $`A`$ suffices, allowing slack. For each fixed prefix the contributions from the last two rows are of smaller order. The higher codegrees obey $`\Delta_{r,q}\le D^{r-q-1/4}`$ for $`2\le q\lt r\le4`$, since $`P\log m=O(\sqrt m\log m)=o(D^{3/4})`$ and $`s_0`$ is fixed. The remaining two conditions, the maximum 2-codegree of the graph with the configuration hypergraph and the maximum common 2-degree in the configuration hypergraph, are each bounded by $`\Delta_2=O(s_0)`$. For large $`m`$ this is less than $`D^{3/4}`$. Thus the theorem supplies the required matching.

## 4. Converting the parameters

All $`m`$ new terms are at most $`(160m+1)L\le C_3 m^2/\log m`$ with an absolute $`C_3`$. For any sufficiently large $`N`$, take $`m=\lfloor c_1\sqrt{N\log N}\rfloor`$ with $`2C_3 c_1^2\lt1`$. Since $`\log m\sim(\log N)/2`$, this gives the claimed bound after decreasing the constant to absorb rounding.

For the infinite assertion, repeatedly extend the current prefix using a sufficiently large $`m`$ at least as large as the old length. At the new endpoint $`n`$ we have $`m\le n\le 2m`$ and $`a_n\le C_3 m^2/\log m`$. Any two finite intervals in the resulting sequence occur in a common finite stage, so their sums are distinct if the intervals differ.
