# Closed-neighborhood elimination and necessary conditions for the occupancy problem

[Davies and Kang, Conjecture A, Section 8, page 31](https://arxiv.org/pdf/2501.03379v3#page=31) ask for a sharp lower bound on the mean size of a hard-core independent set at a common activity. This is a partial result for [issue 1873](https://github.com/1337isnot1337/solved-conjectures/issues/1873). It reduces the full problem to arbitrary activities on bipartite graphs, proves the conjecture for every chordal graph at every activity and for arbitrary graphs in a larger activity range and gives simultaneous restrictions on a potential counterexample. The general case remains open here.

## A weighted equivalent

Let $G$ be a finite simple graph. Give each vertex $i$ an activity $x_i\ge0$. An independent set $I$ has probability proportional to $`\prod_{i\in I}x_i`$, with partition function $Z$. Use closed neighborhoods $N[i]$ and set

```math
s_i=\sum_{j\in N[i]}x_j,\qquad q_i=(1+s_i)^{-1},
\qquad A_i=\{I\cap N[i]=\varnothing\},\qquad
a_i=\Pr(A_i)=\frac{Z(G-N[i])}{Z}.
```

Insertion at $i$ gives $`\Pr(i\in I)=x_i a_i`$. Write

```math
M=\mathbb E|I|=\sum_i x_i a_i,\qquad B=\sum_i x_i q_i.
```

The common-activity conjecture for all graphs is equivalent to $M\ge B$ for all these weighted instances. One direction takes $x_i=\lambda$ for every $i$. Conversely, for integer $m_i\ge0$, replace $i$ by a clique of $m_i$ copies. Between cliques use all edges for adjacent original vertices and none otherwise. At common activity $\lambda$ this gives exactly the weighted law of the projected set for $x_i=m_i\lambda$, preserving size. Each copy at $i$ sees $`\sum_{j\in N[i]}m_j`$ copies including itself. Thus the right side is also preserved. Approximate nonnegative weights by common multiples of a positive mesh tending to zero. All denominators are strictly positive.

This is different from using the individual denominator $1+(d_i+1)x_i$ on unequal activities.

## Every triangle can be eliminated

**Reduction.** If the weighted inequality fails, it fails on an induced triangle-free subgraph at possibly different activities. In particular, the original assertion on all graphs is equivalent to the weighted assertion on triangle-free graphs. The latter still allows arbitrary unequal vertex activities and the denominator still uses the sum over a closed neighborhood.

Fix three vertices of a triangle with positive activities. With all other coordinates fixed, the partition function and the unnormalized first moment are affine in the three variables jointly, since an independent set uses at most one vertex of the triangle. There exists a nonzero direction along which the total activity of the three and the partition function both remain constant. Indeed these are at most two homogeneous linear constraints in three unknowns. This direction has both signs.

The nonnegative part of the line is a compact segment with our point in the relative interior. On it the mean is affine. Each term of $B$ outside the triangle is convex, being a nonnegative constant divided by a positive affine function. Each term on the triangle is affine, as its denominator contains the entire fixed sum. Thus $M-cB$ is concave for any $c>0$. One endpoint has value no greater than the original value, and at least one of the three activities is zero there. Iterate with $c=1$.

In particular the simplicial vertex argument below only needs the forest case once this reduction is available. The general weighted problem cannot be reduced further to common activities on a triangle-free graph by the clique replacement above, since that replacement can create triangles.

## A mass transfer

Suppose $u,v$ are adjacent and $N[u]\subseteq N[v]$. Transfer activity from $v$ to $u$ while fixing their sum and all other coordinates. Write $t$ for the varying weight of $u$. The partition function and the unnormalized first moment $ZM$ are both affine in $t$, as no independent set uses both vertices. Also

```math
\frac{dZ}{dt}= Z(G-N[u])-Z(G-N[v])\ge0.
```

The derivative of $M$ has constant sign, since its numerator after putting it over $Z^2$ is constant. If $M$ is nondecreasing it is concave. In $B$ the terms at $u,v$ have equal fixed denominators and constant sum. Every other denominator either remains fixed or decreases at unit speed, so $B$ is nondecreasing and convex.

For any $c>0$, the minimum of $M-cB$ on this segment occurs at an endpoint. Indeed the difference is nonincreasing if $M$ is decreasing and concave otherwise. One endpoint deletes $u$, the other deletes $v$, with the surviving vertex absorbing both activities.

**Corollary.** On any chordal graph, $M\ge B$, with equality precisely when the positive-weight support induces a disjoint union of cliques.

Delete zero weights. A noncomplete connected chordal component has a simplicial vertex $u$ as recalled below. As the component is connected and $N[u]$ is a proper clique, some $v$ in this clique has a neighbor outside it. Then $N[u]\subsetneq N[v]$. For positive activities the transfer above has strictly increasing, strictly convex $B$. For $c=1$ this makes the difference strictly larger at an interior point than its minimum at the endpoints. Induct on the number of vertices, as induced subgraphs stay chordal. On disjoint unions of cliques the formula holds with equality by evaluating each clique separately.

For completeness, a noncomplete chordal graph has two nonadjacent simplicial vertices. Induct on its order, taking one vertex from each of two components in the disconnected case. In the connected case take an inclusion-minimal separator between two nonadjacent vertices. Every separator vertex has neighbors in the two components containing the separated vertices, by minimality. The separator is a clique, since two nonadjacent members would give an induced cycle of length at least four by joining them through each component by a shortest path. On each of these components together with the separator, take a simplicial vertex outside the separator. This is immediate if the smaller graph is complete and follows from the induction hypothesis otherwise. The two vertices work in the original graph.

## A local inequality and an activity range on all graphs

**Theorem.** For arbitrary nonnegative activities the proposed inequality holds if $`\sum_{j\in N(i)} x_j\le 3(1+x_i)`$ at every vertex, where $N(i)$ denotes the open neighborhood. It also holds if every closed neighborhood has total activity at most $10/3$. For a common activity and maximum degree $\Delta$ we may use either of

```math
(\Delta-3)\lambda\le 3,\qquad \Delta\lambda\le 10/3.
```

In each of these ranges equality holds precisely on disjoint unions of cliques in the positive-weight support. More generally, any violation requires some vertex where **both** $a_i>3q_i$ and $`\sum_{j\in N(i)}x_j>3(1+x_i)`$.

The first common-activity condition alone extends the window $`\lambda\le1/(\Delta-5)`$ in [The Omega Institute, Corollary 8.3](https://github.com/the-omega-institute/trureturing/blob/e6dd088fb2a82d9e9ae39032eb5dd7a15b829985/docs/develop/theory/HARD_CORE_COMMON_ACTIVITY_STABILITY_AND_DEFECT.md) for $\Delta\ge7$. The second improves the large-degree constant. This argument does not require the bipartite reduction.

### Balancing squares across edges

Delete vertices of zero activity. Put

```math
W_i=\sum_{j\in N(i)}x_j,\quad \nu_i=\frac{W_i}{1+x_i},\quad
R_i=\frac{a_i}{q_i}-1,\quad
F_i=4(a_i-q_i)+\sum_{j\in N(i)}x_j(a_j^2-a_i^2).
```

We have $`\sum_i x_i F_i=4(M-B)`$ by cancellation across each edge. Isolated vertices have $R_i=F_i=0$. For any other vertex we claim

```math
\begin{aligned}
F_i &\ge 4q_i R_i^2/\nu_i &&\text{if } R_i\lt0,\\ {}
F_i &\ge q_i R_i(2-R_i+R_i/\nu_i) &&\text{if } R_i\ge0.
\end{aligned}
```

Write $L=|I\cap N(i)|$ and $`g=\sum_{j\in N(i)}x_j(a_j-a_i)=\mathbb E L-W_i a_i`$. We have $`\Pr(L>0)=1-(1+x_i)a_i`$, since a configuration with no selected neighbor either avoids the closed neighborhood or selects $i$. Thus $g\ge-R_i$. Also

```math
\Pr(L=1)=\sum_{j\in N(i)}x_j\Pr(A_i\cap A_j)\le W_i a_i.
```

Indeed removal of the unique selected neighbor $j$ leaves both closed neighborhoods empty. Since $`\mathbb E L\ge 2\Pr(L>0)-\Pr(L=1)`$, we get $g\ge-2R_i$ as well.

By Cauchy–Schwarz,

```math
F_i=4q_i R_i+2a_i g+\sum_{j\in N(i)}x_j(a_j-a_i)^2
\ge 4q_i R_i+2a_i g+g^2/W_i.
```

The last expression is nondecreasing for $g\ge-W_i a_i$. Insert $-2R_i$ when $R_i\lt0$ and $-R_i$ otherwise. Both lie in that range in their respective cases. Use $`1/W_i=q_i(1+1/\nu_i)`$ to obtain the claims.

At a nonisolated vertex $`a_i\lt1/(1+x_i)`$, so $R_i\lt\nu_i$. Thus $F_i>0$ whenever $R_i\ne0$ and either $R_i\le2$ or $\nu_i\le3$. For the latter implication with $1\lt\nu_i\le3$, use $`2-R_i+R_i/\nu_i>3-\nu_i`$. This proves the first range and the simultaneous necessary conditions. A useful more precise threshold when $\nu_i>1$ is

```math
R_i\lt\frac{2\nu_i}{\nu_i-1}.
```

### Bounding a vacancy by its two-step neighborhood

For $j\in N(i)$ let $`r_{ij}=\prod_{w\in N(j)\setminus\{i\}}(1+x_w)^{-1}`$. We claim

```math
a_i^{-1}\ge x_i+\prod_{j\in N(i)}(1+x_j r_{ij}).
```

Put $H=G-N[i]$ and $J=G[N(i)]$. Sum over independent subsets $S$ of $J$ when $i$ is absent. The contribution from $S$ to $`Z(G-i)/Z(H)`$ is at least

```math
\prod_{j\in S}\left(x_j\prod_{w\in N(j)\cap V(H)}(1+x_w)^{-1}\right).
```

Indeed deleting the exterior neighbors of $S$ from $H$ reduces its partition function by at most the product of their $1+x_w$ factors. Counting a repeated neighbor several times only weakens the lower bound.

This gives the partition function on $J$ with activities $`z_j=x_j r_{ij}\prod_{w\in N_J(j)}(1+x_w)`$ as a lower bound. Remove an edge $uv$ of $J$ and at the same time divide $z_u$ by $1+x_v$ and $z_v$ by $1+x_u$. The partition function cannot increase. In fact, fixing the choices at all other vertices, only the case where both endpoints are available needs checking. Writing primes for the new weights, we have

```math
1+z'_u+z'_v+z'_u z'_v\le 1+z_u+z_v,
```

since the new weight of $v$ is at most $x_v$ and the decrease at $u$ is $x_v$ times its new weight. At the end the graph is empty of edges and the weights are $x_j r_{ij}$. The deletion recurrence for $i$ proves the claim.

Suppose now that $W_i\le 10/3$ and each neighbor $j$ of $i$ satisfies $1/q_j-1-x_i\le10/3$. This holds under either the closed-neighborhood condition or the common-activity condition $\Delta\lambda\le10/3$. Set $\rho=\exp(-10/3)$. Then $r_{ij}\ge \rho\exp(x_j)$ and

```math
a_i^{-1}\ge x_i+\exp(\rho W_i),
```

because $`\exp(\rho x)-1\le \rho x\exp(x)`$ for $x\ge0$. Only $\nu_i>3$ needs consideration. Put $t=(\exp(\rho W_i)-1)/W_i$. We have

```math
t\ge\rho+\rho^2 W_i/2
>\frac{10}{281}+\frac32\left(\frac{10}{281}\right)^2
>\frac1{27}\ge\frac{\nu_i-3}{3\nu_i-1}.
```

Here $W_i>3$ and $\nu_i\le10/3$. For the numerical bound $\exp(10/3)\lt281/10$, sum the exponential series through degree nine and bound its tail by the degree-ten term times $`1/(1-10/33)`$. The resulting upper bound is $1027936909/36669429$. Consequently

```math
R_i\le\frac{\nu_i(1-t)}{1+\nu_i t}\lt\frac{2\nu_i}{\nu_i-1},
```

so the local inequality proves the other ranges.

In all the stated ranges equality requires $R_i=0$ everywhere. Then $g\ge0$ and the exact square expansion at $F_i=0$ gives $g=0$. Hence $`\mathbb E L=\Pr(L>0)`$. Two nonadjacent neighbors could be selected together with positive probability, so each neighborhood is a clique. This forces every connected component to be a clique. The converse follows by direct evaluation.

## A variance inequality

Let $X=|I|$, $`Y_i=\mathbf{1}_{i\in I}-x_i\mathbf{1}_{A_i}`$ and $`h_i=\Pr(|I\cap N[i]|\ge2)`$. For arbitrary real $t_i$,

```math
\mathop{\mathrm{Var}}(X)\ge
\sum_i x_i(2t_i a_i-(1-h_i)t_i^2)
+\sum_{ij\in E(G)} x_i x_j\Pr(A_i\cap A_j)(t_i-t_j)^2 .
```

To see this, condition on all choices except membership of $i$. The conditional mean of $Y_i$ vanishes. Insertion gives $`\mathbb E[X Y_i]=x_i a_i`$. The covariance matrix of the $Y_i$ has diagonal entries $x_i(1+x_i)a_i$. On nonedges the off-diagonal entries vanish by the conditional mean property. On edges they equal $`x_i x_j\Pr(A_i\cap A_j)`$ by expanding the product. The sum of row $i$ is $x_i(1-h_i)$, since

```math
\Pr(|I\cap N[i]|\le1)=a_i+\sum_{j\in N[i]}x_j\Pr(A_i\cap A_j).
```

For the summands, insert $j$ into sets avoiding both closed neighborhoods. Now expand the nonnegative variance of $`X-\sum_i t_iY_i`$ and collect squared differences. In particular $t_i=a_i$ gives

```math
\mathop{\mathrm{Var}}(X)\ge\sum_i x_i a_i^2 .
```

A sufficient further inequality would be $`\sum_i x_i a_i^2\ge\sum_i x_i q_i^2`$. Indeed the logarithmic scaling derivatives of $M$ and $B$ under simultaneous scaling of all weights are respectively the variance and the latter sum. Integrate along the ray from zero, where both means vanish. The comparison of sums of squares has not been proved here.

## Simultaneous conditions at a hypothetical violation

Suppose there is a violation. Choose a graph with as few vertices as possible supporting one. Fix a finite upper bound on total activity large enough to include that violation. Minimize $M/B$ under this constraint, including nonnegative coordinates. The ratio extends continuously by $1$ at the origin, since $M$ and $B$ are both asymptotic to total activity there. Write $c=M/B\lt1$ at the minimum. All weights are positive by minimality of the support. The graph is connected by additivity across components. The triangle elimination and transfer rules exclude triangles and edges with nested closed neighborhoods. In particular the minimum degree is at least two.

Write

```math
r_i=\sum_{j\in N[i]}x_jq_j,\qquad
b_i=1-r_i,\qquad
D_i=q_i-\sum_{j\in N[i]}x_j q_j^2,\qquad
H_i=G-N[i],
```

```math
e_i=B(H_i)-\sum_{w\notin N[i]}x_wq_w\ge0,\qquad
u=c^{-1}-1>0.
```

Here $B(H_i)$ uses the smaller graph's own closed neighborhoods. The following conditions are necessary.

1. The two weighted square sums must satisfy
   $`\sum_i x_i a_i^2\le\mathop{\mathrm{Var}}(X)\le c\sum_i x_i q_i^2`$.
2. For every edge $ij$,

```math
(a_i-a_j)(D_i-D_j)
\le -\sum_{w\in N[i]\mathbin{\triangle} N[j]}x_wq_w^3\lt0 .
```

3. Every vertex is of one of two types, and **both types occur**.

   * If $r_i\lt1$, then $D_i>0$ and $a_i\lt c b_i$.
   * Otherwise $r_i>1+u+e_i$, $D_i\lt0$ and $a_i>(r_i+1)/s_i>2q_i$.

For the first condition, scaling down is allowed, so the logarithmic scaling derivative of $M-cB$ is nonpositive. For the second, transfer between the adjacent vertices with no inclusion assumption. The derivative of $B$ along the transfer is $D_i-D_j$ and the second derivative is twice the symmetric-difference sum in the display. Since $ZM$ and $Z$ are affine, the second derivative of $M$ is $-2(a_i-a_j)$ times its first derivative. Use vanishing first and nonnegative second derivatives of $M-cB$ on this line.

For the third, decreasing one coordinate is allowed. Differentiating the ratio of first moment to partition function and using minimality of the graph gives

```math
c D_i\ge\partial_i M=a_i(1+M(H_i)-M)
\ge a_i(1+c B(H_i)-c B).
```

Consequently $`a_i(b_i+u+e_i)\le D_i`$. Direct expansion gives

```math
b_i^2-D_i=(b_i-q_i)^2+\sum_{j\in N[i]}x_j(q_i-q_j)^2.
```

If $b_i>0$, then $D_i>0$ and $a_i\le b_i^2/(b_i+u)\lt c b_i$ by $b_i\lt1$. For $r_i\ge1$, Cauchy–Schwarz gives $`D_i\le q_i-r_i^2/s_i\lt(1-r_i^2)/s_i`$. This forces $b_i+u+e_i\lt0$, and division gives the claimed strict lower bound on $a_i$.

Finally $`\sum_i x_i b_i=B`$ by interchanging the order of summation. Hence at least one $b_i$ is positive. If all were positive, summing $a_i\lt c b_i$ with weights $x_i$ would contradict $M=cB$.

## The reduction to bipartite graphs

**Theorem.** The original common-activity conjecture on all graphs is equivalent to $M\ge B$ for every choice of nonnegative activities on every bipartite graph.

In fact, a graph of minimum order supporting a violation must be bipartite. Use the constrained minimum above on this graph. We already know that there are no triangles, and that the vacancy probabilities $a_i$ are distinct along each edge.

Consider a path with consecutive vertices $i,j,k$. The endpoints are nonadjacent. Set

```math
T=\Pr(A_i\cap A_k),\qquad
H=G-(N[i]\cup N[k]),\qquad z=x_i x_k T.
```

Inserting both endpoints shows that $z$ is the probability of selecting both. Adding the edge $ik$ deletes exactly these configurations, which have conditional mean size $2+M(H)$. Write $G^+$ for the enlarged graph. It contains a triangle, so at this order the triangle elimination proves $`M(G^+)\ge B(G^+)`$. Thus

```math
\begin{aligned}
\frac{z}{1-z}(2+M(H)-M)
 &=M-M(G^+)\\ {}
 &\le c\big(B-B(G^+)\big)\\ {}
 &= c x_i x_k\left(
 \frac{q_i^2}{1+x_kq_i}+\frac{q_k^2}{1+x_iq_k}\right).
\end{aligned}
```

Only the two endpoint denominators have changed. Since $0\lt z\lt1$, this gives

```math
T(2+M(H)-M)\lt c(q_i^2+q_k^2).
```

Now suppose $a_j$ lies strictly between $a_i$ and $a_k$. Choose positive $h_i,h_k$ with $h_i+h_k=1$ and $h_i a_i+h_k a_k=a_j$. Set $h_j=-1$ and all other entries of $h$ to zero. Vary $x$ along this line. The total activity stays fixed, both signs are feasible locally and $Z'=0$ at our point. The only cross term of the partition function on these three coordinates comes from the pair $i,k$. Consequently

```math
\frac{M''}{2}=h_i h_k T(2+M(H)-M).
```

Indeed the second derivatives of $Z$ and $ZM$ are $2h_i h_k Z(H)$ and this quantity times $2+M(H)$ respectively. For $`d_w=\sum_{v\in N[w]}h_v`$ the other second derivative is

```math
\frac{B''}{2}
=\sum_w x_w q_w^3 d_w^2-\sum_w h_w q_w^2 d_w
=\sum_w x_w q_w^3 d_w^2+h_i h_k(q_i^2+q_k^2),
```

since $d_j=0$, $d_i=-h_k$ and $d_k=-h_i$. The strict inequality above gives $M''-cB''\lt0$, contrary to minimality.

Every vertex is therefore a strict local maximum or a strict local minimum of $a$ on its incident edges. The two types give a bipartition, proving the theorem. This uses only a minimum on a bounded simplex and requires no compactness assertion at infinite activities.

There is more information about the two parts. Write $U$ for the local maxima and $V$ for the local minima. On each edge from $i\in U$ to $j\in V$ one has $D_i\lt D_j$. Also **every vertex of $U$ has $a_i>q_i$**. Indeed the union bound gives

```math
1\le a_i+\sum_{j\in N[i]}x_j a_j\lt(1+s_i)a_i.
```

Thus the entire deficit, including the amount needed to outweigh the strict surpluses on $U$, must come from the other independent part.

## Free variation of the activities

For the second-derivative tests in this section one may minimize the same ratio on the entire positive orthant of a graph of minimum order supporting a violation. Here is why such a minimum is attained.

Consider a sequence with unbounded maximum weight, passing to a subsequence on which that maximum tends to infinity and all weights and pairwise ratios have limits in the extended nonnegative reals. Let $D$ be the nonempty set of vertices with weights tending to infinity. Let $P$ consist of those vertices of $D$ having no neighbor whose weight divided by theirs tends to infinity. Among $D$ only members of $P$ can contribute a nonvanishing term to $B$. Moreover

```math
\sum_{i\in P}x_i q_i\le
\sum_{i\in P}\frac{x_i}{\sum_{j\in N[i]\cap P}x_j}
\le \alpha(G[P]).
```

For the last step take independent exponential clocks of rates $x_i$ on $P$ and count vertices arriving first in their closed neighborhoods in $P$. They form an independent set.

Fix an independent subset $J$ of $P$ of maximum cardinality. The probability of selecting fewer than $|J|$ vertices of $D$ tends to zero. To prove this, consider any fixed independent set $I$ with too few. Match from $J$ into $I\cap D$ using membership in the closed neighborhood. Pick an inclusion-minimal nonempty $A\subseteq J$ with fewer than $|A|$ neighbors in $I\cap D$. Its neighbor set $F$ has size $|A|-1$ and can be matched into $A$. Indeed, after dropping any one element of $A$, Hall's condition holds for the remaining left vertices by minimality, and their matching saturates $F$.

Replace every member of $I$ in the closed neighborhood of $A$ by the set $A$. The result is independent. The removed weights in $F$ are bounded by constant multiples of the corresponding matched weights of $A$, by definition of $P$. All other removed weights are bounded. One unmatched activity in $A$ tends to infinity, so the weight of $I$ divided by that of the replacement tends to zero. There are only finitely many possible sets $I$.

Conditional on the choices in $D$, the finite-weight vertices have the hard-core law on the remaining induced graph. This smaller graph contains every vertex outside the closed neighborhood of $D$, and its denominators there can only decrease. The induction hypothesis therefore accounts for at least all the terms of $B$ outside the closed neighborhood of $D$. Terms on bounded vertices adjacent to $D$ vanish in the limit. The preceding count of selected vertices of $D$ now gives $M\ge B-o(1)$ along the sequence. As $B$ is bounded below by total activity divided by one plus total activity, this excludes escape to infinity at a ratio below one. At a finite boundary point minimality of the order or the limit at zero does the same.

At such an unrestricted minimum, $\partial_i M=cD_i$ for every $i$. Varying $x_i$ alone gives

```math
q_i^2-\sum_{j\in N[i]}x_jq_j^3\ge a_iD_i ,
```

since the second derivative of $M$ is $-2a_i\partial_i M$. For $t\ge0$, $`2t^3-3t^2+1=(t-1)^2(2t+1)\ge0`$. Sum this identity at $t=q_j/q_i$ with weights $x_j$ on the closed neighborhood. The second-derivative inequality yields

```math
(3-2a_i/q_i)D_i
\ge q_i^2\left(1+\sum_{j\in N[i]}x_j(q_j/q_i-1)^2(2q_j/q_i+1)\right).
```

In particular each vertex with positive $D_i$ has $a_i/q_i\lt3/2$, while the preceding first-derivative test forces $a_i/q_i>2$ whenever $D_i$ is negative.

## Two additional tests after triangle elimination

The following tests apply simultaneously with the preceding necessary conditions. Write $N(i)$ for the open neighborhood in the triangle-free support graph and put $p_i=x_i a_i$.

First, every $S\subseteq N(i)$ satisfies

```math
\prod_{j\in S}(1+x_j)
\le (a_i^{-1}-x_i)
\prod_{w\in N(S)\setminus\{i\}} (1+x_w),
\qquad N(S)=\bigcup_{j\in S}N(j).
```

Indeed $S$ is independent, and all the indicated exterior neighbors belong to $H_i$. The partition function of $G-i$ is at least that of $H_i-N(S)$ times the product on the left, by allowing arbitrary subsets of $S$. The partition function of $H_i$ is at most that of $H_i-N(S)$ times the exterior product. Divide and use the deletion recurrence.

Second,

```math
(1-p_i)\log\frac{1-p_i}{a_i}
\le\sum_{j\in N(i)}(1+x_j)\log(1+x_j)a_j .
```

Condition on $i$ being absent and expose the choices on $H_i$. The unblocked neighbors form a set $U$ of mutually nonadjacent vertices, independently occupied at probabilities $x_j/(1+x_j)$. The conditional probability of choosing none is $`\prod_{j\in U}(1+x_j)^{-1}`$. Its expectation is $a_i/(1-p_i)$. Jensen's inequality for the negative logarithm and $`\Pr(j\in U\mid i\notin I)=(1+x_j)a_j/(1-p_i)`$ give the inequality.

These tests concern the distribution itself. A pointwise sign test on individual independent sets would still fail for some complete bipartite examples.
