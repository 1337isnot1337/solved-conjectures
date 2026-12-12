# Closed-neighborhood elimination and necessary conditions for the occupancy problem

[Davies and Kang, Conjecture A, Section 8, page 31](https://arxiv.org/pdf/2501.03379v3#page=31) ask for a sharp lower bound on the mean size of a hard-core independent set at a common activity. This is a partial result for [issue 1873](https://github.com/1337isnot1337/solved-conjectures/issues/1873). It proves the conjecture for every chordal graph at every activity and gives simultaneous restrictions on a potential counterexample. The general case remains open here.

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

Suppose there is a violation. Choose a graph with as few vertices as possible supporting one. Fix a finite upper bound on total activity large enough to include that violation. Minimize $M/B$ under this constraint, including nonnegative coordinates. The ratio extends continuously by $1$ at the origin, since $M$ and $B$ are both asymptotic to total activity there. Write $c=M/B\lt1$ at the minimum. All weights are positive by minimality of the support. The graph is connected by additivity across components. There can be no edge with nested closed neighborhoods, by the transfer rule.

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
