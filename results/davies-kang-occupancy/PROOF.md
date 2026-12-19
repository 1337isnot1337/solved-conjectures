# An extremal graph for the occupancy inequality

## Theorem

Let $G$ be a finite simple graph with nonnegative activities $x_i$. Give an independent set $I$ probability proportional to $`\prod_{i\in I}x_i`$. Then

```math
\mathbb E|I| \ge \sum_i\frac{x_i}{1+\sum_{j\in N[i]}x_j}.
```

Here $N[i]$ is the closed neighborhood. Equality holds precisely when the positive-activity support induces a disjoint union of cliques.

Write $Z$ for the sum of the weights of all independent sets, including the empty set. Put

```math
s_i=\sum_{j\in N[i]}x_j,\quad q_i=(1+s_i)^{-1},
\quad A_i=\{I\cap N[i]=\varnothing\},\quad
a_i=\Pr(A_i)=\frac{Z(G-N[i])}{Z}.
```

Insertion at $i$ gives $`p_i=\Pr(i\in I)=x_i a_i`$. Thus we are comparing

```math
M=\mathbb E|I|=\sum_i x_i a_i,\qquad B=\sum_i x_i q_i.
```

The proof first finds a bipartition at a putative extremum. Across each edge the vacancy probability is strictly larger on the same side of the bipartition. A variation in the overall scale then forces a strict comparison of the sums of squares of $a_i$ and $q_i$. The [second part of the proof](SQUARES.md) establishes the reverse comparison using only the bipartition and this ordering of the vacancies.

## Choosing a minimum

On a clique of total activity $s$, both quantities equal $s/(1+s)$. Both are additive across components. Zero activities can be deleted without changing either quantity.

Suppose some positive instance with $n$ vertices and total activity $T$ has $M\le B$ and is not a disjoint union of cliques. Minimize $M/B$ over **all graphs** with at most $n$ vertices and nonnegative activities of total at most $T$. Extend the ratio by one at zero. For each graph this is continuous since both quantities are asymptotic to total activity there. The minimum $c$ exists, with $0\lt c\le1$.

There is a minimizer whose positive support is not a disjoint union of cliques. This follows from the clique calculation if $c\lt1$ and from the starting instance if $c=1$. Choose such a minimizer with fewest positive vertices and discard zeros. It is connected, since each component must attain the same ratio and at least one would be noncomplete. No two adjacent vertices have equal closed neighborhoods. Otherwise merge them, adding their activities. An independent set uses at most one of the pair, and the two denominators in $B$ coincide. Both $M$ and $B$ are preserved. Expanding one vertex of a clique into two adjacent copies with identical exterior neighbors preserves completeness, so the smaller connected graph would still be noncomplete.

At this graph $M-cB=0$ and the difference is nonnegative throughout the admissible family. In every direction $h$ with coordinate sum zero, both signs of a sufficiently small variation are feasible. Therefore the first derivative vanishes and the second derivative is nonnegative. For $`d_w=\sum_{v\in N[w]}h_v`$, direct differentiation gives

```math
\frac{B''}{2}=\sum_w x_w q_w^3 d_w^2-\sum_w h_w q_w^2 d_w .
```

## The vacancies alternate

On an edge $ij$, take $h_i=1$, $h_j=-1$ and zero elsewhere. The partition function $Z$ and the unnormalized first moment $ZM$ are affine on this line. Also $`Z'/Z=a_i-a_j`$ at the given point, where primes denote differentiation along the line. If $a_i=a_j$, then $M''=0$. But $d_i=d_j=0$ and some other $d_w$ is nonzero by the distinct closed neighborhoods. Thus $B''>0$, a contradiction.

Now take three distinct vertices $i,j,k$ with edges $ij,jk$, and suppose $a_j$ lies strictly between the other two vacancies. Choose $h_i,h_k>0$ with

```math
h_i+h_k=1,\quad h_i a_i+h_k a_k=a_j,\quad h_j=-1,
```

and set the other coordinates to zero. Again the total activity stays fixed, and $Z'=0$.

If $ik$ is an edge, all three vertices form a clique. Hence $Z$ and $ZM$ are affine on the line and $M''=0$. Each of $d_i,d_j,d_k$ vanishes. Some exterior vertex must distinguish two members of the clique. Its intersection with the triple is a nonempty proper subset, on which the sum of the three direction entries cannot vanish. Thus again $B''>0$.

If $ik$ is a nonedge, put

```math
P=\Pr(A_i\cap A_k),\quad H=G-(N[i]\cup N[k]),\quad z=x_i x_k P.
```

Inserting both endpoints shows that $z$ is the probability of selecting both. Adding the edge $ik$ deletes precisely these configurations, whose conditional mean size is $2+M(H)$. The enlarged graph $G^+$ is admissible in the minimization, so

```math
\begin{aligned}
\frac{z}{1-z}(2+M(H)-M)
 &=M-M(G^+)\\ {}
 &\le c\big(B-B(G^+)\big)\\ {}
 &= c x_i x_k\left(
 \frac{q_i^2}{1+x_kq_i}+\frac{q_k^2}{1+x_iq_k}\right).
\end{aligned}
```

Only the two endpoint denominators have changed. Since $0\lt z\lt1$, it follows that

```math
P(2+M(H)-M)\lt c(q_i^2+q_k^2).
```

The only quadratic term in the partition function on the three varying coordinates comes from the pair $i,k$. Thus $`Z''=2h_i h_k Z(H)`$ and the second derivative of $ZM$ is this quantity times $2+M(H)$. Using $Z'=0$ gives

```math
\frac{M''}{2}=h_i h_k P(2+M(H)-M).
```

But $d_j=0$, $d_i=-h_k$, $d_k=-h_i$. Consequently $`B''/2\ge h_i h_k(q_i^2+q_k^2)`$, again contradicting minimality.

Every vertex is therefore a strict local maximum or a strict local minimum of $a$ on its incident edges. These two classes form a bipartition $U,V$ with $a_i>a_j$ on every edge from $i\in U$ to $j\in V$.

## The variance contradiction

Let $X=|I|$. Multiply every activity by $t$ and differentiate at $t=1$. The derivative of $M$ is $`\mathop{\mathrm{Var}}(X)`$, by the factor $t^X$ in the weights. The derivative of $B$ is $`\sum_i x_i q_i^2`$. Scaling down is feasible, so the derivative of $M-cB$ is nonpositive. Hence

```math
\mathop{\mathrm{Var}}(X)\le c\sum_i x_i q_i^2\le\sum_i x_i q_i^2.
```

For a lower bound put $`Y_i=\mathbf{1}_{i\in I}-x_i\mathbf{1}_{A_i}`$. Conditional on all choices except membership of $i$, the mean of $Y_i$ vanishes. Insertion gives $`\mathbb E[X Y_i]=x_i a_i`$. The covariance matrix of the $Y_i$ has diagonal entries $x_i(1+x_i)a_i$. Its off-diagonal entries are zero on nonedges by conditioning, and equal $`x_i x_j\Pr(A_i\cap A_j)`$ on edges by expansion. Row $i$ sums to at most $x_i$, since

```math
a_i+\sum_{j\in N[i]}x_j\Pr(A_i\cap A_j)
=\Pr(|I\cap N[i]|\le1)\le1 .
```

Indeed insertion of $j$ into a set avoiding both closed neighborhoods counts configurations with $j$ the unique selection in $N[i]$. Expand the nonnegative variance of $`X-\sum_i a_iY_i`$, writing the covariance quadratic form using its row sums and the squared differences on edges. This gives

```math
\mathop{\mathrm{Var}}(X)
\ge\sum_i x_i a_i^2+
\sum_{ij\in E(G)}x_i x_j\Pr(A_i\cap A_j)(a_i-a_j)^2
>\sum_i x_i a_i^2 .
```

The strict step uses the existence of an edge, distinct vacancies on every edge and the positive probability of the empty set.

But the [bipartite comparison of squares](SQUARES.md) gives $`\sum_i x_i a_i^2\ge\sum_i x_i q_i^2`$ under exactly the ordering just proved. This contradicts the upper bound and proves the theorem, including the equality statement.
