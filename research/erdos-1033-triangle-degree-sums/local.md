# Local optimality from the degree distribution alone

Normalize all degrees by the order of the graph. Let $`y=1.463877226961\ldots`$ be the [optimized butterfly coefficient](optimization.md). We use the four [extremal classes](extremizers.md) with the following exact degrees. A subscript zero denotes an extremal mass or degree.

| Class | Mass, approximately | Degree | Degree, approximately |
| --- | --- | --- | --- |
| $`A`$ | 0.427278 | $`D_A^0=y-2(a_0+c_0)`$ | 0.532647 |
| $`P`$ | 0.247091 | $`D_P^0=a_0+x_0`$ | 0.498222 |
| $`X`$ | 0.070943 | $`D_X^0=y-D_A^0-D_P^0`$ | 0.433008 |
| $`W`$ | 0.254687 | $`D_W^0=(y-D_A^0)/2`$ | 0.465615 |

Let $`\mu_0`$ put masses $`a_0,p_0,x_0,w_0`$ at the corresponding degrees.

**Theorem.** There is a weak neighborhood of $`\mu_0`$ in which every graph of mean degree at least $`1/2`$ whose triangles have degree sum at most $`y`$ has mean degree exactly $`1/2`$ and the [four-class equality structure](extremizers.md). No assumption about the edges, an independent set, or a cut is required. In particular, counterexamples to the proposed sharp bound cannot even approach this degree distribution.

The same statement holds for graphons, using their degree distributions, with triangle inequalities required almost everywhere on triples with positive product of edge weights. Graphs are identified with equal-cell step graphons. All integrals below use probability measure. Null sets can be discarded.

## The function of the four masses

For positive masses $`a,p,x,w`$ near the displayed ones (temporarily not required to sum to one), write

```math
\gamma=\frac{a-x-w/2}{a+x},\qquad
\beta=1-\frac{x(1+\gamma)}p,\qquad
u=x(1+\gamma),\qquad v=w/2.
```

For any four numbers $`D_i`$ we have the identity

```math
\begin{aligned}
aD_A+pD_P+xD_X+wD_W
&=\gamma(aD_A-xD_X)+\beta pD_P
\\ &\quad+u(D_A+D_P+D_X)+v(D_A+2D_W).
\end{aligned} \tag{1}
```

Define

```math
F=\gamma(a(p+w)-px)+\beta p(a+x)+(u+v)y .
```

**Claim.** For masses summing to one and sufficiently close to the extremal masses, $`F\le1/2`$, with equality only at those masses.

To see this, solve the following linear equations for four auxiliary numbers $`b_i`$.

```math
a b_A-x b_X=a(p+w)-px,\qquad
b_P=a+x,\qquad b_A+b_P+b_X=b_A+2b_W=y .
```

Their solution is unique since $`a+x\gt0`$. In (1) it gives exactly $`F`$. Set $`D=b_A`$, $`c=b_W-a`$, $`s=x-c`$, $`L=x/c`$ and $`M=a(1-a-D)`$. Then $`M=x(a+p-b_X)`$, $`b_X=b_W-s`$ and

```math
F=aD+(1-a)b_W+s(p-x)
=2a(1-a)+(1-a)c-M/L-2s^2.
```

At the extremal masses $`D\gt1/2`$ and $`M,c,s\gt0`$, so these inequalities hold nearby. The [scalar inequality](optimization.md) applies and its equality conditions determine $`a,c,L`$, hence $`x,p,w`$. This proves the claim.

The four partial derivatives of $`F`$ at the extremal masses are equal by constrained maximality. Denote their common value by $`K`$. Scaling all four masses by the same factor scales the first two terms of $`F`$ quadratically and the last linearly. Thus $`K=1-(u_0+v_0)y`$. Differentiation also gives the following four useful expressions, with all quantities on the right evaluated at the extremal masses.

```math
\begin{aligned}
K&=(1-\gamma)D_A^0+(\beta+\gamma)p+\gamma w
\\ &=(1+\gamma)a+(1-\gamma)x
\\ &=(1+\gamma)D_X^0+(\beta-\gamma)p
\\ &=D_W^0+\gamma a .
\end{aligned} \tag{2}
```

Indeed, in differentiating $`F=\sum_i m_i b_i`$ with masses $`m_i`$, apply (1) to the differentials of the $`b_i`$. The two triangle sums have zero differential, and

```math
a\,db_A-x\,db_X=(p+w-b_A)\,da+(a-x)\,dp+(b_X-p)\,dx+a\,dw .
```

## A partition by degree

Suppose there is a sequence violating the theorem with distributions tending weakly to $`\mu_0`$. Such a sequence exists if no neighborhood works, since weak convergence on $`[0,1]`$ is metrizable. Fix a small $`\delta\gt0`$. Put each vertex within $`\delta`$ of one of the four degrees in the corresponding class, and put the remaining vertices in $`Z`$. Take the four closed intervals disjoint. Write $`r`$ for the mass of $`Z`$. Then $`r\to0`$, the four masses converge as indicated, and within each class the integral of the absolute difference from its indicated degree tends to zero. Write $`D_i`$ for the actual class means. All limits below are along this sequence, with $`\delta`$ fixed.

Write $`e_{ij}=\int_i d_j`$ for the weight between two classes, so that $`e_{ii}`$ counts both directions. For $`AP,AW,PX`$ write $`M_{ij}=m_i m_j-e_{ij}`$ for the missing weight. Set

```math
J=M_{AP}+M_{AW}+M_{PX}+e_{XX}+e_{XW}.
```

The following restrictions hold for all sufficiently small fixed $`\delta`$ and all sufficiently late graphs.

1. $`A`$ is independent. Two of its vertices have common neighborhood of mass at least $`2(D_A^0-\delta)-1`$, bounded away from zero. A common neighbor outside $`Z`$ would give a forbidden triangle on an edge in $`A`$, since $`2D_A^0+D_X^0\gt y`$.
2. An edge of $`PP`$ or $`PW`$ has no common neighbor in $`A`$, since $`D_A^0+D_P^0+D_W^0\gt y`$. Thus the two endpoints miss a total mass of at least $`a`$ in $`A`$. Integration over these pairs gives

```math
e_{PP}+e_{PW}\le \frac{2p+w}{a}M_{AP}+\frac{p}{a}M_{AW}. \tag{3}
```

For example the two integrals over ordered $`PP`$ pairs contribute at most $`2pM_{AP}`$ before division by $`a`$. Both arguments work for edge weights since a positive common neighborhood has positive integral of the product of the two incident weights.

## Bounding the two triangle sums in the mean

Put $`T_1=D_A+D_P+D_X-y`$ and $`T_2=D_A+2D_W-y`$. We prove

```math
uT_1+vT_2\le O(\delta)J+o(J+r). \tag{4}
```

The constant in $`O(\delta)`$ can be taken independent of all sufficiently small choices of $`\delta`$. The last term means a quantity bounded in absolute value by $`\epsilon_n(J+r)`$ with $`\epsilon_n\to0`$, including when $`J+r=0`$.

Write $`G(i,j)`$ for an edge weight, and $`d(i)`$ for a vertex degree. Integrate $`d(i)+d(j)+d(k)-y`$ over $`A\times X\times P`$, weighted by $`G(i,j)`$. The contribution weighted by the full triangle product is nonpositive. The remaining integrand has absolute degree factor at most $`3\delta`$, since the three limiting degrees sum to $`y`$. The other two edges lose at most the sum of their missing weights. Consequently

```math
\int_{A\times X}G(i,j)(d(i)+d(j)+D_P-y)
\le (3\delta/p)(xM_{AP}+aM_{PX}).
```

The left side is $`e_{AX}T_1`$ plus two covariance terms. For $`i\in A`$ use

```math
d_X(i)=d(i)-p-w+(p-d_P(i))+(w-d_W(i))-d_Z(i).
```

Multiplying by $`d(i)-D_A`$ and integrating gives a nonnegative variance, errors at most $`2\delta(M_{AP}+M_{AW})`$, and an error bounded by $`r\int_A |d-D_A|=o(r)`$. On $`X`$ use

```math
d_A=d-p+(p-d_P)-d_X-d_W-d_Z.
```

This gives the other variance with errors at most $`2\delta(M_{PX}+e_{XX}+e_{XW})+o(r)`$. Since $`e_{AX}\ge a(D_A-p-w-r)`$ has a strictly positive lower limit, this proves the required estimate for $`T_1`$.

For $`T_2`$ integrate on $`W\times W\times A`$ in the same way. The incomplete triangles cost at most $`6\delta wM_{AW}/a`$ after dividing by $`a`$. Both covariance terms use

```math
d_W=d-a+(a-d_A)-d_P-d_X-d_Z
```

on $`W`$. Dropping the variances costs at most $`4\delta(M_{AW}+e_{PW}+e_{XW})+o(r)`$ in errors. This bounds $`e_{WW}T_2`$. Replace $`e_{WW}`$ by $`w(D_W-a)`$, since the difference is at most $`M_{AW}+e_{PW}+e_{XW}+wr=O(J+r)`$ by (3) and $`T_2\to0`$. The new coefficient tends to $`w_0 c_0\gt0`$. This proves (4). The factors $`o(r)`$ above are important because there could be only one exceptional vertex.

## Counting the missing edges

In (1) substitute

```math
\begin{aligned}
aD_A-xD_X&=a(p+w)-px-M_{AP}-M_{AW}+M_{PX}
\\ &\quad-e_{XX}-e_{XW}+e_{AZ}-e_{XZ},
\\ pD_P&=p(a+x)-M_{AP}-M_{PX}+e_{PP}+e_{PW}+e_{PZ}.
\end{aligned}
```

Using (3), the deductions on $`M_{AP},M_{AW},M_{PX},e_{XX}+e_{XW}`$ respectively have coefficients at least

```math
\gamma+\beta-\beta(2p+w)/a,\qquad
\gamma-\beta p/a,\qquad
\beta-\gamma,\qquad \gamma.
```

All are positive at the limit, the smallest exceeding $`0.018`$ by the [checked intervals](check.py). Choose $`\delta`$ small enough that (4) absorbs less than half the limiting minimum. Thus for some fixed $`\eta\gt0`$ the whole mean satisfies

```math
\int d\le F-\eta J+\int_Z \bigl(d+\gamma(d_A-d_X)+\beta d_P\bigr)+o(J+r). \tag{5}
```

Here $`d_A,d_X,d_P`$ inside the integral denote degrees into sets. Renormalizing the four masses by $`1-r`$ and using the scaling calculation gives $`F\le1/2-Kr+o(r)`$. As the integrand is bounded and the mean is at least $`1/2`$, (5) implies $`J=O(r)`$.

## Exceptional vertices cost strictly more than they contribute

If $`r\gt0`$ along a subsequence, (5) gives vertices in $`Z`$ with integrand at least $`K-o(1)`$. Take a further subsequence on which their degrees tend to $`b`$ and their degrees into the four classes tend to $`q_A,q_P,q_X,q_W`$. Each $`q_i`$ is between zero and its limiting class mass. Their sum is $`b`$. The number $`b`$ differs from all four prescribed degrees by at least $`\delta`$.

For each of $`AP,AW,PX`$, if both corresponding $`q_i`$ are positive, then $`b`$ plus the two indicated limiting degrees is at most $`y`$. Indeed $`J\to0`$, so the two neighborhoods see positive weight of edges between them. One can restrict both to vertices arbitrarily close to their limiting degrees and keep positive weight. For graphons choose the exceptional vertices outside the null set where the incident triangle restriction could fail.

Suppress subscripts zero on masses and coefficients. The limiting integrand is $`B=b+\gamma(q_A-q_X)+\beta q_P`$. We have $`0\lt\gamma\lt\beta`$ and $`\gamma\lt1`$. Each of the following strict inequalities uses (2).

* If $`b\lt D_X^0`$, then $`B\le(1+\gamma)b+(\beta-\gamma)p\lt K`$.
* If $`b\gt D_X^0`$ and $`q_A\gt0`$, then $`q_P=0`$. For $`b\lt D_W^0`$ we get $`B\le b+\gamma a\lt K`$. For $`b\gt D_W^0`$ we also have $`q_W=0`$, so $`B\le(1+\gamma)a+(1-\gamma)x=K`$. Equality requires $`b=a+x=D_P^0`$, excluded.
* If $`q_A=0`$, then $`b\le D_A^0`$. Otherwise one of $`q_P,q_X`$ vanishes by the $`PX`$ restriction, and $`b\le w+\max(p,x)\lt D_A^0`$. Thus $`b\lt D_A^0`$ and $`B\le(1-\gamma)b+(\beta+\gamma)p+\gamma w\lt K`$.

This contradicts the choice of vertices. Hence eventually $`r=0`$ and (5) forces $`J=0`$ and $`F=1/2`$. The masses are exactly the extremal ones. In (4) with no errors, both triangle sums are nonpositive after subtracting $`y`$, so equality forces both to vanish and the three discarded variances to vanish. The degree on $`P`$ is constant by the full and empty pairs. The four mean equations are now exactly the auxiliary equations above. This proves the asserted structure and the theorem.

## The balanced bipartite limit

There is also a simple exclusion near the other equality case. If a fraction $`l`$ of vertices have degree at most $`y/3`$, then the rest induce a triangle-free graph. Mantel's bound and the sum of degrees on the low side give

```math
\int d\le (1-l)^2/2+2ly/3.
```

This is at most $`1/2`$ for $`0\le l\le 2-4y/3`$. For graphons the same Mantel bound follows by integrating the degree-sum bound on adjacent pairs in the triangle-free restriction and using Cauchy–Schwarz. In particular distributions converging to a point mass at $`1/2`$ cannot yield counterexamples either.

**Remaining gap.** The proof does not show that an arbitrary counterexample must have its degree distribution near one of these two limits.
