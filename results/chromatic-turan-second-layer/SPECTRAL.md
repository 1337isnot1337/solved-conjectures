# Which graph has the largest eigenvalue?

Use the parameters and blocks of the [edge theorem](PROOF.md). In particular $`k\ge2`$, $`r\ge\lceil3k/2\rceil`$, $`a=\max(0,2k-r)`$, $`N=n-k`$, and $`n`$ is sufficiently large.

**Theorem.** The adjacency spectral maximizer is unique up to isomorphism. Take the proposed join with $`a`$ three-part blocks, $`k-2a`$ pentagons and $`r-2k+a`$ single parts. Start all $`r`$ parts at $`p=\lfloor N/r\rfloor`$ vertices. Enlarge $`N-rp`$ different parts by one, in the following order.

1. Enlarge the single parts first, if present.
2. Enlarge part one of each three-part block, then part three of each such block. The numbering uses the deleted edges in [Section 1](PROOF.md#1-three-building-blocks).
3. Enlarge the parts in pentagons, completing each pair before starting another.
4. Enlarge the middle parts of the three-part blocks.

All choices within these instructions are equivalent by permutations of identical blocks and the symmetry of a pentagon. The graph also maximizes the number of edges.

## 1. Expansion through the first size-dependent term

Set

```math
 c=(r-1)/r,\quad t=(r-2)/(r-1),\quad
 \alpha=k(r-2)t/r,\quad \eta_i=p_i-N/r.
```

By the [structure theorem](STRUCTURE.md) and [forest argument](PROOF.md), it suffices to compare graphs with $`k`$ exceptional vertices forming a clique, each adjacent to $`r-2`$ representative classes. All size deviations, numbers of singleton vertices and missing cross-edge counts are bounded. Write $`h_i`$ for the indicator that exception $`h`$ sees class $`T_i`$, so $`\sum_h h_i=w_i`$. Write $`j_h=d_U(h)-\sum_i h_i p_i`$, so $`\sum_h j_h=J`$. We show that the largest adjacency eigenvalue $`\lambda`$ is

```math
 \lambda=cN+\alpha+\frac{\beta}{N}+O(N^{-2}),
```

where

```math
 \boxed{\beta=-c\|\eta-tw\|^2+t^2\|w\|^2+2tJ-2M+kt^2(k-1-\alpha)-\alpha^2.}
```

Here the errors can be taken uniformly over any fixed finite list of descriptions. In particular we include the proposed joins with bounded size deviations.

Normalize the Perron vector by $`\sum_{v\in U}x_v=N`$, and put $`X_i=\sum_{v\in U_i}x_v`$. Initially $`\lambda=cN+O(1)`$ by the Turán upper bound and the regular induced subgraph, and all coordinates are bounded. Summing the eigenvalue equations within a part gives $`(\lambda+p_i)X_i=p_iN+O(N)`$, hence $`X_i=N/r+O(1)`$. Each regular coordinate is now $`1+O(N^{-1})`$ and each exceptional coordinate $`t+O(N^{-1})`$, by their individual equations. With $`P`$ the set of missing regular cross-edges, summing on $`U`$ gives the exact identity

```math
 \lambda N=cN^2-\sum_i\eta_i X_i-\sum_{uv\in P}(x_u+x_v)+\sum_h d_U(h)x_h.
```

This gives $`\lambda=cN+\alpha+O(N^{-1})`$. Return to the individual part sums, using that the only changes from the representative incidences involve boundedly many vertices. We obtain

```math
 \begin{aligned}
 (\lambda+p_i)X_i &=p_i(N+t w_i)+O(1),
 \\ X_i &=N/r+u_i+O(N^{-1}),\qquad
 u_i=c\eta_i+(t w_i-\alpha)/r.
 \end{aligned}
```

The equation at an exception then gives

```math
 x_h=t+\frac{\sum_i h_i u_i+j_h+t(k-1)-t\alpha}{cN}+O(N^{-2}).
```

Substitute in the sum on $`U`$. The coefficient is

```math
 \beta=-\eta\cdot u-2M+t w\cdot(\eta+u)+2tJ+kt^2(k-1-\alpha).
```

Using $`\sum_i w_i=k(r-2)`$ gives the boxed formula.

## 2. Why the proposed blocks win

First maximize the coefficient on the lattice $`\eta_i\in\mathbb Z-N/r`$, $`\sum\eta_i=0`$. We may allow every lattice point for an upper bound. For the proposed join maximizers of this coefficient are bounded and give admissible sizes at large order.

Recall $`A=\sum_i\binom{d_i}{2}`$ for forest degrees $`d_i=k-w_i`$. The vector $`w^0`$ of the proposed join is balanced, meaning its entries differ by at most one. Indeed the forest degrees are zero and one if $`a=0`$, and one and two if $`a\gt0`$. As $`\sum_i w_i`$ is fixed,

```math
 \|w\|^2-\|w^0\|^2=2(A-a).
```

By [the joint bound](PROOF.md#4-joint-optimization), using $`B\ge A`$ and $`E\ge a`$, the proposed join gains at least $`(4-t)(A-a)`$ in $`tJ-M`$.

To bound the rounding cost, balance $`w`$ by transferring one unit at a time from a large to a small entry differing by at least two. This takes at most $`A-a`$ transfers since each reduces squared norm by at least two. At each step, for a transfer vector $`v`$, move $`\eta`$ by the same vector with probability $`t`$, and by zero otherwise. The mean squared residual after the step is

```math
 \|\eta-tw\|^2+2t(1-t).
```

Thus a deterministic choice does at least as well as this mean. Permute the final coordinates to match $`w^0`$. The proposed join gains at least

```math
 \big(2(4-t)-2t^2-2ct(1-t)\big)(A-a)
```

in $`\beta`$. This is strictly positive for $`A\gt a`$. When $`A=a`$, equality requires $`B=a`$ and equality in the joint bound, so [rigidity](PROOF.md#5-rigidity-for-the-spectral-problem) forces the proposed join. All these comparisons at a fixed residue hold for sufficiently large orders since there are finitely many bounded descriptions and the errors are uniform.

It remains to minimize $`\|\eta-tw^0\|^2`$. Since the entries of $`tw^0`$ differ by less than one, two sizes differing by at least two can be improved by moving one vertex from the larger to the smaller. Among balanced sizes, a swap favors placing a larger part at a larger $`w^0_i`$. These conditions are sufficient by the same argument. In particular $`q_i=p_i+k-w_i^0`$ are balanced, so all the survivors maximize the number of edges. When single parts occur there are no three-part blocks. When three-part blocks occur, the middle parts have lower priority than all outer and pentagon parts.

## 3. Comparing the remaining ties

For a block $`H`$ with adjacency matrix $`A_H`$ put

```math
 R_H(\lambda)=\mathbf 1^T(\lambda I+\mathbf 1\mathbf 1^T-A_H)^{-1}\mathbf 1.
```

At the largest eigenvalue of the join we have $`\sum_H R_H(\lambda)=1`$. Indeed the matrix inside the inverse for the whole graph is block diagonal, and multiplying the Perron equation by the inverse gives this identity. These matrices are positive definite throughout $`\lambda=cN+O(1)`$ at large order. The regular diagonal blocks of $`\mathbf 1\mathbf 1^T-A_H`$ are all-ones matrices, and all remaining entries together have Frobenius norm $`O(\sqrt N)`$. Each $`R_H`$ is strictly decreasing there, by differentiating the inverse. Thus a larger sum at the same argument gives a larger root.

Only pentagon and three-part blocks with small middle parts need tie comparisons. Put

```math
 z=1/\lambda,\qquad g=p/(\lambda+p),\qquad b=1-g.
```

Here $`g\to1/r`$. Write $`P_S`$ for the value of $`R`$ on a pentagon with the parts in $`S`$ enlarged, and $`D_S`$ for the corresponding value on a three-part block. We abbreviate an empty subscript by 0 and a set of two indices by their concatenation.

The following four differences have the indicated first terms. The error in each line is of one higher order in $`z`$, uniformly near the limiting $`g`$.

```math
 \begin{aligned}
 P_{12}+P_0-P_1-P_2 &= 2b^4z^3+O(z^4),
 \\ D_1-D_0-P_1+P_0 &= b^2(4b-2g(1-2g))z^3+O(z^4),
 \\ D_1-D_3 &= 6b^2(1-g+g^2)z^4+O(z^5),
 \\ D_{13}+D_0-D_1-D_3 &= (2g-4)b^4z^4+O(z^5).
 \end{aligned}
```

For completeness, here is a finite matrix calculation of the coefficients. Use one cell of ordinary vertices per part, then one cell per mark, then the exceptions. Write $`K`$ for the symmetric matrix of nonadjacencies of cells, including ones on the diagonal. Let $`\Pi`$ be the diagonal projection onto ordinary cells. The cell size matrix is $`p\Pi+L`$, where $`L`$ is diagonal with ordinary entries $`\mathbf 1_{i\in S}`$ minus the number of marks in part $`i`$, and all other entries one.

Set $`u=p/\lambda`$. The quotient equation for the resolvent divided by $`z`$ is $`(I+K(u\Pi+zL))y=\mathbf 1`$, and $`R=\mathbf 1^T(u\Pi+zL)y`$. Since $`\Pi K\Pi=\Pi`$,

```math
 (I+uK\Pi)^{-1}=I-gK\Pi,\qquad
 v=(I-gK\Pi)\mathbf 1,\qquad W=K-gK\Pi K.
```

Subtracting the constant term in $`R`$ gives $`zv^TLy`$, and $`y=(I+zWL)^{-1}v`$. The coefficient of $`z^j`$ for $`j\ge1`$ is therefore

```math
 v^T L(-WL)^{j-1}v.
```

The constant term is the number of ordinary cells times $`g`$, so it cancels. For the pentagon take ordinary cells, marks in part order and the apex. For the three-part block use ordinary cells followed by $`b_1,a_2,b_2,c_2,a_3,b_3,x,y`$. Substitution of the nonedges of [the blocks](PROOF.md#1-three-building-blocks) gives the four lines above. The [integer calculation](verify.py) checks the coefficients, including lower-order zeros, by evaluating at six distinct integers $`g`$. This proves the polynomial identities since the degree is at most $`j+1\le5`$. The inverse has a convergent expansion uniformly for bounded $`g`$ and sufficiently small $`z`$.

## 4. Reading the comparisons

For $`0\lt g\le1/3`$, we have $`4b-2g(1-2g)\gt 2b^2`$, since the difference is $`2(1-g+g^2)`$. Thus even the larger of the two marginal gains in a pentagon loses to either outer marginal gain in a three-part block, by the first two lines and the higher orders in the other two. The strict inequalities persist near the limit.

Within the three-part blocks, the third line favors part one over part three when only one is enlarged. The negative fourth line favors spreading two enlargements over two blocks, since $`2D_1\gt D_{13}+D_0`$. Therefore every block gets part one enlarged before any gets both outer parts enlarged. Within pentagons the positive first line favors completing pairs. If middle parts are reached all other parts are already large. This leaves a single isomorphism type and proves the theorem.
