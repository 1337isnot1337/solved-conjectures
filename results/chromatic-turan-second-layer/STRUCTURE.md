# Effective structure of the spectral maximizers

Fix integers $`s\gt r\ge2`$. Write $`c=(r-1)/r`$. We consider simple $`K_{r+1}`$-free graphs on $`n`$ vertices of chromatic number at least $`s`$. Write $`\rho`$ for the largest eigenvalue of the adjacency matrix.

**Theorem.** There is an algorithm taking $`r,s`$ alone that produces a threshold and, for each residue of $`n`$ modulo $`r`$, a finite list describing **all** graphs maximizing $`\rho`$ above the threshold. Each description is a fixed graph with an ordered $`r`$-clique. Replace vertex $`i`$ of the clique by an independent set of size $`\lfloor n/r\rfloor+b_i`$ for a fixed integer $`b_i`$. Preserve every adjacency between classes. The maximum satisfies

```math
 \max\rho=cn-\frac{W_*}{r(r-1)}+O_{r,s}(1/n).
```

Here $`W_*`$ is the minimum, over admissible graphs of arbitrary finite order with a distinguished $`r`$-clique $`C`$, of

```math
 W=\sum_v ((r-1)^2-k_v^2),\qquad k_v=|N(v)\cap C|.
```

For use in the [edge calculation](PROOF.md) we simultaneously obtain a description of **at least one** edge maximizer with the same bounded form and with minimum cost $`L_*`$ for $`L=\sum_v(r-1-k_v)`$. In particular

```math
 \max e=cn^2/2-(n/r)L_*+O_{r,s}(1).
```

The edge asymptotic, the bounded edge structure and the existence of an edge algorithm are due to earlier work. See [the source discussion](PRIOR.md). The [finite reductions](FINITE.md) supply the cost witnesses and all quantitative twin estimates used below.

## 1. Repeated neighborhoods

Take any spectral maximizer. For the edge version choose among the edge maximizers one maximizing the sum of squares of the sizes of its twin classes. Twins have equal open neighborhoods, so each class is independent. A repeated class is one of size at least two.

A spectral maximizer is connected. Otherwise we can connect components by bridges, preserving both constraints and strictly increasing the spectral radius by Perron–Frobenius. In either optimization the graph is saturated, since adding an edge preserves the chromatic lower bound and strictly improves the objective whenever allowed.

Distinct repeated classes are completely joined. Indeed suppose two are nonadjacent and take representatives $`a,b`$. Delete $`a`$ and replace it by a twin of $`b`$. Deleting a duplicate preserves chromatic number, since its color can be copied back. Duplicating a vertex preserves the clique constraint. For a positive unit Perron vector $`x`$ the Rayleigh quotient changes by

```math
 2\rho x_a(x_b-x_a).
```

We can swap the roles to make this nonnegative. In case of equality the old vector cannot be a maximizing eigenvector of the new graph, since its eigenvalue equation changes at a vertex distinguishing the two classes. This proves strict improvement. For edges the same two moves first force equal degrees. Moving a vertex from the smaller class into the larger then strictly increases the secondary objective, since no other class splits.

Thus there are at most $`r`$ repeated classes. To see that they cover almost all vertices, take any fixed admissible witness of order $`h`$, and form the disjoint union with a balanced complete $`r`$-partite graph on $`n-h`$ vertices. For $`A=h+r`$ and large $`n`$ this gives $`\rho\ge cn-A`$ in the spectral problem by average degree on the large component, and $`e\ge cn^2/2-An`$ in the edge problem.

The latter edge estimate holds for the spectral maximizer too. For a nonnegative unit Perron vector, Cauchy–Schwarz gives

```math
 \rho^2\le 4e\sum_{uv\in E}x_u^2x_v^2\le 2ce.
```

For the last inequality, among nonnegative weights summing to one maximize the sum of products on edges with minimum support. If two supported vertices are nonadjacent, combining their weights at the one with larger neighboring weight sum does at least as well. Thus the support is a clique, and Cauchy–Schwarz gives the bound $`c/2`$. This also gives $`\rho\le cn`$ by the Turán bound.

By the [initial density estimate](FINITE.md#initial-density-estimate) the number $`u`$ of singleton vertices is $`o(n)`$ with computable thresholds. Pad the repeated class sizes by zeros to obtain $`t_1,\ldots,t_r`$. Counting edges inside their union and bounding the remaining edges by $`un`$ gives

```math
 \sum_i (t_i-n/r)^2\le 2An+2un+u^2.
```

Consequently there are exactly $`r`$ repeated classes $`T_i`$, each of size $`n/r+o(n)`$. Choose $`C`$ to contain one representative of each.

## 2. The remaining vertices

Let $`U_i`$ consist of vertices adjacent to all representatives except the one in position $`i`$. It contains $`T_i`$ and is independent since an edge inside would extend by the other $`r-1`$ representatives. Write $`U=\bigcup_i U_i`$, $`F=V(G)\setminus U`$, $`f=|F|`$, $`N=n-f`$ and

```math
 m=|U\setminus\bigcup_i T_i|,\quad
 p_i=|U_i|=N/r+d_i,\quad V=\sum_i d_i^2.
```

Write $`M`$ for the number of absent cross-edges between the $`U_i`$. Both endpoints of each such pair are among the $`m`$ singletons in $`U`$. A vertex $`a\in F`$ meets exactly $`k_a\le r-2`$ repeated classes and sees each of them in full.

In particular $`f`$ is bounded. Take $`\delta=1/(1000r^3)`$ and take $`n`$ large enough that $`u`$ and all $`|t_i-n/r|`$ are at most $`\delta n`$. Counting edges within $`U`$, from $`F`$ to $`U`$, and within $`F`$ gives

```math
 e\le cN^2/2+ f\big((r-2)n/r+(r-1)\delta n\big)+ f^2/2
 \le cn^2/2-fn/(2r).
```

Hence $`f\le F_0=2rA`$. Define $`a_i`$ for each $`a\in F`$ to be the indicator that $`a`$ sees $`T_i`$, so that $`\sum_i a_i=k_a`$.

## 3. A cost bound with a penalty for defects

Put $`K=100r(A+F_0+1)^2`$. We claim that the selected maximizers satisfy, for the appropriate objective,

```math
 \begin{aligned}
 e &\le cn^2/2-(n/r)L-(V+M)/50+K(m+1),
 \\ \rho &\le cn-W/[r(r-1)]+\big(-(V+M)/50+K(m+1)\big)/N.
 \end{aligned}
```

For edges the exact count inside $`U`$ is $`cN^2/2-V/2-M`$. Each $`a`$ has degree into $`U`$ differing from $`k_aN/r+\sum_i a_i d_i`$ by at most $`m`$. Use $`f\sqrt{rV}\le V/4+rf^2`$ and $`e(F)\le f^2/2`$ to get the first bound.

For the spectral bound normalize the Perron vector so that $`\sum_{v\in U}x_v=N`$. All coordinates are at most three for large $`n`$, since $`\rho\max x\le N+f\max x`$. Put

```math
 z_v=x_v-1\quad(v\in U),\qquad
 X_i=\sum_{v\in U_i}x_v=N/r+D_i.
```

We have $`(\rho+p_i)X_i\le p_i(N+3f)`$. Since eventually $`p_i\le 3N/5`$ and $`\rho\ge N/3`$, we have $`X_i\le 3N/4`$ for large $`n`$. For $`v\in U_i`$ it follows that $`\rho x_v\ge N-X_i-3m`$, so $`x_v\ge 1/10`$ using $`m\le\delta n`$, $`f\le F_0`$ and $`\rho\le n`$.

Let $`S_a`$ be the sum of coordinates over neighbors of $`a`$ in $`U`$. Writing $`P`$ for the missing pairs counted by $`M`$, expand the quadratic form exactly to get

```math
 \begin{aligned}
 (\rho-cN)N={}&-\sum_i D_i^2-\rho\sum_{v\in U} z_v^2
     -2\sum_{vw\in P}x_vx_w
 \\ &+\sum_{a\in F}(2x_aS_a-\rho x_a^2)
      +2\sum_{ab\in E(F)}x_ax_b.
 \end{aligned}
```

The normalization gives $`\sum z_v=0`$. Also

```math
 \left|S_a-k_aN/r-\sum_i a_iD_i\right|\le3m.
```

Put $`\tau_a=k_a/(r-1)`$. Completing the square gives

```math
 2x_a k_aN/r-\rho x_a^2
 =cN\tau_a^2-cN(x_a-\tau_a)^2-(\rho-cN)x_a^2.
```

Use $`|\rho-cN|\le A+f`$. The mixed term involving $`D`$ is at most

```math
 6f\sqrt{r}\,\|D\|\le \|D\|^2/2+18rf^2.
```

The other upper errors are at most $`18fm+9f(A+f)+9f^2`$. Since $`D_i=d_i+\sum_{v\in U_i}z_v`$,

```math
 V\le 2\|D\|^2+2N\|z\|^2.
```

Thus the remaining negative terms pay at least $`V/6+M/50`$. Dividing by $`N`$ and using $`cN+c\sum_a\tau_a^2=cn-W/[r(r-1)]`$ proves the claim.

## 4. Comparison witnesses and a uniform bound

Take a fixed minimizing witness for each cost from the [finite cost test](FINITE.md#finding-the-best-leading-cost). Enlarge its distinguished clique by twins so that the $`p_i`$ are balanced. For all sufficiently large orders this keeps each class nonempty and preserves both admissibility and cost. Here and just for these comparisons the classes used are the enlarged representatives. There are constantly many vertices outside them. Thus $`V,M`$ and the exceptional degree errors are bounded.

Counting edges directly gives a lower bound of $`cn^2/2-(n/r)L_*-C_0`$. In the spectral problem take the trial vector equal to one on $`U`$ and $`\tau_a`$ on $`F`$. With $`J=\sum_a\tau_a^2`$, its Rayleigh quotient is

```math
 \frac{cN^2+2cNJ+O(1)}{N+J}
 = cN+cJ+O(1/n)
 = cn-W_*/[r(r-1)]+O(1/n).
```

We may bound the last error by $`C_0/n`$ in absolute value, increasing $`C_0`$ if needed. All constants and starting orders here can be computed. For each residue modulo $`r`$, these edge counts are quadratic polynomials and these quotients are ratios of a quadratic to a linear polynomial, read directly from the two finite witnesses.

Comparison with Section 3 gives in both problems

```math
 V+M\le H(m+1),\qquad H=50(K+C_0+1).
```

The term involving the difference of costs can be dropped because the costs for our graphs are at least their respective minima. If $`m\ge1`$, at most $`m/2`$ of the $`m`$ singletons in $`U`$ have more than $`\lceil 8H\rceil`$ missing cross-neighbors, by summing list sizes to $`2M\le4Hm`$. The [list bound](FINITE.md#bounding-the-number-of-distinct-neighborhoods), now with discarded set $`F`$, gives

```math
 m\le 2 B(r,F_0,\lceil 8H\rceil).
```

Thus $`m,V,M`$ are bounded by computable constants. The cost differences must vanish for large $`n`$, since they are integers and a positive gap would cost at least $`n/r`$ edges or $`1/(r(r-1))`$ in spectral radius. This proves the asymptotic assertions and bounds $`|t_i-\lfloor n/r\rfloor|`$ by $`1+f+m+\sqrt V`$.

## 5. Determining the eventual winners

All uses of large order thus far can be made effective by the given inequalities. For the first singleton estimate, choose $`u/n`$ small enough that the bound on the squared deviations in Section 1 implies the chosen $`\delta`$ bound, then use the displayed estimate in the initial density argument. All subsequent order conditions use explicit inequalities and the fixed witnesses.

Retain one representative in each $`T_i`$ and all other vertices outside the repeated classes. Enumerate all graphs up to the resulting order bound $`r+f+m`$, with a distinguished ordered clique, and all integer offsets in the bound of Section 4. Restrict to admissible graphs and total size $`n`$ after expansion. These are finite tests independent of $`n`$ on each residue, once all sizes are positive. Indeed the expansion contains its base and retracts to it. Extra descriptions in this enumeration are harmless because they too give admissible competitors.

For each such description the adjacency quotient has entry in position $`i,j`$ equal to the size of class $`j`$ when the base has edge $`ij`$, and zero otherwise. Singleton vertices are classes of size one. Its largest eigenvalue is the desired spectral radius. The full adjacency matrix is zero on vectors summing to zero in each class, while the quotient acts on vectors constant within classes. The quotient is similar to a symmetric matrix by diagonal scaling with the square roots of class sizes.

Write $`n=ra+b`$ with the residue $`b`$ fixed. Each quotient characteristic polynomial has integer coefficients polynomial in $`a`$. The comparison of two largest real roots for real $`a`$ with positive class sizes is a first-order condition over the reals. For example, require each value to be a root with no greater real root, then compare the two values. Effective real quantifier elimination gives a Boolean combination of univariate sign conditions. Beyond a computable bound on the real zeros of the nonzero polynomials these signs are constant, including any persistent ties. This gives the asserted finite list and threshold. Edge comparisons only require comparing quadratic polynomials.

The algorithm is an existence result with very large bounds. The explicit winners at $`s=r+2`$ below are obtained by direct optimization.
