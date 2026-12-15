# Product tests of growing order and the graph spectrum

[Issue 2450](https://github.com/1337isnot1337/solved-conjectures/issues/2450) · [ProofAtlas 275](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-computability-of-the-shannon-capacity-of-finite-graphs) · 14 December 2026

**Research theorem.** Suppose one sequence of graphs passes [all binary splits](ALL-SPLITS.md) and the allowed auxiliary order tends to infinity, however slowly. A single spectral point must evaluate every member at the corresponding power of the growth rate. We also give a converse for a different requirement, where a fresh auxiliary graph may be chosen for each finite list of tests. It gives a characterization of Shannon capacity by integer inequalities on finite graphs. We do not obtain an effective stopping rule.

## Statements

Use finite simple graphs, strong product (written by juxtaposition), disjoint union $`+`$, unit $`1=K_1`$ and independence number $`\alpha`$. All inputs are nonempty unless specified. A cohomomorphism preserves distinct nonadjacent pairs. A spectral point is an isomorphism-invariant, nonnegative real function on graphs that sends $`1`$ to one, is monotone under cohomomorphisms, is additive on disjoint unions and is multiplicative on strong products. Put

```math
p_Y(B)=\alpha(YB),\qquad q_Y(B)=p_Y(B)/\alpha(Y).
```

**Theorem 1 (one sequence).** Suppose $`X_1=G`$, $`|V(X_n)|=|V(G)|^n`$, and $`b(n)`$ are positive integers tending to infinity. Suppose

```math
p_{X_{i+j}}(B)=p_{X_i X_j}(B)
\quad\text{for }i,j\ge1,\quad |V(B)|\le b(i+j).
\tag{1}
```

Then $`L=\lim_n\alpha(X_n)^{1/n}`$ exists, and there is a spectral point $`f`$ such that

```math
f(X_i)=L^i\quad(i\ge1).
\tag{2}
```

There is also a quantitative restriction on **each** late witness. Write
$`P(H)`$ for the fractional clique-cover number. For every $`k`$ such that
$`b(n+j)\ge |V(G)|^{k-j}`$ for $`1\le j\le k`$,

```math
\frac{P(X_n)}{\alpha(X_n)}
\ \ge\ \frac{\alpha(X_k)}{\alpha(G^k)} .
\tag{3}
```

Consequently if $`L>\Theta(G)`$ the left side tends to infinity. In particular the witnesses in [the bounded-order construction](ALL-SPLITS.md), which have constant ratio, cannot persist at any diverging order cap.

**Theorem 2 (separate witnesses).** Take any finite or countable list of graphs $`H_i`$ and positive reals $`r_i`$. The following conditions are equivalent.

1. One spectral point satisfies $`f(H_i)=r_i`$ for all $`i`$.
2. For every finite set of indices, every finite list of test graphs $`B`$ and every $`\epsilon>0`$, a single finite graph $`Y`$ satisfies, simultaneously on the lists,

```math
|p_Y(H_i B)-r_i p_Y(B)|\le\epsilon\alpha(Y).
\tag{4}
```

If all $`r_i`$ are rational, one may require **exact equality** instead of (4). The graph $`Y`$ can depend on both lists. Applied with $`H_i=X_i`$ and $`r_i=L^i`$, this characterizes (2). There is no assertion that these separate witnesses are the members of a sequence as in (1).

**Capacity consequence.** For a positive rational $`r`$,

```math
\Theta(G)\le r
\quad\Longleftrightarrow\quad
\text{for every }m\ge1\text{ there is a finite }Y
\text{ with }\alpha(YGB)\le r\alpha(YB)
\text{ for every }|V(B)|\le m.
\tag{5}
```

For fixed $`G,r,m`$ the right-hand test is decidable by rational linear programming. Indeed the simultaneous finite profiles below form a rational polytope after closure, and **every rational point is attained**. If $`P(G)>\Theta(G)`$, the witnesses for (5) with $`r\lt P(G)`$ necessarily grow. We give a quantitative bound at the end.

## Obtaining one common spectral point

A state is a normalized, additive, cohomomorphism-monotone function on finite graphs. Multiplicativity is not part of this definition. Every state $`F`$ satisfies

```math
1\le F(B)\le |V(B)|
```

by comparison to one vertex and to an edgeless graph. States vanish on the empty graph. They form a compact space for pointwise convergence by closedness in a countable product of compact intervals. In particular every sequence has a convergent subsequence. Each $`q_Y`$ is a state since strong multiplication preserves cohomomorphisms and distributes over disjoint unions.

Here is an averaging observation. Suppose $`F_n`$ are nonnegative additive monotone functions with $`a_n=F_n(1)\ge 1`$ and $`L=\limsup a_n^{1/n}\lt\infty`$. If for fixed $`H,d`$ and each fixed $`B`$ one has

```math
F_n(HB)=F_{n+d}(B)
```

for all sufficiently large $`n`$ (depending on the data), there is a limiting state satisfying $`F(HB)=L^d F(B)`$. The same limiting state works for **every** such identity.

To see this, let $`\eta`$ decrease to zero and choose arbitrarily large $`N`$ with $`a_N/L^N\ge e^{-\eta N/2}`$, taking $`\eta N\to\infty`$. Average by forming

```math
U(B)=\sum_{n\ge1} e^{-\eta |n-N|} L^{-n} F_n(B),
\qquad F^{(\eta)}(B)=U(B)/U(1).
```

Convergence follows from the limsup and $`F_n(B)\le |V(B)|a_n`$. Each fixed initial segment has vanishing relative contribution since $`U(1)\ge e^{-\eta N/2}`$. After discarding such segments and shifting by $`d`$, the ratio of the exponential weights lies between $`e^{-\eta d}`$ and $`e^{\eta d}`$. The powers of $`L`$ give a factor $`L^d`$. Thus every subsequential limit has the stated property.

Now any state obeying one or more identities $`F(HB)=r_H F(B)`$ for all $`B`$ can be replaced by a spectral point obeying the same identities. Enumerate all nonempty graphs. To impose the next graph $`A`$ as an additional multiplier, apply the observation to $`F_n(B)=F(A^n B)`$ with $`H=A,d=1`$. Each existing identity survives the normalized averages and limits by commutativity. The new multiplier is the new state's value at $`A`$. The sets of states obeying the original identities and multiplicativity in the first $`j`$ graphs are closed, nonempty and nested. Compactness gives the claim.

For (1), the sequence $`a_n=\alpha(X_n)`$ is supermultiplicative by the one-vertex test, and is bounded by $`|V(G)|^n`$. Its root limit exists. Apply the observation to $`F_n=p_{X_n}`$ with $`H=X_i,d=i`$. The tests grow, so each fixed $`B`$ eventually qualifies. Then impose all the remaining multipliers as above. This proves (2). For (3), successively split off one $`G`$ at a time using the indicated test orders. This gives

```math
\alpha(X_n)\alpha(X_k)
\le \alpha(X_{n+k})=\alpha(X_n G^k)
\le P(X_n)\alpha(G^k),
```

where the last inequality sums a fractional clique cover, as in [the product argument](PRODUCT-TESTS.md). For each fixed $`k`$ this holds eventually, proving divergence when the root limits differ.

Similarly (4) implies the prescribed spectral values by taking a limit of $`q_Y`$ on increasing finite lists exhausting the data with errors tending to zero, then imposing the remaining multipliers.

## Finite profiles

Fix a finite list $`B_1,\ldots,B_s`$ including $`B_1=1`$. For each pair $`(j,v)`$ with $`v\in V(B_j)`$ introduce a nonnegative weight $`x_{jv}`$ with $`x_{11}=1`$, labeling the unique vertex of the unit by 1. Define

```math
z_j=\sum_v x_{jv}.
```

Use a template $`D`$ on the pairs $`(j,v)`$, with all edges between different groups and with the complement of $`B_j`$ inside group $`j`$. For every $`l`$ and every independent set $`S`$ of $`D B_l`$ impose

```math
\sum_{j,v} x_{jv}\, |S_{jv}| \le z_l,\qquad
S_{jv}=\{w:((j,v),w)\in S\}.
\tag{6}
```

All the weights are at most one by using singletons for $`l=1`$. This is a bounded rational system. Write $`Q`$ for its projection on the $`z`$ coordinates.

The vector $`(q_Y(B_j))_j`$ belongs to $`Q`$. In a maximum code in $`YB_j`$ let $`A_{jv}`$ be the fiber over $`v`$, and set $`x_{jv}=|A_{jv}|/\alpha(Y)`$. Then the rectangles $`A_{jv}\times S_{jv}`$ form a disjoint independent union in $`YB_l`$. Indeed, fibers of $`S`$ over adjacent template vertices are disjoint and mutually nonadjacent. Over distinct nonadjacent template vertices, it is the $`A`$ fibers that have this property because the two $`B_j`$ vertices are adjacent.

Conversely take rational feasible weights and multiply by a common denominator $`K`$. Replace each template vertex by $`Kx_{jv}`$ independent copies and put in complete bipartite adjacency for every template edge. Call the result $`Y`$. For each $`l`$ there is a code of size $`Kz_l`$ in $`YB_l`$ pairing every copy in group $`l`$ with its label. No code can be larger. For each template vertex choose the copy with the largest fiber in the code. The selected fibers form a code on $`D B_l`$, using empty fibers for zero multiplicities. Now (6) bounds the original code by $`Kz_l`$. In particular $`\alpha(Y)=K`$.

Every rational point of $`Q`$ has a rational lift by rational linear programming. Since rational points are dense in this polytope, $`Q`$ is precisely the closure of the finite profiles. There is a useful size bound even without a rational lift. At any real feasible point and any positive integer $`K`$, use $`\lfloor Kx_{jv}\rfloor`$ copies instead. The same upper bound and diagonal code give

```math
\alpha(Y)=K,\qquad
0\le z_l-q_Y(B_l)\le |V(B_l)|/K,\qquad
|V(Y)|\le K\sum_j |V(B_j)|.
\tag{7}
```

## Why the polytope contains spectral values

The following comparison uses the weighted complement and linear programming duality of [Alipour, Gohari and Taziki, *On the Ratio of Shannon Numbers of Graphs*](https://arxiv.org/abs/2307.06155). We give the argument for arbitrary spectral points.

Suppose $`p_Y(A)\le p_Y(B)`$ for every $`Y`$. Then $`f(A)\le f(B)`$ for every spectral point $`f`$. We may assume $`A,B`$ nonempty. For every probability distribution $`w`$ on $`V(A)`$ we have

```math
\max_{S\text{ independent in }\overline A B}\ \sum_{v\in V(A)} w_v |S_v| \ge 1 .
```

For rational weights use the independent copies construction on $`\overline A`$ alone with multiplicities $`Kw_v`$. The diagonal code with $`A`$ has size $`K`$. Thus there is a code of at least that size with $`B`$, and selecting the largest fiber per group gives the claim. Real weights follow by continuity.

By finite minimax there is a distribution on these $`S`$ with $`\mathbb E |S_v|\ge1`$ at every vertex. For each $`S`$ form $`A_S`$ by replacing the vertices of **$`A`$** by $`|S_v|`$ independent copies. Map those copies to the corresponding elements of $`S_v`$. This is a cohomomorphism to $`B`$ because nonadjacent distinct vertices of $`A`$ are adjacent in its complement.

Approximate the distribution by a rational one with common denominator $`d`$ and all expectations at least $`1-\delta`$, where $`0\lt\delta\lt1`$. The disjoint union of the resulting $`d`$ graphs $`A_S`$ admits a cohomomorphism from $`\lfloor d(1-\delta)\rfloor`$ independent copies per vertex of $`A`$, with complete adjacency between groups for edges of $`A`$. Simply inject each group into its available copies across the disjoint union. This last source graph is $`A`$ times the edgeless graph of that order. Therefore

```math
\lfloor d(1-\delta)\rfloor f(A)\le d f(B).
```

Take arbitrarily large multiples of the denominator and let $`\delta`$ decrease to zero.

If $`(f(B_j))_j`$ lay outside $`Q`$, strict separation from the compact polytope would give a separating linear form with integer coefficients after approximation and scaling. Absorb the constant using $`z_1=1`$. Moving negative terms to the other side and taking disjoint unions gives graphs $`A,B`$ with $`p_Y(A)\le p_Y(B)`$ for every $`Y`$ but $`f(A)>f(B)`$, a contradiction. We may add one isolated vertex to both sides to keep both nonempty.

Apply this inclusion to a test list enlarged by the products $`H_i B`$ in (4). Approximation by (7) proves the converse of Theorem 2. For rational $`r_i`$ impose $`z_{H_i B}=r_i z_B`$ on the enlarged polytope. The resulting nonempty rational polytope has a rational point, giving exact simultaneous realization.

## A finite test for each order cap

By [Zuiddam, Theorem 1.1](https://arxiv.org/pdf/1807.00169), Shannon capacity is the minimum value at $`G`$ of a spectral point. If it is at most $`r`$, take a minimizing point and impose $`z_{GB}\le r z_B`$ on the list of all tests through order $`m`$ and their products with $`G`$. The same rational-polytope argument proves the forward direction of (5). Conversely take $`m`$ large enough to test $`1,G,\ldots,G^{k-1}`$. Iteration gives $`\alpha(G^k)\le q_Y(G^k)\le r^k`$. This works at each $`k`$ and proves (5).

There is an explicit obstruction to bounded witness size. Write $`P=P(G)`$ and let $`D_0`$ clear denominators in an optimal fractional independent weighting of $`G`$. The [weighted complements](PRODUCT-TESTS.md) give $`Z_k`$ of order $`(D_0 P)^k`$ with $`\alpha(Z_k)=D_0^k`$ and $`\alpha(G^k Z_k)=(D_0 P)^k`$. Take $`m`$ large enough to test $`G^j Z_k`$ for $`0\le j\lt k`$. Iterating the inequalities of (5) gives

```math
\alpha(Y)(D_0 P)^k
\le\alpha(Y G^k Z_k)\le r^k\alpha(Y Z_k)\le r^k P(Y)D_0^k.
```

Thus $`P(Y)/\alpha(Y)\ge(P/r)^k`$. The regime of interest, $`\Theta(G)\le r\lt P(G)`$, necessarily uses larger and larger witnesses. The individual LPs supply finite obstructions to an upper bound, with no known way here of certifying that **all** of them will pass. In particular (5) does not settle the [exact graph problem of Boche and Deppe](https://arxiv.org/html/2010.06873v3).

Written argument by OpenAI Codex for Cinna Davis's project, batch `afeee1e96e` worker 1. Author checks only, with no independent review or Lean verification.
