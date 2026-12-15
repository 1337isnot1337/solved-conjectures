# Product tests of growing order and the graph spectrum

[Issue 2450](https://github.com/1337isnot1337/solved-conjectures/issues/2450) · [ProofAtlas 275](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-computability-of-the-shannon-capacity-of-finite-graphs) · 14 December 2026

If one sequence passes [every binary split](ALL-SPLITS.md) with auxiliary orders tending to infinity, a single spectral point must evaluate every member at the corresponding power of the growth rate. For separate finite lists of tests we describe the possible normalized counts by a rational polytope and derive a criterion for an upper bound on capacity. There is no effective stopping rule here.

## Statements

Use finite simple graphs, strong product (written by juxtaposition), disjoint union $`+`$, unit $`1=K_1`$ and independence number $`\alpha`$. All inputs are nonempty unless specified. A cohomomorphism preserves distinct nonadjacent pairs. A spectral point is an isomorphism-invariant, nonnegative real function on graphs that sends $`1`$ to one, is monotone under cohomomorphisms, is additive on disjoint unions and is multiplicative on strong products. Put

```math
p_Y(B)=\alpha(YB),\qquad q_Y(B)=p_Y(B)/\alpha(Y).
```

**Theorem (one sequence).** Suppose $`X_1=G`$, $`|V(X_n)|=|V(G)|^n`$, and $`b(n)`$ are positive integers tending to infinity. Suppose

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

**Capacity consequence.** For a positive rational $`r`$,

```math
\Theta(G)\le r
\quad\Longleftrightarrow\quad
\text{for every }m\ge1\text{ there is a finite }Y
\text{ with }\alpha(YGB)\le r\alpha(YB)
\text{ for every }|V(B)|\le m.
\tag{4}
```

For fixed $`G,r,m`$ the right-hand test is decidable by rational linear programming. Indeed the simultaneous finite profiles below form a rational polytope after closure, and **every rational point is attained**. If $`P(G)>\Theta(G)`$, the witnesses for (4) with $`r\lt P(G)`$ necessarily grow. We give a quantitative bound at the end.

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

## Finite profiles

Fix a finite list $`B_1,\ldots,B_s`$ including $`B_1=1`$. For each pair $`(j,v)`$ with $`v\in V(B_j)`$ introduce a nonnegative weight $`x_{jv}`$ with $`x_{11}=1`$, labeling the unique vertex of the unit by 1. Define

```math
z_j=\sum_v x_{jv}.
```

Use a template $`D`$ on the pairs $`(j,v)`$, with all edges between different groups and with the complement of $`B_j`$ inside group $`j`$. For every $`l`$ and every independent set $`S`$ of $`D B_l`$ impose

```math
\sum_{j,v} x_{jv}\, |S_{jv}| \le z_l,\qquad
S_{jv}=\{w:((j,v),w)\in S\}.
\tag{5}
```

All the weights are at most one by using singletons for $`l=1`$. This is a bounded rational system. Write $`Q`$ for its projection on the $`z`$ coordinates.

The vector $`(q_Y(B_j))_j`$ belongs to $`Q`$. In a maximum code in $`YB_j`$ let $`A_{jv}`$ be the fiber over $`v`$, and set $`x_{jv}=|A_{jv}|/\alpha(Y)`$. Then the rectangles $`A_{jv}\times S_{jv}`$ form a disjoint independent union in $`YB_l`$. Indeed, fibers of $`S`$ over adjacent template vertices are disjoint and mutually nonadjacent. Over distinct nonadjacent template vertices, it is the $`A`$ fibers that have this property because the two $`B_j`$ vertices are adjacent.

Conversely take rational feasible weights and multiply by a common denominator $`K`$. Replace each template vertex by $`Kx_{jv}`$ independent copies and put in complete bipartite adjacency for every template edge. Call the result $`Y`$. For each $`l`$ there is a code of size $`Kz_l`$ in $`YB_l`$ pairing every copy in group $`l`$ with its label. No code can be larger. For each template vertex choose the copy with the largest fiber in the code. The selected fibers form a code on $`D B_l`$, using empty fibers for zero multiplicities. Now (5) bounds the original code by $`Kz_l`$. In particular $`\alpha(Y)=K`$.

Every rational point of $`Q`$ has a rational lift by rational linear programming. Since rational points are dense in this polytope, $`Q`$ is precisely the closure of the finite profiles. There is a useful size bound even without a rational lift. At any real feasible point and any positive integer $`K`$, use $`\lfloor Kx_{jv}\rfloor`$ copies instead. The same upper bound and diagonal code give

```math
\alpha(Y)=K,\qquad
0\le z_l-q_Y(B_l)\le |V(B_l)|/K,\qquad
|V(Y)|\le K\sum_j |V(B_j)|.
\tag{6}
```

## A finite test for each order cap

Take the unit and all tests through order $`m`$ up to isomorphism, together with their products with $`G`$. On their polytope $`Q`$ the minimum of $`\max_B z_{GB}/z_B`$ exists because $`z_B\ge 1`$. By the closure just proved this minimum is the infimum $`s_m`$ over finite witnesses in [Finite witnesses, equations (1) and (2)](FINITE-CERTIFICATES.md). The disjoint-union identity there gives $`s_m\le\Theta(G)`$ independently of (4).

If $`\Theta(G)\le r`$, the inequalities $`z_{GB}\le r z_B`$ are therefore feasible on $`Q`$. Since $`r`$ is rational, there is a rational feasible point. The template construction gives an actual finite $`Y`$ realizing it. Conversely take $`m`$ large enough to test $`1,G,\ldots,G^{k-1}`$. Iteration gives $`\alpha(G^k)\le q_Y(G^k)\le r^k`$. This works at each $`k`$ and proves (4).

There is an explicit obstruction to bounded witness size. Write $`P=P(G)`$ and let $`D_0`$ clear denominators in an optimal fractional independent weighting of $`G`$. The [weighted complements](PRODUCT-TESTS.md) give $`Z_k`$ of order $`(D_0 P)^k`$ with $`\alpha(Z_k)=D_0^k`$ and $`\alpha(G^k Z_k)=(D_0 P)^k`$. Take $`m`$ large enough to test $`G^j Z_k`$ for $`0\le j\lt k`$. Iterating the inequalities of (4) gives

```math
\alpha(Y)(D_0 P)^k
\le\alpha(Y G^k Z_k)\le r^k\alpha(Y Z_k)\le r^k P(Y)D_0^k.
```

Thus $`P(Y)/\alpha(Y)\ge(P/r)^k`$. The regime of interest, $`\Theta(G)\le r\lt P(G)`$, necessarily uses larger and larger witnesses. The individual LPs supply finite obstructions to an upper bound, with no known way here of certifying that **all** of them will pass. In particular (4) does not settle the [exact graph problem of Boche and Deppe](https://arxiv.org/html/2010.06873v3).
