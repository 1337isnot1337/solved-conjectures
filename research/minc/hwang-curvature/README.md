# Hwang's strict convexity conjecture in all sufficiently large orders

**Partial theorem, 12 December 2026.** There exists an absolute $N$ such that for every $n\ge N$ and every nonnegative doubly stochastic $A\ne J$ of order $n$, where $J_{ij}=1/n$,

```math
 \frac{d^2}{dt^2}\mathop{\mathrm{per}}((1-t)J+tA)\gt0
 \qquad(0\le t\le 1/2).
```

In particular, only finitely many orders can still violate [Hwang's conjecture](https://doi.org/10.1080/03081089108818095). The proof does not give a cutoff $N$. The [finite bound](finite.md) separately proves positive curvature at the midpoint in every order when $\sum a_{ij}^2\ge34$. The new [matching theorem](matching.md) gives strict log-convexity on the whole half-interval for every nonzero substochastic padding limit. The [exact small-order certificates](small.md) give positive curvature in orders four through six. The unrestricted finite-order problem remains open here.

This concerns chords whose two endpoints lie in the first half of the segment. The [Lih–Wang inequality](https://github.com/1337isnot1337/solved-conjectures/issues/60) compares with the outer endpoint at $t=1$. Neither the theorem nor the proof below uses equivalence of those statements.

## Proof

Write $d_n=n!/n^n$, $`P_n(B)=\mathop{\mathrm{per}}(J+B)/d_n`$. For $A\ne J$ the second derivative of $P_n(t(A-J))$ at zero equals $`n\|A-J\|_F^2/(n-1)`$ by the [centered expansion](../nov20-independent/inequalities/uniform_radial_permanent.md). Any failure of positive curvature at $t\in(0,1/2]$ gives one at $1/2$ for the nonuniform doubly stochastic matrix $J+2t(A-J)$ by the chain rule. It suffices to handle this one parameter.

Suppose there are nonuniform midpoint failures in orders tending to infinity. Denote these matrices by $A$ and put $B=A-J$. By [the finite bound](finite.md) we have $`\|A\|_F^2\lt34`$. Pass to a subsequence on which $`\|B\|_F^2`$ tends to a limit $\ell$. The [uniform local Hessian theorem](../nov20-independent/inequalities/uniform_radial_permanent.md#1-statements) applied at $B/2$ shows $\ell\gt0$.

### Splitting the bounded sequence

Here are the details of the compactness step, adapting the [localized and diffuse decomposition](../combinatorial/positive_density_integrality.md#splitting-a-minimizing-sequence). We only work inside the unit disk, so we need no control of the endpoint permanent and no spectral gap for $A$.

Sort rows and columns of $A$ separately in order of decreasing Euclidean norm. Take a subsequence converging coordinatewise to $L$, with zeros beyond the dimensions of each matrix. The limit is nonnegative, has row and column sums at most one and $`\|L\|_F^2\le\ell`$ by coordinatewise convergence of $B$ to the same limit. Each fixed row converges in $\ell_2$ since beyond column $k$ the largest entry is at most $\sqrt{34/k}$ and the row sum is one. The same holds for columns.

Choose integers $s=s_n\to\infty$ sufficiently slowly, $s=o(n)$, such that the first $s$-square block of $A$ converges in Frobenius norm to $L$ after padding and both strips between the first $s$ and remaining indices have Frobenius norm tending to zero. Indeed at fixed $s$ the strip norms converge by the row and column convergence. Their limits tend to zero as $s$ increases by square summability. Diagonal selection proves the assertion. The same claims hold for $B$ since $J$ restricted to these rows or columns has norm $O(\sqrt{s/n})$.

Let $Q$ be the orthogonal projection which keeps the first $s$ coordinates and averages the rest. Set $H=QBQ$. Then $H$ differs by $o(1)$ in Frobenius norm from the first square block of $B$ padded by zeros. The strip averages have this property by contraction. The constant lower block has norm at most $`s\|B\|_F/(n-s)`$ since its sum equals that of the first block by centering.

For the other part let $D$ be the lower $(n-s)$-square block of $B$ centered on both sides by $I-J_{n-s}$ and padded by zeros. Centering changes this block by $o(1)$ in Frobenius norm. Indeed its vector of row sums has norm at most $\sqrt{s}$ times the Frobenius norm of the adjacent strip, and row averaging divides the norm of that vector by $\sqrt{n-s}$. Likewise for column averaging. Thus

```math
 \|B-H-D\|_F\to0,\quad \|H-L\|_F\to0,\quad
 \|D\|_F^2\to\ell-\|L\|_F^2 .
```

The maximum Euclidean row and column norms of $D$ tend to zero by sorting and the norm approximation. The three centered matrices $B,H,D$ have operator norm at most one by double stochasticity and orthogonal projections.

### Factorization with two derivatives

On $|z|\le 1/2$ we have, uniformly with two derivatives,

```math
 P_n(zB)=P_n(zH)P_n(zD)+o(1),\qquad
 P_n(zD)=\det(I-z^2D^T D)^{-1/2}+o(1).
 \tag{1}
```

We spell out the use of the [uniform coefficient bound and diffuse determinant theorem](../real-radius/hilbert_schmidt_limit.md). Their hypotheses are bounded Frobenius norm and operator norm at most $\rho\lt1$, with vanishing row and column norms for the determinant formula. Apply them to $3/4$ times each matrix and rescale $z$ by $4/3$. This gives the determinant formula locally uniformly inside the unit disk and uniform geometric tails on every smaller disk for all three polynomials. Cauchy's formula allows two differentiations on the closed half disk.

For the first formula it now suffices to check each fixed Taylor coefficient. In the [partition expansion](../nov20-independent/inequalities/uniform_radial_permanent.md#2-coefficient-bounds), after cancelling singleton blocks by centering, each pair of partitions gives a bipartite multigraph with minimum degree two. Its contraction is bounded by the product of the edge matrices' Frobenius norms, by the entropy proof there with the normalized squared entries chosen separately on each edge. We may therefore replace each edge matrix $B$ by $H+D$ with vanishing error. After expanding, replace $H$ inside these contractions by its approximation supported on the first square. No connected component can mix the two colors because their index sets are disjoint. The contractions and the partition weights factor across the two colors. Choosing the edge labels offsets the two factorials in the product of exponential generating series. The extra factors $n^k/(n)_k$ in degree $k$ tend to one. This proves (1).

### The localized factor

Write $L_m$ for the first $m$-square truncation of $L$. At fixed $m$, let $H_{n,m}$ be the [doubly stochastic completion](../inequalities/hwang_substochastic_padding.md#completion) of $L_m$ in order $n$, minus $J$. It converges to $L_m$ in padded Frobenius norm as $n\to\infty$, directly by the completion formula. Thus

```math
 \lim_{m\to\infty}\limsup_{n\to\infty}
 \| P_n(zH)-F_{L_m}(z)\|_{C^2[0,1/2]}=0 .
 \tag{2}
```

Indeed the same fixed-degree contraction estimate gives a coefficient error bounded by a degree-dependent constant times $`\|H-H_{n,m}\|_F`$ when comparing the two centered matrices. This norm tends to $`\|L-L_m\|_F`$. The uniform tail bound applies to $H_{n,m}$ with constants independent of $m$ for all sufficiently large $n$ at each fixed $m$, since the Frobenius limits are bounded and the operator norms at most one. Finally $P_n(zH_{n,m})$ tends with two derivatives to $F_{L_m}(z)$ by the padding formula. Truncating the series first proves (2).

For real $0\le z\le1/2$ the [matching theorem](matching.md) gives $F_{L_m}\ge1$ and $F_{L_m}'\ge0$, and at $1/2$ it gives $F_{L_m}''\ge\sum (L_m)_{ij}^3/100$. The determinant factor in (1) has value at least one, nonnegative first derivative and second derivative at least $`\|D\|_F^2`$ by its logarithmic power series. These factors and their first two derivatives at $1/2$ are bounded uniformly by (1), (2) and the coefficient estimates. The product rule therefore gives

```math
 \liminf_{n\to\infty}\left.\frac{d^2}{dz^2}P_n(zB)\right|_{z=1/2}
 \ \ge\ \ell-\|L\|_F^2+\frac1{100}\sum_{i,j} L_{ij}^3 \gt0 .
```

If $L=0$ the first difference is positive. Otherwise the cubic sum is positive. This contradicts the midpoint failures and proves the theorem.

See the [scope and audit](AUDIT.md) and [exact checks](check.py).
