# Computability of Shannon capacity after a long sequence of exact powers

**Research result, 14 December 2026.** [Issue #2450](https://github.com/1337isnot1337/solved-conjectures/issues/2450) tracks [ProofAtlas rank 275](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-computability-of-the-shannon-capacity-of-finite-graphs). It remains open whether Shannon capacity is computable. This reduction has no independent review or Lean verification.

All graphs are finite, simple and nonempty. A code in $G$ is an independent set. Write $G^j$ for the strong power, so two different words can coexist in a code precisely when at some position their entries are distinct and nonadjacent. Write $E_R$ for $R$ isolated vertices. All logarithms have base two. Put

```math
\Theta(G)=\sup_{j\ge 1}\alpha(G^j)^{1/j}
         =\lim_{j\to\infty}\alpha(G^j)^{1/j}.
```

The limit follows by concatenating codes and applying Fekete's lemma. The question is whether one algorithm, given the exact adjacency matrix and $t\ge 1$, always returns a rational within $2^{-t}$ of this value. [Boche and Deppe, conclusion](https://arxiv.org/html/2010.06873v3) distinguish this from the problem for channels presented by real transition probabilities.

## Theorem

For a graph of order $N\ge 2$ define

```math
n=\lceil\log(N+1)\rceil,\qquad
u=\lceil\log(n+1)\rceil,\qquad
h(N)=\lfloor n/u^2\rfloor,\qquad
F(N)=2^{\lfloor\sqrt{u^3}\rfloor}.
```

Consider graphs $H$ of diameter at most two, supplied with an independent set $I$ of size $R\ge 2$, with $h(N)\ge 1$. Impose the following finite promise. For every $1\le p\le h(N)$ and every auxiliary graph $B$ with $|V(B)|\le\sqrt R$, every maximum code of $H^p\boxtimes B$ lies in $I^p\times V(B)$. In particular

```math
\alpha(H^p\boxtimes B)=R^p\alpha(B).
```

Taking $B$ to be a single vertex shows that $I^p$ is the **unique** maximum code for each of these powers.

**Computing Shannon capacity on arbitrary graphs is equivalent to the following promise problem.** Given such an input, distinguish

```math
\Theta(H)=R
\qquad\text{from}\qquad
\Theta(H)\ge R F(N).
```

An algorithm need only halt and be correct on promised inputs in these two cases. In the first case the independence numbers are $R^j$ at every positive length by the definition of capacity. In the second the eventual improvement factor exceeds every fixed power of $\log N$ as $N$ grows.

More precisely, for any $G$ of order $g$ and rational thresholds $1\le a\lt b\le g$, one can effectively construct an input meeting the finite promise. If $\Theta(G)\le a$ it is in the first case, and if $\Theta(G)\ge b$ it is in the second. The construction does not use the unknown capacity.

## An auxiliary graph with two bounds

Choose integers $1\le L\lt k\le q$ with $q$ a power of two. We shall construct $A$ with a partition into $q$ cliques, a large code at length $k$, and small codes up to length $L$. Let $\mathcal C$ consist of the evaluations at $k$ distinct elements of $\mathbb F_q$ of all polynomials of degree below $k-L$, including zero. This Reed–Solomon code has size $q^{k-L}$, and different words differ in at least $L+1$ coordinates by the polynomial root bound.

The vertices of $A$ are $(i,x)$ with $1\le i\le k$ and $x\in\mathcal C$. For every unordered pair of distinct $x,y$, choose one coordinate $i$ uniformly among their differing positions, independently for different pairs. Make $(i,x)$ and $(i,y)$ nonadjacent. All other pairs of distinct vertices are adjacent.

The label $x_i$ partitions the vertices into $q$ cliques. Also, the words $`((1,x),\ldots,(k,x))`$ form a code in $A^k$. Thus, for every choice,

```math
q^{1-L/k}\le\Theta(A)\le q.
```

Here the upper bound uses the product clique partition at every length. The construction adapts the random deletion idea in [Alon and Lubetzky, Theorem 1 and §2](https://arxiv.org/pdf/cs/0608021). Restricting the deletion to differing positions supplies the clique partition. The next argument tracks the dependence on $L$.

Set $M=kq^{k-L}$, $v=\lceil\log(M+1)\rceil$ and

```math
T=4(L+1)Lv+1,\qquad D=L^2 k T.
```

There is a choice with $\alpha(A^r)\le D^r$ simultaneously for $1\le r\le L$. To see this, call the set of underlying words $x\in\mathcal C$ used by a tuple its support. Fix $T$ tuples of length $r$ with pairwise disjoint supports. Any two have probability at most $r/(L+1)$ of being distinguished, by a union bound over coordinates. These events for different unordered pairs of tuples depend on disjoint sets of random choices because the supports are disjoint. Even repeated occurrences within a tuple cause no difficulty. The probability of any such code at any of the stated lengths is at most

```math
L M^{LT}\left(1-\frac1{L+1}\right)^{\binom T2}
\le L\,2^{LvT-T(T-1)/(2(L+1))}
=L\,2^{-LvT}\lt 1.
```

Fix a choice avoiding the event. In a code of length $r$, take a maximal subfamily with disjoint supports. Its union of supports has size at most $r(T-1)$ and meets every tuple. Fix one of those underlying words, a tuple position and an index $i$ there. Deleting this fixed entry leaves a code of length $r-1$. Hence, starting with the length-zero bound one,

```math
\alpha(A^r)\le r^2 (T-1)k\,\alpha(A^{r-1})\le D^r.
```

Everything is effective. Enumerate the finite choices and test the disjoint-support condition. No bound on running time is needed.

## Preserving a capacity while forcing the initial powers

Let $m$ be a positive integer with $g^m\le q^{1/4}$. Put

```math
X=G^m\boxtimes A,\qquad R=\lceil q a^m\rceil,\qquad H=E_R\vee X.
```

The join adds every edge between the two sides. Take $I=V(E_R)$. The graph is connected of diameter at most two. Products of codes and the label partition give

```math
q^{1-L/k}\Theta(G)^m\le\Theta(X)\le q\Theta(G)^m.
```

Indeed, for the upper bound, partition the $A^j$ part of a code into $q^j$ label classes. Within each, projection to $G^{mj}$ is injective and independent. By [Zuiddam's spectral duality](https://arxiv.org/abs/1807.00169) and [Vrana, Proposition 4.3](https://arxiv.org/pdf/1903.01857#page=13),

```math
\Theta(H)=\max\{R,\Theta(X)\}.
```

Every spectral point takes the maximum on a join, and its value on $E_R$ is the same constant $R$. Thus minimization commutes with this particular maximum.

We show the finite promise through length $L$ whenever

```math
2LD\lt q^{1/4}.
```

First, $\alpha(X^r)\le (g^mD)^r$ for $1\le r\le L$ by fixing the $G^{mr}$ part. Consider a code in $H^p\boxtimes B$, where $1\le p\le L$ and $|V(B)|\le\sqrt R$. A codeword is mixed if at least one of its $p$ entries in $H$ lies in $X$, including the case when all do. A mixed word with $X$-positions $S$ of size $r$ assigns weight $R^{-r}$ to each of the $R^r$ words $y\in I^p$ agreeing with it off $S$. Its total weight is one.

Let $J_y$ consist of the vertices $z$ of $B$ for which $(y,z)$ belongs to the code. This set is independent. A mixed word assigning weight to $y$ cannot be distinguished from $y$ in the first $p$ coordinates, since all cross edges are present in the join. Its $B$-entry must therefore be outside $J_y$ and nonadjacent to every member of $J_y$. Thus if any weight arrives, $|J_y|\le\alpha(B)-1$.

For fixed $y,S$ and $B$-entry $z$, deleting the fixed entries leaves a code in $X^r$. Summing over all $S,z$, the total weight at $y$ is at most

```math
|V(B)|\sum_{r=1}^p\binom pr\left(\frac{g^mD}{R}\right)^r
\le |V(B)|\,\frac{2L g^mD}{R}
\le \frac{2LD}{q^{1/4}}\lt 1.
```

The first inequality bounds the sum by a geometric series with ratio $L g^mD/R\lt 1/2$. Consequently the sum of the weight and $|J_y|$ is at most $\alpha(B)$ at every $y$, strictly so wherever weight arrives. Summing over $y$ counts every codeword exactly once. The bound $R^p\alpha(B)$ is attained using only $I^p$ and a maximum code of $B$, so no maximum can contain a mixed word.

**Larger auxiliary graphs.** In fact the same conclusion holds without a size limit on $B$ if every nonempty induced subgraph $B[Z]$ admits a fractional cover by cliques of total weight at most $`\sqrt R\,\alpha(B[Z])`$. A fractional cover assigns nonnegative weights to cliques, with sum at least one over the cliques containing each vertex. The size condition above suffices by using singletons.

For each $y$ receiving weight let $Z$ be the set of $B$-entries of mixed words contributing there. We have $|J_y|+\alpha(B[Z])\le\alpha(B)$. At fixed $y,S$, the words with entry in any single clique project injectively to a code in $X^r$, since the clique entries cannot distinguish them. Sum these bounds against the cover weights. This replaces $|V(B)|$ in the first bound on weight by at most $`\sqrt R\,\alpha(B[Z])`$, making the total strictly less than $\alpha(B[Z])$. The counting argument therefore still gives strict loss at $y$.

## Parameters and the algorithmic equivalence

Take $d=\lceil\log(g+1)\rceil$ and choose an integer $C\ge 2$ with

```math
(b/a)^C\gt 2^{8d}.
```

For increasing integers $s$ put

```math
L=2^s,\qquad k=CL,\qquad
w=\left\lfloor\frac{s^2}{4C}\right\rfloor,\qquad
q=2^w,\qquad m=\left\lfloor\frac{w}{4d}\right\rfloor.
```

Use sufficiently large $s$. Then $m\ge 1$, $g^m\le q^{1/4}$ and $q\ge k$. The graph order $N=R+g^m M$ satisfies

```math
n=(C-1)Lw+O(w+\log k),\qquad
u=s+O(\log s),\qquad
\frac{n}{L u^2}\longrightarrow\frac{C-1}{4C}.
```

Thus $1\le h(N)\le L$ eventually. Since $v=O(Ls^2)$, the quantity $2LD$ is at most polynomial in $L$, whereas $q^{1/4}$ outgrows every such polynomial. This proves the finite promise.

If $\Theta(G)\le a$, then $\Theta(X)\le q a^m\le R$, so $\Theta(H)=R$. If $\Theta(G)\ge b$, then $R\le 2q a^m$ and

```math
\log\frac{\Theta(H)}{R}
\ge m\log(b/a)-w/C-1
\ge w/C-\log(b/a)-1.
```

For fixed $G,a,b,C$ this eventually exceeds $u^{3/2}$. No ineffective threshold is needed. Test the integer conditions above, including $1\le h(N)\le L$ and $2LD\lt q^{1/4}$, and check

```math
q^{C-1} b^{mC}\ge (R F(N))^C
```

by rational arithmetic before constructing $A$. The estimates guarantee termination.

If capacity is computable, an approximation within $1/4$ distinguishes the promised cases. Convert a two-outcome decision procedure to a one-sided test by looping on its second outcome. Conversely, even a procedure that halts in the first case and never halts in the second suffices. Given an interval containing $\Theta(G)$, initially $[1,g]$, take the interior trisection points $a,b$. Run that procedure on the constructed instance in alternating steps with a search for $j$ with $\alpha(G^j)\gt a^j$. If the procedure halts, replace the upper endpoint by $b$. If the search succeeds, replace the lower endpoint by $a$. Both actions are sound even if $a\lt\Theta(G)\lt b$, where the procedure has no obligations. At least one must occur. Iterate until the midpoint has the desired accuracy, handling $g=1$ directly.

## What the reduction rules out

Replace $X$ by a clique of the same size. This preserves $N$, $I$ and all the promised finite tests, including the entire families of maximum codes. The resulting graph has capacity $R$ by its partition into $R$ cliques. Choosing $G=E_2$, $a=1$ and $b=2$ gives arbitrarily large pairs with this identical information and capacity ratio at least $F(N)$. Any method using only this information has the same input on the two graphs.

The stronger assertion is the reduction for **arbitrary** $G$. For example, a fixed-factor approximation on the finite-promise class would distinguish the two cases by taking $s$ large enough. The next question is how to recognize the first case from the rest of the adjacency matrix. The construction supplies no such procedure and no undecidability argument. The lengths here are much smaller than the linear and polynomial lengths asked about in [Alon and Lubetzky, Conjectures 3 and 4](https://arxiv.org/pdf/cs/0608021#page=8).

The [December 3 reduction to alternating-group Cayley graphs](https://github.com/gokhanmergen/agentic-information-theory/blob/c47d6eab75d1b6cc0be94bf94e6717323bde902e/attempts/shannon-capacity-computability/2026-12-03-codex-attack-shannon-computability.md) is another route to a restricted input class. Here the restriction concerns what can be learned from optimal short codes, even with auxiliary graphs. The source and prior-work screen in the tracking issue is bounded.
