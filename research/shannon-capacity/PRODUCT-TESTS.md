# What products with auxiliary graphs can certify about a fixed graph

[Issue #2450](https://github.com/1337isnot1337/solved-conjectures/issues/2450) · [ProofAtlas 275](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-computability-of-the-shannon-capacity-of-finite-graphs) · 14 December 2026

**Partial result.** [The first reduction](INITIAL-POWERS.md) varies the input to hide its capacity for a long finite interval. Here the graph is fixed and we study an induction that keeps exact integer counts at every length. Its loss can persist forever. This limits a specific approach to finding upper bounds. Computability of Shannon capacity remains open. No independent review or Lean verification.

## Which information the induction keeps

All graphs are finite, simple and nonempty. Fix $G$ of order $g$, write $G^n$ for the strong power with $G^0=K_1$, and use base-two logs. For a graph $X$ define

```math
p_X(B)=\alpha(X\boxtimes B).
```

Fix a finite test family $\mathcal B_n$ containing $K_1$ at each length $n\ge 1$. Think of a record at time $n$ as the list of $p_X(B)$ for $B\in\mathcal B_n$ and the known order $g^n$ of $X$. Starting with $X_0=K_1$, permit any sequence of graphs $X_n$ of exactly these orders satisfying

```math
p_{X_n}(B)=p_{X_{n-1}\boxtimes G}(B)
\qquad(B\in\mathcal B_n).
```

Thus each pair of consecutive records can be realized by an actual strong-product step. Between steps any other graph with the same record may serve as the next witness. This is the most restrictive transition rule valid for **all** graphs of the prescribed order using just these records. One may always take $X_n=G^n$.

Let $b_n$ be the largest order of a graph in $\mathcal B_n$. Put $a_n=\alpha(X_n)$ and let $P$ be the fractional clique-cover number of $G$. By linear programming duality

```math
P=\max\left\{\sum_v w_v: w_v\ge0,\quad
\sum_{v\in Q}w_v\le1\ \text{for every clique }Q\right\}.
```

**Theorem.**

1. If $\log(\sum_{B\in\mathcal B_n}|V(B)|)=o(n)$, the largest possible limiting exponential growth rate of $a_n$ is $P$. In fact every sequence has $a_n\le P^n$ and one sequence satisfies $a_n^{1/n}\to P$.
2. If $G$ has a universal vertex, the first conclusion holds under the weaker condition $\log b_n=o(n)$, so one may include every graph of order up to $b_n$. Adjoining a universal vertex to any graph preserves its capacity and $P$.
3. In the other direction, if at each $n$ one tests all graphs of order at most $(n+1)g^n$, then every sequence satisfies $a_n\le(n+1)\alpha(G^n)$. The largest attainable $a_n$ has exponential rate exactly $\Theta(G)$.

For example, take the five-cycle with one universal vertex. Here $P=5/2$ by the five edges of the cycle with weight $1/2$ each, including the universal vertex in each covering clique, and the matching dual weights $1/2$ on cycle vertices. The capacity is $\sqrt 5$ by [Lovász's pentagon theorem](https://doi.org/10.1109/TIT.1979.1055985). Even allowing **all** auxiliary graphs of order up to $2^{\lfloor\sqrt n\rfloor}$ at every step permits the larger rate.

## The upper bound and a graph attaining the multiplier

For any $X$, a clique in $G$ restricts an independent set of $X\boxtimes G$ to at most $\alpha(X)$ points over the clique, by projection. Summing against a fractional clique cover gives

```math
\alpha(X\boxtimes G)\le P\alpha(X).
```

This proves the universal upper bound by the $K_1$ test. Adjoining a universal vertex leaves all $p_X(B)$ unchanged, since the vertex can be mapped to any original vertex and this preserves distinct nonadjacent pairs. The same mapping works coordinatewise in powers. Adding it to every covering clique proves invariance of $P$, with the reverse inequalities from induced inclusion.

The one-step multiplier and the weighted constructions below are classical fractional independence tools. See [*On the Ratio of Shannon Numbers of Graphs*, §2 and the proof of Theorem 2](https://arxiv.org/pdf/2307.06155). We give the details needed for varying test sizes and repeated changes of witness.

Take an optimal rational vector $w$ in the displayed program and a common positive denominator $D$. Some clique constraint is tight by scaling. Form $Y$ by giving each vertex $v$ of $G$ exactly $D w_v$ mutually nonadjacent copies. Connect copies of different vertices precisely when the original vertices are nonadjacent. Then

```math
|V(Y)|=DP,\qquad \alpha(Y)=D,\qquad
\alpha(Y\boxtimes G)=DP.
```

Indeed, independent sets of $Y$ project onto cliques of $G$. Pairing each copy with its original vertex gives the last lower bound, and the multiplier gives the upper bound. For $k\ge 1$ put $Z_k$ equal to the same construction on $G^k$ with multiplicities $\prod_{i=1}^k D w_{v_i}$ at a tuple. Cliques project to cliques in each coordinate and the product of a tight clique with itself $k$ times attains equality. Therefore

```math
|V(Z_k)|=(DP)^k,\qquad
\alpha(Z_k)=D^k,\qquad
\alpha(Z_k\boxtimes G^k)\ge (DP)^k.
```

## Changing a witness without changing its record

A simple fact about the join $\vee$ is useful. If $\alpha(W)|V(B)|\lt\alpha(U)$, then

```math
p_{U\vee W}(B)=p_U(B).
```

In an independent set using the $W$ side, that side contributes at most $\alpha(W)|V(B)|$ by fixing the $B$-entry. Choose one of its entries $z$ in $B$. Every point on the $U$ side must have $B$-entry distinct from and nonadjacent to $z$. Replace the whole $W$ part by a maximum independent set of $U$ over $z$ to get a strictly larger set.

If $G$ is complete or edgeless, the true powers already attain $P^n$. Otherwise $2\le\alpha(G)\le P\le g-1$, using an edge and the remaining singleton cliques. Any allowed sequence satisfies

```math
2^n\le a_n\le P^n
```

by products of independent sets and the multiplier.

At a large time $n$ put $V=X_{n-1}\boxtimes G$ and $A=\alpha(V)$. We first find a smaller graph $U$ that has the same record as $V$ and leaves room to add a graph of order $P^n 2^{o(n)}$.

- Under hypothesis 1, choose a maximum independent set in $V\boxtimes B$ for each test $B$ and keep the induced subgraph on the union of the projections onto $V$. Each projection has size at most $A|V(B)|$ by fixing the second entry. Hence $|V(U)|\le P^n2^{o(n)}=o(g^n)$. Induced inclusion and the retained sets prove equality on every test.
- Under hypothesis 2, drop a universal vertex from the factor $G$ of $V$. The earlier mapping preserves the tests even with $X_{n-1}$ present. The saved $g^{n-1}$ places suffice.

In both cases $\alpha(U)=A$. Define

```math
k=\left\lceil\sqrt{n(1+\log b_n)}\right\rceil,\qquad
t=\left\lfloor\frac{A}{2b_n D^k}\right\rfloor.
```

Here $k=o(n)$, $k\to\infty$ and $\log b_n=o(k)$. Since $A\ge 2^n$, the quantity being rounded down tends to infinity, so $t\ge A/(4b_n D^k)$ for all sufficiently large $n$.

Take $W$ to be $t$ disjoint copies of $Z_k$. We have

```math
\alpha(W)b_n\le A/2,\qquad
|V(W)|=t(DP)^k\le A P^k\le P^n2^{o(n)}.
```

Use $U\vee W$ for $X_n$, adding universal vertices to reach order $g^n$. The join fact and the padding preserve the entire record. For the next $k$ steps simply multiply by $G$. At their end we have, using the induced $W$ part,

```math
a_{n+k}\ge t(DP)^k\ge \frac{a_n P^k}{4b_n}.
```

This bound uses only the record at $n+k$, so one can already change the witness again at that time.

Start with true powers up to the first change, then repeat at times $n'=n+k$. Over each such interval the deficit $n\log P-\log a_n$ increases by at most $\log(4b_n)=o(k)$. Summed over intervals this is $o(n)$, since after any sufficiently late starting time each loss is at most an arbitrarily small constant times its interval length. Inside the last unfinished interval the additional loss is at most $k\log P=o(n)$. This proves assertions 1 and 2.

**Longer consistency checks.** The two constructions also withstand checks of any prescribed sublinear number of future steps at once. For integers $d_n=o(n)$ with $d_n\ge 0$, enlarge the tests at time $n$ to include $G^j\boxtimes B$ for $0\le j\le d_n$ and $B\in\mathcal B_{n+j}$. Their total order in case 1, or maximum order in case 2, is still $2^{o(n)}$, since $g^{d_n}=2^{o(n)}$. To ensure that each intermediate time along a window also tests its remaining suffix, first replace $d_n$ by $\max_{i\le n}d_i$, which is still sublinear. Iterating the transition equations then gives

```math
p_{X_n\boxtimes G^j}(B)=p_{X_{n+j}}(B)
\qquad(0\le j\le d_n,\ B\in\mathcal B_{n+j}).
```

Thus one witness at the start of each window reproduces all the original records throughout that window.

## How large tests control every later product

Suppose $p_X(B)=p_Y(B)$ whenever $|V(B)|\le K$, for an integer $K>|V(X)|$. Then **for every graph** $T$,

```math
p_X(T)\le \frac K{K-|V(X)|}\,p_Y(T).
```

Take a maximum independent set of $X\boxtimes T$ of size $A$, and let $S_x$ be its fiber in $T$ at $x$. Put $c_x=\lfloor K |S_x|/A\rfloor$ and form $B$ from copies of the vertices of $X$ with these multiplicities, joining distinct groups exactly for nonadjacent originals as above. The diagonal code gives

```math
K-|V(X)|\le\sum_x c_x\le p_X(B)=p_Y(B),\qquad |V(B)|\le K.
```

In an optimal code in $Y\boxtimes B$, choose for each $x$ the copy supporting the most points and call its fiber in $Y$ the set $J_x$. Use the empty set for absent groups. Then $p_Y(B)\le\sum_x c_x|J_x|$. The rectangles $J_x\times S_x$ in $Y\boxtimes T$ form a disjoint independent union. Within a rectangle both factors are independent. For adjacent distinct $x,x'$ in $X$ the two $S$ sets are disjoint and mutually nonadjacent. For nonadjacent distinct $x,x'$ the two $J$ sets have that property by construction of $B$. Consequently

```math
p_Y(B)\le\sum_x c_x|J_x|
\le \frac KA\sum_x |S_x||J_x|\le \frac KA p_Y(T),
```

which proves the comparison. This is a rounded version of the weighted complement construction in the relative fractional independence linear program cited above.

Now use $X=X_i$, $Y=X_{i-1}\boxtimes G$, $K=(i+1)g^i$ and $T=G^{n-i}$ for $i=n,n-1,\ldots,1$. The factors $(i+1)/i$ telescope, giving assertion 3. True powers supply the matching exponential lower bound.

## Remaining gap

The third assertion compares an attainable value at length $n$ with the true **finite** independence number. Passing to the limit supplies no effective bound on when the latter approaches capacity. The first two assertions explain why keeping a smaller list of tests in this induction cannot in general give a convergent upper bound. Neither restricts algorithms that use more structure of $G^n$ in their transition rule.
