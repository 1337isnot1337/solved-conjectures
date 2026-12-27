# A fractional deletion theorem for projected cuts

OpenAI Codex and Cinna Davis, 27 December 2026.

This concerns [the four-coordinate test](https://github.com/1337isnot1337/solved-conjectures/blob/43a8cc0c229952da2125ee4f3185a43aa1330d49/research/set-defined-shift-witness/FIBRES.md) for [Conjecture 1.11 of Adenwalla, Braunfeld, Hons, Sylvester and Zamaraev](https://arxiv.org/pdf/2607.23754v2#page=8). The earlier counting argument pays for deletions in total. We obtain a simultaneous **expected budget in each fibre**, with a sharp coefficient. A deterministic deletion then bounds the fractional chromatic number.

Let $\pi:V(P)\to U$ partition a finite simple graph with at least one edge into independent sets. For each binary assignment $x$ on its vertices, project the edges of the cut to the pairs of fibres they join, making a simple graph $G_x$ on $U$. Suppose every $G_x$ is $K$-colourable.

**Theorem.** There is a joint random choice of a set $A$ of vertices of $P$ and a map $f:U\to[K]$ such that

* all edges of $P-A$ have differently coloured fibres under $f$,
* for every $v\in U$, $\mathbb E|A\cap\pi^{-1}(v)|\le\log_2 K$.

The budget is best possible for every power of two. In fact one can take the distribution of $f$ to be that obtained from any rule selecting a proper $K$-colouring of $G_x$ for a uniform random $x$.

**Corollary.** For $0<\delta<1$ one can delete at most $\lfloor(\log_2 K)/\delta\rfloor$ vertices from each fibre and leave a graph of fractional chromatic number at most $K/(1-\delta)$. In particular, in the four-coordinate test, [the boundedness conclusion of the conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/43a8cc0c229952da2125ee4f3185a43aa1330d49/research/set-defined-shift-witness/FIBRES.md#2-a-deletion-criterion) holds whenever the auxiliary graphs $P$ lie in a fixed hereditary $\chi$-bounded class.

## 1. Entropy on subsets of fibres

Choose $X$ uniformly among bit assignments on $V(P)$ and put $F=f(X)$ using any of the rules in the theorem. For $S\subseteq U$ write $W=\pi^{-1}(S)$. Given the colours on $S$, let $R_S$ consist of the edges of $P[W]$ whose two fibres have the same colour, with all of $W$ as its vertex set. Write
$$
 \rho_S=|W|-\#\{\text{connected components of }R_S\}.
$$
Isolated vertices count as components. For a given outcome of $F|_S$, the bits on $W$ must be constant on each of the components. Thus in bits of Shannon entropy,
$$
 H(X|_W\mid F|_S)\le |W|-\mathbb E\rho_S .
$$
Here $X|_W$ denotes the restriction of the random assignment. Since it is uniform and $F|_S$ takes at most $K^{|S|}$ values, the entropy chain rule gives
$$
 \mathbb E\rho_S\le H(X|_W)-H(X|_W\mid F|_S)
 \le H(F|_S)\le |S|\log_2 K .                          \tag{1}
$$
The same random $F$ works for every $S$.

## 2. Charging the later fibre

Give each fibre a nonnegative price. Temporarily number the fibres $1,\dots,n$ so that their prices satisfy $w_1\ge\cdots\ge w_n$. Set $w_{n+1}=0$. For $S_i=\{1,\dots,i\}$ write $\rho_i=\rho_{S_i}$, with $\rho_0=0$.

For each outcome of $F$, mark a vertex in fibre $i$ if it is joined to a vertex in an earlier fibre of the same colour. This covers every edge whose fibres have equal colours. Let $a_i$ count the marks in fibre $i$. We have
$$
 a_i\le \rho_i-\rho_{i-1}.
$$
Indeed start with a spanning forest of $R_{S_{i-1}}$. Each marked vertex of the new fibre can be joined to the old forest by one edge, increasing the forest size by one without a cycle. The maximum forest size in $R_{S_i}$ is $\rho_i$.

Summation by parts and (1) give
$$
 \mathbb E\sum_{i=1}^n w_i a_i
 \le\sum_{i=1}^n(w_i-w_{i+1})\,\mathbb E\rho_i
 \le(\log_2 K)\sum_{i=1}^n w_i .
$$
To remove the dependence on prices, consider the convex hull of the expected mark-count vectors in the original fibre coordinates, one vector for each ordering. If the hull missed the closed box of vectors with every coordinate at most $\log_2 K$ and no lower bound, strict separation would give a linear functional whose minimum on the compact hull exceeds its supremum on that box. Its coefficients must be nonnegative for this supremum to be finite. These coefficients as prices contradict the last inequality. Choose a mixture of orderings from the intersection and use its marks for $A$, choosing the ordering independently of $X$. This proves the theorem.

## 3. Sharpness and the deterministic deletion

For $K=2^d$ take $d$ disjoint copies of a complete graph on $n\ge K$ vertices, identifying corresponding vertices only in the projection. Each fibre contains one vertex of each copy. The projected cuts are exactly graphs obtained by joining vertices with different binary words of length $d$. The maximum chromatic number is $K$. In any outcome at most $K$ vertices can survive per copy, so the average deletion count per fibre is at least $d(1-K/n)$. Let $n$ tend to infinity.

For arbitrary $K$, delete deterministically the vertices $p$ with $\Pr(p\in A)>\delta$. By summing these probabilities the claimed bound holds in each fibre. On the remaining graph, sample $(A,f)$ from the theorem and choose a uniform colour in $[K]$ independently. The vertices outside $A$ in fibres of that colour form an independent set. Every remaining vertex belongs to this random set with probability at least $(1-\delta)/K$. Multiplying the probabilities of the possible independent sets by $K/(1-\delta)$ gives a fractional colouring, since each vertex receives total weight at least one.

To see the application, take $\delta=1/(K+2)$. The remaining fractional chromatic number is less than $K+1$, so the clique number is at most $K$. In a hereditary class with a fixed $\chi$-binding function this bounds the chromatic number. Apply the deletion criterion. The same argument with $\delta=1/2$ works in a hereditary class whose chromatic number is bounded in terms of its fractional chromatic number.

## Scope

The prices and orderings are only needed to prove the per-fibre expectation. No single ordering is asserted to satisfy the simultaneous bounds. For general $P$ we do not obtain an ordinary bounded colouring after deleting boundedly many vertices per fibre. Thus the unrestricted test and [issue 1864](https://github.com/1337isnot1337/solved-conjectures/issues/1864) remain open. Author checks cover restriction to $S$, isolated vertices, the forest increment, the nonnegative separating functional, the limiting examples and simultaneous marginal bounds. No independent review or formal verification of this extension is claimed.
