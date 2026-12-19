# Consistency for every split with bounded auxiliary graphs

**Research theorem for [issue #2450](https://github.com/1337isnot1337/solved-conjectures/issues/2450), 14 December 2026.** [ProofAtlas 275](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-computability-of-the-shannon-capacity-of-finite-graphs) asks about computability for arbitrary finite graphs. The theorem below rules out a specific induction. It does not resolve computability. No independent review or Lean verification.

All graphs are finite, simple and nonempty. Write $G^n$ for the strong power and $\Theta(G)=\sup_{n\ge1}\alpha(G^n)^{1/n}$. The [consecutive-step result](PRODUCT-TESTS.md) asks that the independence numbers measured after one further multiplication agree with the next record. A stronger consistency requirement uses **every division of every length into two positive parts**.

## Theorem

Fix an integer $b\ge 2$, which also covers a test limit of one. For every sufficiently large $N$ there is a graph $G$ on $N$ vertices with fractional clique-cover number $P$ and graphs $X_n$ of order $N^n$, with $X_1=G$, such that for every $i,j\ge1$ and every auxiliary graph $B$ on at most $b$ vertices,

```math
\alpha(X_{i+j}\boxtimes B)
=\alpha(X_i\boxtimes X_j\boxtimes B).
```

Nevertheless

```math
\lim_{n\to\infty}\alpha(X_n)^{1/n}=P,\qquad
\frac P{\Theta(G)}=\Omega_b\left(\frac{\sqrt N}{\log N}\right).
```

The order of the ratio is sharp under the extra identity $\alpha(G^2)=P\alpha(G)$ satisfied by these examples. The same witnesses work for all splits and all these tests. Each equality concerns the recorded integers. Requiring actual isomorphisms of products would force the true powers. The order cap $b$ is fixed before constructing $G$.

The key is a graph with $\alpha(G)=r$ satisfying

```math
\alpha(G\boxtimes B)=r\alpha(B),\qquad
\alpha(G^2\boxtimes B)=Pr\alpha(B)
\quad (|V(B)|\le b).
```

Thus every small test gives the minimum possible multiplier $r$ for one copy, yet $G$ itself realizes the largest possible multiplier $P$. For the general relation between these multipliers see [*On the Ratio of Shannon Numbers of Graphs*](https://arxiv.org/abs/2307.06155).

## A random array construction

Let $r$ run through multiples of four and let $s=\lfloor 2^{\varepsilon r}\rfloor$ for a sufficiently small constant $\varepsilon>0$ depending only on $b$. Use $s$ disjoint square arrays with $r$ rows and $r$ columns each. The $m=sr^2$ cells are the vertices of $A$. Within each array, make each row independent and each column a clique. For every other unordered pair choose adjacency independently with probability $1/2$. Rows and columns in different arrays are regarded as distinct.

We first prove that with probability tending to one, **every subset of at most $br$ vertices of $A$ can be partitioned into at most $r$ cliques.** Complementing and transposing preserves the law, so the same conclusion will hold simultaneously for $\overline A$.

Put $t=8b$ and $d=8bt+1$. We require two properties. All constants in the probability estimates below may depend on $b$.

### 1. Cliques when no row is large

Every set of $r/4$ vertices with at most $r/(8t)$ in any row contains a clique of size $t$. Indeed, for a fixed such set there are at least $(r/8)^t$ ordered choices of $t$ vertices in distinct rows, by successive selection. Each ordered choice shares an unordered pair with at most $O_t(r^{t-2})$ choices, including itself. Greedy selection therefore gives at least $c_t r^2$ choices sharing no unordered pairs with one another, for some $c_t>0$. Their clique events are independent, each with probability at least $2^{-\binom t2}$, since any forced edges among their vertices are present. Failure has probability at most $\exp(-c r^2)$ for a constant $c>0$. There are at most $m^{r/4}$ sets to consider. Taking $\varepsilon$ small enough makes their total failure probability tend to zero.

### 2. Absorbing small groups into full rows

For every collection of between one and $d$ rows there is a partition of those full rows into $r$ cliques, called columns of the partition, with one vertex from each row in each clique. Moreover, every list of at most $r/2$ disjoint groups of outside vertices, each of size between one and $t$, can be assigned to distinct columns of the partition so that every vertex in a group is adjacent to its entire assigned column. The groups need not be cliques for this assertion.

To prove it, fix the rows and expose only edges needed to assemble them. Begin with singletons in the first row. At each following row match its vertices to the current cliques by complete adjacency. Given the earlier choices, these bipartite edges are independent with probabilities at least $p=2^{-d}$, since the relevant unordered pairs are disjoint and no same-row pair is used. By Hall's theorem the probability of failure at a step is at most

```math
\sum_{a=1}^r\binom ra\binom r{a-1}(1-p)^{a(r-a+1)}
\le \exp(-c_1 r)
```

for some $c_1>0$ and large $r$. Indeed the summands are symmetric under $a\mapsto r-a+1$, and up to the midpoint they are bounded by $(r^2 e^{-pr/2})^a$. Choose matchings by a fixed rule using only the exposed edges.

Conditional on success, a fixed list of disjoint outside groups has independent group-to-column adjacency events of probabilities at least $p'=2^{-td}$. These edges have not been exposed. Any Hall failure has a sublist of $a\le r/2$ groups with all neighbors among $a-1$ columns. Summing directly over possible sublists and column sets bounds the failure probability by

```math
\sum_{1\le a\le r/2}(t m^t)^a\binom r{a-1}
(1-p')^{a(r-a+1)}
\le \sum_{a\ge1}(t m^t r e^{-p'r/2})^a.
```

Since $\ln m\le\varepsilon r\ln 2+2\ln r$, this is at most $\exp(-c_2 r)$ for large $r$ with a fixed $c_2>0$ if $\varepsilon$ is sufficiently small. For example, first require $t\varepsilon\ln 2\lt p'/8$ and take $c_2=p'/4$. There are at most $d m^d$ choices of the full rows. Decrease $\varepsilon$ further so that $d\varepsilon\ln 2\lt\min(c_1,c_2)/2$. Both union bounds now tend to zero.

### Completing the partition

For a given set of at most $br$ cells, select every row containing more than $r/(8t)$ of its members. If there is no such row select one arbitrary row. There are at most $d$ selected rows. In the part outside them, remove cliques of size $t$ using property 1 until fewer than $r/4$ vertices remain. Make those singletons. This gives at most $br/t+r/4\lt r/2$ groups, all cliques. Use property 2 and discard the unused cells of the selected rows. The desired partition follows.

## Controlling the actual capacity

Use $G=A\vee\overline A$, the join on disjoint copies, with all edges between the sides. Then $N=2m$. We show we can arrange

```math
\sqrt m\le \Theta(G)\le 11\sqrt m.
```

The lower bound uses the independent set in $G^2$ pairing each cell on the first side with its copy on the second. For the upper bound form a real symmetric matrix $Q$ on the cells with diagonal one, off-diagonal one on nonedges of $A$ and minus one on edges. Its deterministic part (diagonal, row and column entries) has operator norm at most $2r$ by absolute row sums.

For completeness, the remaining matrix $W$ has norm at most $8\sqrt m$ with probability tending to one. For a fixed unit vector $x$, the quadratic form $x^{\mathsf T}Wx$ is a sum of independent signs times coefficients $2x_i x_j$ over free pairs $i\lt j$. The squared coefficients sum to at most two. The exponential moment estimate $\cosh z\le e^{z^2/2}$ and Markov's inequality give

```math
\Pr\left(\left|x^{\mathsf T}Wx\right|\ge4\sqrt m\right)\le 2e^{-4m}.
```

A Euclidean $1/4$-net of the unit sphere of size at most $9^m$ exists by taking a maximal separated set and comparing volumes of disjoint balls of radius $1/8$ inside the ball of radius $9/8$. Apply the tail bound on the net. Approximating an extremal unit vector changes the quadratic form by at most half the norm, proving the claim. For the complement the random part is $-W$ with the same norm. Fix a realization satisfying the norm bound and both partition properties.

Let $Q_G$ be block diagonal with the two matrices for $A$ and $\overline A$. It has diagonal and nonedge entries one, and norm at most $10\sqrt m$. With $J$ the all-ones matrix and $\lambda=11\sqrt m$, the matrix $\lambda I-Q_G$ is positive semidefinite. Write it as a Gram matrix and append a coordinate one to each vector, giving Gram matrix $\lambda I-Q_G+J$. After division of the vectors by $\sqrt\lambda$ they are unit vectors orthogonal on nonedges, with common last coordinate $1/\sqrt\lambda$. Tensor them along codewords of length $n$. An independent set gives orthonormal vectors, each with squared overlap $\lambda^{-n}$ with the tensor of the last coordinate vector. Bessel's inequality gives the upper bound, as in [Lovász's orthonormal representation method](https://doi.org/10.1109/TIT.1979.1055985).

## The exact identities and the witnesses

The local partitions imply $\alpha(G)=r$. A row supplies the lower bound, and for the upper bound, any independent set lies on one side of the join and a set of $r+1\le br$ vertices on that side can be covered by $r$ cliques. The $sr$ columns of $A$ and the $sr$ rows of the complementary side pair up to partition $G$ into $sr$ cliques. The uniform dual weights $1/r$ on the first side and zero on the other are feasible because every clique of $A$ has at most $r$ members by the complementary partition property. Thus $P=sr$ and $Pr=m$.

For any $B$ of order at most $b$, a code in $G\boxtimes B$ projects onto at most $br$ vertices in $G$, by fixing the $B$-entry. The projected set can be partitioned into at most $r$ cliques by combining the two local partitions across the join. Each clique supports at most $\alpha(B)$ words. Products of independent sets attain the bound $r\alpha(B)$. Applying the full $P$-clique partition in one more factor gives the upper bound $Pr\alpha(B)$ for two copies. The diagonal code of size $m$ times a maximum code of $B$ attains it.

Finally take $P^{n-1}$ disjoint copies of $G$ and pad to order $N^n$ by adding universal vertices to form $X_n$. This is possible since $P\le N$. Universal vertices do not change any tested independence number, even inside longer products, since they may be mapped back to a fixed original vertex while preserving all distinct nonadjacent pairs. The products distribute over disjoint unions. Thus

```math
\alpha(X_i\boxtimes X_j\boxtimes B)
=P^{i+j-2}Pr\alpha(B)
=P^{i+j-1}r\alpha(B)
=\alpha(X_{i+j}\boxtimes B).
```

Taking $B=K_1$ gives $\alpha(X_n)=P^{n-1}r$. Since $r=O_b(\log N)$ and $P=m/r$, the asserted separation follows for the constructed orders. Consecutive orders as $r$ runs through multiples of four have bounded ratio. To reach any sufficiently large intermediate order, start at the preceding order and add universal vertices to $G$ before forming the witnesses. The same mapping preserves the product identities and capacity. The original clique partition extends by placing the new vertices in one clique, while the dual weights extend by zero.

## Sharpness when the second power attains the multiplier

For any $N$-vertex graph with $N\ge 2$, write $a=\alpha(G)$. The classical Erdős bound on the chromatic-to-clique ratio, applied to $\overline G$, gives

```math
\frac Pa\le\frac{\chi(\overline G)}{\omega(\overline G)}
=O\left(\frac{N}{(\log N)^2}\right).
```

See [Araujo, Filipe and Miyazaki](https://arxiv.org/abs/2512.16062) for the bound and its history. Thus $\sqrt{\alpha(G^2)}/a\le\sqrt{P/a}=O(\sqrt N/\log N)$ for every graph. The construction attains this order even with the identities for all small tests. If additionally $\alpha(G^2)=Pa$, then $\Theta(G)\ge\sqrt{Pa}$ gives $P/\Theta(G)\le\sqrt{P/a}$, the matching upper bound for the separation above under that identity.

These witnesses need only pass the stated two-part comparisons. The proof gives no obstruction to testing three or more parts simultaneously, or to increasing the auxiliary order with block length for this all-splits rule.
