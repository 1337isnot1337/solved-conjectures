# Choosing unrelated ancestors in a tree of graphs

**Partial result on [Sudakov's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1610).** We prove the exponential coefficient for the following class. The distinction from the [clique-separator argument](SEPARATORS.md) is that a child's chosen vertices need not be adjacent to one another. Different children may use the same vertices or entirely different ones.

## Theorem

Take a rooted tree of disjoint nonempty independent sets. For each edge from a parent set to a child, choose $r$ vertices in the parent set and join them to every vertex of the subtree starting at the child. The number $r$ and the choices can be different on every edge. Suppose the sum of these numbers on every root-to-leaf path is at most $d$, with $`d\ge1`$. For the resulting $n$-vertex graph $H$, even after arbitrary edge deletions,

```math
 r(H,H)\le 2^{O(d)}n.
```

The graph before edge deletions is $d$-degenerate in parent-before-child order. If a branch attains the budget, the parameter need not be its degeneracy. The estimate gives the conjectured dependence when the budget is at most a constant times the degeneracy.

For example, [the paired-ancestor obstruction](SEPARATORS.md#6-a-remaining-obstruction) of height $h$ has degeneracy $2(h-1)$ and uses exactly this budget, with $r=2$ on each edge. Its clique size grows with $h$, and even with two levels the treewidth is unbounded because the graph can contain a subdivision of an arbitrarily large clique.

**Stronger version.** At node $v$ we may use any graph $G_v$ satisfying the [more general form of the separator theorem](SEPARATORS.md#1-the-bound) with parameters $D_v,M_v$. Keep the same joins to entire subtrees and allow arbitrary final edge deletions. Define

```math
 d_v=M_v+\max\big(\{0\}\cup\{r_{vu}+d_u:u\text{ a child of }v\}\big).
```

For $d$ equal to the root value the bound still holds. Thus we charge each branch its **own** selected counts and the sum of its local parameters, regardless of how many other branches use those local pieces.

This implies the independent-set version. Contract zero-selection edges by merging their incident independent sets. The inherited joins are unchanged since the selected set for every remaining edge can still be chosen in the merged set. Each surviving path has at most $d+1$ nodes, each of which works with $D_v=1$, $M_v=256$.

The construction differs from [Jiang–Longbrake, Definition 1.8 and Theorem 1.9](https://arxiv.org/pdf/2201.10699#page=4), where the dependence on a parent block is bipartite, a block joins to its selected parents, and the conclusions concern Turán and Sidorenko estimates. We need simultaneous adjacency to earlier generations. The general degeneracy problem remains open.

## 1. Measuring the host left on a branch

Use the stronger version and embed all prescribed joins. Set

```math
 B=16384,\qquad p=4096,\qquad K=2Bd,\qquad N=n2^{4\cdot10^9d}.
```

In any red-blue colouring on $N$ vertices fix a colour with density at least $`2^{-3K^2}`$ of ordered $K$-cliques by the elementary Ramsey count in [Section 2 of the separator proof](SEPARATORS.md#2-a-family-closed-under-taking-subsets). Write $`\Gamma`$ for common neighbourhood in this colour and $V$ for all host vertices. For $`U\subseteq V`$ write $p_i(U)$ for the number of ordered $i$-cliques in $U$ divided by $N^i$, **always using the original order**. Take $p_0(U)=1$.

At a node $v$, $U$ will be the common neighbourhood of the images of all vertices selected along the path down to this node. Put $q=Bd_v$ and

```math
 \lambda=\lambda_v(U)=\min_{q\le i\le K} p_i(U)^{-1/(i-q+1)}. \tag{1}
```

Zero density has infinite cost. Initially $U=V$ and $`\lambda\le 2^{6K}`$ by using $i=K$. We show below that along every successful prefix the cost is finite. Choose a minimizer $m$ with fixed ties and put $b=m-q+1$. Then

```math
 p_m(U)=\lambda^{-b},\qquad p_{m-k}(U)\le\lambda^{k-b}\quad(0\le k\le m). \tag{2}
```

Indeed the second inequality uses (1) for $`m-k\ge q`$ and the bound by one otherwise. The varying exponent in (1) will allow different children to spend different amounts of this density.

Write $M=M_v$, $k=8M$ and $j=m-k$. For an ordered $j$-clique $W$ in $U$, put $`A(W)=U\cap\Gamma(W)`$. Counting extensions gives

```math
 N^{-j}\sum_W p_k(A(W))=p_m(U).
```

Discard terms for which $`p_k(A(W))\lt(2\lambda)^{-k}`$. By (2) they contribute at most $`(2\lambda)^{-k}p_j(U)\le 2^{-k}p_m(U)`$. Choose one remaining $W$ with probability proportional to $p_k(A(W))$. Each ordered choice has probability at most

```math
 \frac{2}{N^j p_m(U)}. \tag{3}
```

The node will be embedded in $A(W)$. Whatever the choices at that node, every child will have this same $W$ available as a witness clique.

## 2. The local placement rule

We record precisely what we use from [the separator proof](SEPARATORS.md). Set

```math
 \gamma=2^{M+1}\lambda,\qquad \xi=\gamma^{-1024},\qquad
 \beta=2\xi^{-2}\le 2^{4097M}\lambda^{2048}.
```

Conditional on everything up through the choice of $W$, run the placement process of that proof for $G_v$ inside $A(W)$, counting all images from earlier nodes as used. Use the original $V$ as the domain for uniform fallbacks, neutralizations and the normalization of all list averages. A fallback marks local failure. The process runs to the end of the node even on failure. It has the following properties.

1. At the placement of a vertex $x$ there is a weight $`\rho_x\ge1`$ known before the draw. The conditional probability of any image is at most $`\beta\rho_x/N`$. For each specified vertex $x$, the conditional expectation of $`\rho_x^2`$ at entry to the process is at most two.
2. Up to the first fallback all selected images in the node form an edge-preserving injection into $A(W)$ avoiding earlier images. A first fallback requires at least one quarter of a candidate set of size at least $`2N/(\beta\rho_x)`$ to have been used, counting the preceding nodes as well.
3. With the outer history and $W$ fixed, the candidate sets come from a list of size at most $N^{10M}$ determined by $A(W)$ and the local parameters. Ties in choosing witness faces depend only on these inputs and the fixed colouring.

Here are the parameter and hypothesis checks for this application. Start Section 2 of that proof with the $8M$-cliques in $A(W)$. Their count is at least $`(2\lambda)^{-8M}N^{8M}`$. Prune with normalized completion threshold $`\gamma^{-256M}`$ in place of $`2^{-256M^2}`$. The normalized loss $`2^{8M}\gamma^{-256M}`$ is less than the starting density. Telescoping now gives a ratio at most $`\gamma^{256L}`$ for $L=256D_v$. In the witness count replace $`2^{256ML}`$ by this ratio. The other factors stay the same, and $`\gamma\ge2^M`$, so (5) there holds with the present $`\xi`$. All link faces used by a successful placement are in $A(W)$.

The remainder of Sections 4 and 5 through their estimate (10) uses no relation between $N$ and $n$. In particular it allows arbitrary already used images in the cutoff and gives $`\mathbb E\rho_x^{2D_v}\le2`$ for the weights denoted there by $`\lambda_x`$. The expectation is taken before the local placements. The list of candidate sets is counted by the same choices of links and list data. The first-fallback argument uses activity threshold $`\xi^2 N/\rho_x`$ and loses at most an eighth to the score exclusions. We defer all estimates of how many images have been used to Section 4 below.

## 3. The cost passed to each child

Fix the history just before choosing the node's $W$ and write $E$ for local success. Fix one child $u$, let $T$ be the $r=r_{vu}$ vertices selected for its edge and $Y$ their images in a fixed vertex order. Write $`U'=U\cap\Gamma(Y)`$. On $E$ this set contains $W$, so $`p_j(U')>0`$. Let

```math
 q'=Bd_u,\qquad b'=j-q'+1=b+q-q'-k,\qquad
 G=\prod_{x\in T}\rho_x.
```

We have $`q-q'\ge B(M+r)`$, so $`j\ge q'`$. In particular $`\lambda_u(U')`$ is finite on success.

The key estimate, with the integrand set to zero off $E$, is

```math
 \mathbb E\left[\frac{\mathbf 1_E}{G\, p_j(U')}\right]
 \le \frac{2\beta^r}{p_m(U)} . \tag{4}
```

Indeed for each fixed $W$ compare a path with the one using independent uniform images in $V$ at $T$ instead. Leave all rules for scheduling and updating unchanged. The likelihood ratio is at most $`\beta^r G`$ by property 1. The factor $G$ cancels. On the new path keep just the necessary condition that $W$ be an ordered clique in $U'$. The tuple $Y$ is uniform on $V^r$ under the new law, independently of $W$, since those draws may be made before local placements. For a fixed tuple $y$ there are exactly $`N^j p_j(U\cap\Gamma(y))`$ possible ordered cliques satisfying the necessary condition before the discard in Section 1. Multiply by (3) and divide by the same density. If it vanishes there is no contribution. This proves (4), including when $T$ is empty.

Set $`\delta=p/b'`$. We have $`0\lt\delta\le1/2`$ and $`r\delta/(1-\delta)\le2`$. For $r>0$, Hölder over the $r$ vertices and property 1 give

```math
 \mathbb E G^{\delta/(1-\delta)}\le 2^{r\delta/(2(1-\delta))}\le 2.
```

For $r=0$ the product is one. Apply (1) for the child at $i=j$, then Hölder with (4), to find

```math
 \begin{aligned}
 \mathbb E[\mathbf 1_E\lambda_u(U')^p]
 &\le\mathbb E[\mathbf 1_E p_j(U')^{-\delta}]
 \\ &\le \left(2\beta^r \lambda^b\right)^\delta
       \left(\mathbb E G^{\delta/(1-\delta)}\right)^{1-\delta}
 \\ &\le 2^{4100M}\lambda^p .
 \end{aligned} \tag{5}
```

In the last line use $`r\delta\le1`$ and $`b+2048r\le b'`$. This explains the power in (1). The same local random choices work for all children, even if one requires just a single parent and another requires many.

## 4. Avoiding collisions over the entire tree

Process nodes in a fixed parent-before-child order. Stop after the first failed node. Count quantities for an unvisited node as zero. Even if unrelated nodes intervene, the event of reaching a child requires success at its parent, and the child's host is fixed on that success. Iterating (5) and using the root estimate gives, for each node,

```math
 \mathbb E[\mathbf 1_{\rm reached}\lambda^p]\le
 2^{4100d+6Kp}.
```

At each actual placement put $`h_x=\beta\rho_x`$. By property 1,

```math
 \mathbb E\sum_x h_x^2
 \le n\,2^{1+8194d+4100d+6Kp}
 \le n\,2^{10^9d}.
```

With probability at least $3/4$ the sum is at most $`4n\,2^{10^9d}`$. On this event $`\sum h_x\le2n\,2^{10^9d/2}`$ by Cauchy–Schwarz, and every threshold $`2N/h_x`$ is at least $`\sqrt N`$.

For a fixed possible candidate set of size $a$, let $Z$ count all hits. Iterating the conditional exponential moment of each hit indicator yields

```math
 \mathbb E\exp\left(Z-(e-1)(a/N)\sum h_x\right)\le1.
```

Unvisited steps may be padded with zero hits and zero weights. The probability of the sum-of-squares event together with $`Z\ge a/4`$ is at most $`\exp(-a/8)`$ by the bound on the sum. There are at most $N^{3K}$ possible candidate sets. In addition to property 3, allow $n$ choices of node, at most $N^{d+1}$ choices of the path images defining $U$, and at most $N^{K+1}$ choices of $W$. These fix the local inputs, with the length chosen by (1).

Since $`N^{3K}\exp(-\sqrt N/8)\lt1/4`$, some path has the sum-of-squares event and no quarter depletion of any such set of size at least $`\sqrt N`$. By property 2 no first failure is possible. Each node lands in the common neighbourhood specified by the path, so the full injection preserves every required edge.

[Checks and scope](ANCESTOR-CHECKS.md) · [Clique separators](SEPARATORS.md) · [General coefficient problem](README.md)
