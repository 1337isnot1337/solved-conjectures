# One-sided gluing of complete bipartite blocks

**Partial theorem toward Erdős #713.** The proof concerns ordinary edge extremal numbers in simple graphs, with no restriction on the host graph. See the [full target](README.md).

## Statement

Fix integers $2\le s\le t$ and $k\ge1$. Build $H$ from $k$ copies of $K_{s,t}$, each with its sides designated $A$ (size $s$) and $B$ (size $t$), as follows. After the first block, identify one $A$ vertex of a fresh block with any existing $A$ vertex. All other vertices of the fresh block remain new. Set $a=1+k(s-1)$ and $\eta=(1-1/s)/a$. Then

```math
\mathrm{ex}(n;K_{s,t})
\le \mathrm{ex}(n;H)
\le \frac{(t-1)^{1/s}}{2}n^{2-1/s}+O_H(n^{2-1/s-\eta}).
```

In particular, for $s=2$,

```math
\mathrm{ex}(n;H)\sim \frac{\sqrt{t-1}}{2}n^{3/2}.
```

The upper bound also applies when the larger side of a block has size at most $t$, since the resulting graph is a subgraph of the corresponding uniform construction. If one of the blocks is $K_{s,t}$, the lower bound continues to hold. Different articulation vertices may occur in one block, so the construction includes chains as well as bouquets.

## Proof

Let $G$ be an $H$-free graph on $n$ vertices. Write $h=v(H)$, $b=kt$ and $M=(h-1)(s+t-1)$. The lower bound follows since $H$ contains $K_{s,t}$. The upper bound uses the following deletion order.

Start with all vertices in a set $U$ of possible images of the $A$ vertices. For $v\in U$, consider copies of $K_{s,t}$ with $v$ in the size-$`s`$ part and with that entire part in $U$. The size-$`t`$ part may use any vertices of $G$. If every vertex of a nonempty $U$ has $h$ such copies pairwise disjoint outside the root $v$, then $G$ contains $H$. Indeed, embed the first block by choosing any root of $U$ and one of its copies. For each subsequent block, the shared vertex already has its image in $U$. Each previously used vertex other than the shared vertex rules out at most one of its $h$ choices. At least one choice remains, and all new $A$ images still belong to $U$. This proves the embedding claim by induction over the blocks.

Consequently some $v\in U$ has fewer than $h$ pairwise disjoint copies outside its root. Choose a maximal such family and let $S_v$ be the union of its vertices other than $v$. The set $S_v$ has size at most $M$ and meets every rooted copy in the current set of candidates. Remove $v$ from $U$ and repeat. This orders the vertices of $G$. Removal from $U$ still allows the same vertex to be a common neighbor.

For an $s$-set $Q$, let $v$ be its first vertex in this order and let $d(Q)=|\bigcap_{x\in Q}N(x)|$. When $v$ was deleted as a candidate, the entire set $Q$ lay in $U$. If $Q\cap S_v=\varnothing$, there are at most $t-1$ common neighbors of $Q$ outside $S_v$. Otherwise $Q$ and $t$ such neighbors produce a rooted copy avoiding $S_v$, a contradiction. The sides of this copy have disjoint vertex sets because a common neighbor of $Q$ is outside $Q$ in a simple graph.

Write $D$ for an integer upper bound on the maximum degree, with $1\le D\le n$. For each fixed first vertex $v$ there are at most $M\binom{n-2}{s-2}$ choices of $Q$ meeting $S_v$, each with $d(Q)\le D$. For the other choices of $Q$, count excess common neighbors by choosing $w\in S_v\cap N(v)$ and choosing the other $s-1$ vertices of $Q$ in $`N(w)\setminus\{v\}`$. There are at most $M\binom{D-1}{s-1}$ such choices with multiplicity. Thus

```math
\begin{aligned}
\sum_{w\in V(G)}\binom{d(w)}s
&=\sum_{Q\in\binom{V(G)}s}d(Q)
\\ &\le (t-1)\binom ns
  +Mn\left(D\binom{n-2}{s-2}+\binom{D-1}{s-1}\right)
\\ &\le (t-1)\binom ns+O_H(Dn^{s-1}).
\end{aligned}
```

Here $d(w)$ is the degree of $w$, and binomial coefficients vanish when the lower index exceeds the upper index. For integer $d\ge0$, $`s!\binom ds\ge(\max\{0,d-s+1\})^s`$. Convexity and the displayed bound show that

```math
\left(\max\left\{0,\frac{2e(G)}n-s+1\right\}\right)^s
\le (t-1)n^{s-1}+O_H(Dn^{s-2}).
```

Since $t-1>0$, taking an $s$-th root gives

```math
 e(G)\le \frac{(t-1)^{1/s}}2 n^{2-1/s}+O_H(n+Dn^{1-1/s}).
```

To control the degree term, observe that $H$ embeds in $K_{a,b}$. The original $H$-free graph therefore satisfies

```math
\sum_{v\in V(G)}\binom{d(v)}a\le (b-1)\binom na.
```

For $D\ge2a$, a vertex of degree at least $D$ satisfies $d(v)=O_a(D^{1-a}\binom{d(v)}a)$. Delete all edges incident to such vertices, retaining the vertices as isolates. The loss is $O_H(n^aD^{1-a})$. The new graph remains $H$-free and has maximum degree at most $D$, so apply the previous inequality there. Taking $D=\lceil n^{1-\eta}\rceil$ balances $Dn^{1-1/s}$ and $n^aD^{1-a}$ at order $n^{2-1/s-\eta}$. This proves the upper bound. For $s=2$, Füredi's asymptotic for $K_{2,t}$ supplies the matching lower coefficient. [Füredi, New asymptotics for bipartite Turán numbers](https://doi.org/10.1006/jcta.1996.0067)

## Relation to prior work and the gap

Dong, Gao and Liu's Theorem 1.5 gives order-of-magnitude preservation when two copies of the same bipartite graph are joined at vertices on the same side. Their proof keeps a fixed fraction of edges across a partition. The count above preserves the Kővári–Sós–Turán coefficient for complete bipartite blocks because each $s$-set can be assigned to its first root removed, with every possible common neighbor still available. Desai studies the spectral extremal number of bouquets of even cycles, including bouquets of quadrilaterals. The argument here works for edge counts and multiple different articulation vertices. [Dong–Gao–Liu](https://arxiv.org/abs/2501.12953) · [Desai](https://arxiv.org/abs/2303.15635)

For $s>2$ the upper coefficient may exceed the known or actual coefficient of $K_{s,t}$. The proof does not compare the two exact coefficients in that regime. If later blocks must attach through $B$, the surviving-candidate argument gives no guarantee for the new $B$ images. A general bipartite block may also require structure among several neighborhoods rather than only the cardinality of one common neighborhood. These are missing steps toward the full conjecture.
