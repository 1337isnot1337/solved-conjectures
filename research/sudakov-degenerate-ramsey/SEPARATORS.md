# Reusing Ramsey embeddings at clique separators

**Partial result toward [Sudakov's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1610).** A graph can be built from pieces, joining each new piece to a small old clique. We prove a bound exponential in the largest local parameter and linear in the total order. Neither the number of joins nor their depth occurs in the exponent. We can also intersperse steps with arbitrary earlier neighbours under the position condition below.

## 1. The bound

A *batch partition* of a graph consists of ordered parts. Each vertex has at most $D$ neighbours in its own and earlier parts combined. Put $L=256D$. Assign an $L$-subset of $[M]$ to each vertex. Require disjoint assignments along edges between different parts. This is exactly the hypothesis of the [ordered partition theorem](BATCHES.md), allowing unused positions.

**First form.** Take integers $`D\ge1`$, $`M\ge256D`$. Start with the empty graph. At each step take any fresh graph admitting a batch partition with these parameters. Join it completely to any old clique of size at most $M$, possibly empty. Every $n$-vertex graph $H$ obtainable this way, including after any final edge deletions, satisfies

```math
 r(H,H)\le n\,2^{20480 M}. \tag{1}
```

In particular the desired coefficient $`2^{O(d)}`$ holds for $d$-degenerate graphs with such a construction using $M=O(d)$. Here are three features of the result.

- Each piece can have maximum degree $D$, with no further conditions. More generally its edges between parts can form a bipartite graph with arbitrary degrees in the forward direction, using $M=512D$. Different pieces need no compatible colouring.
- For a tree decomposition, root the tree and complete every intersection of neighbouring bags to a clique. Suppose the intersections have size at most $M$ and the graph on the vertices first appearing at each bag, including its new completion edges, has the required partition. Apply (1) in parent-before-child order. The old vertices of the bag are its intersection with the parent, already a clique. Completing its join to the new vertices covers all edges first encountered at this bag. A bag with no new vertices needs no step.
- The [nested cones obstructing the earlier bound](BATCHES.md#why-2-by-itself-does-not-finish-the-conjecture) now take a single new vertex at a time, with its ancestors as the old clique. At height $h$ we may take $D=1$ and $`M=\max(256,h)`$, in place of the former quadratic position cost.

**More general form.** There are two kinds of steps. Each vertex $u$ receives a set $B_u$ of positions in the **global** $[M]$.

1. In an ordinary step insert one part. For its vertices count all earlier steps and their own part toward the bound $D$ on neighbours. Choose $`B_v\subseteq[M]`$ of size $L$ for each new vertex $v$, disjoint from $B_u$ for every earlier neighbour $u$. Positions within the same step may overlap.
2. In a join step insert a piece as in the first form with its own **local** batch partition and positions. For every new $v$ set $`B_v=\bigcup_{u\in S}B_u`$, where $S$ is the old clique used for the join. The union for an empty clique is empty.

Then (1) still holds, including after final edge deletions. With join steps only the global sets stay empty. With ordinary steps only this gives the ordered partition theorem. For example, after arbitrarily many join steps we can insert an independent set with any prescribed lists of at most $D$ earlier neighbours, even when none of those lists spans a clique.

It suffices to embed the completed graph. We use the clique trials of [Draganić–Sudakov, `2](https://arxiv.org/pdf/2612.02430v1#page=7), the choice of clique order of [Chen–Lin, Lemma 2.1](https://arxiv.org/pdf/2612.04043v1#page=5), and the comparison of random choices from [Lee, `4](https://arxiv.org/pdf/1505.04773v2#page=12) as in [the batch proof](BATCHES.md). The extra requirement is that **every** clique created must be ready for use as a separator. It does not suffice that one witness clique sees it. We preserve membership in a family with many extensions, including when the witness positions retained by different vertices differ.

## 2. A family closed under taking subsets

Put $`\xi=2^{-1024M}`$, $`N=n\xi^{-20}`$, $`\theta=\xi^2N`$. Take any two-colouring of the complete graph on a vertex set $V$ of size $N$. In some colour there are at least $`2^{-192M^2}N^{8M}`$ ordered cliques of size $8M$. Indeed, every set of size $`4^{8M}`$ contains a monochromatic one by the elementary diagonal Ramsey bound. Count containing sets and choose the more frequent colour, giving at least $`\tfrac12(N/(2\cdot4^{8M}))^{8M}`$ ordered cliques.

In this colour iteratively discard all surviving $8M$-cliques containing a set of size $a$ at most $4M$ with positive but fewer than $`2^{-256M^2}N^{8M-a}`$ surviving ordered completions. For each unordered set, count completions in a fixed order of its elements followed by an ordered list of the remaining vertices. The set can cause a deletion only once. Charging ordered full cliques, we discard at most

```math
 \sum_{a=0}^{4M}\binom Na \binom{8M}a a!\,2^{-256M^2}N^{8M-a}
 \le 2^{8M-256M^2}N^{8M}.
```

Thus some survive. Let $`\mathcal F`$ consist of all subsets of surviving cliques. We call them faces. A list forming a face must have distinct entries.

Fix a face $Q$ of size at most $4M$. Its link consists of faces disjoint from $Q$ whose union with $Q$ is a face. If $p_j$ denotes the number of ordered link faces of size $j$ divided by $N^j$, then $`p_{3M}\ge2^{-256M^2}`$ by dropping coordinates. These densities are nonincreasing. There are at least $M/L$ whole increments of size $L$ starting from $M$ and ending at or before $3M$. Telescoping gives a length $m$ with

```math
 M+L\le m\le 3M,\qquad p_{m-L}/p_m\le2^{256ML}. \tag{2}
```

## 3. Trials in a link

First choose a uniform ordered link face $`W=(w_1,\ldots,w_m)`$. For each vertex $v$ using this link let $S_v$ be its $L$ trial positions. At a trial $`i\in S_v`$ it proposes to omit $`O=S_v\cap[1,i]`$ from $W$. If placed then, it records $O$ as its omission set.

A list $x$ of at most $D$ earlier neighbour images in this process comes with a graph on the entries (their target adjacencies) and sets $`O_j\subseteq[m]`$ of positions omitted by the corresponding vertices. For the moment allow arbitrary such data. For every clique $C$ of the list graph, including the empty clique, let $x_C$ be the indicated sublist. A candidate $b$ in $`A_i(S_v,x)`$ must make

```math
 \left(b,\ x_C,\ W_{[m]\setminus(O\cup\bigcup_{j\in C}O_j)}\right)
 \quad\text{a link face for every such }C. \tag{3}
```

Use inherited data on every prefix. With $i$ fixed, these candidate sets decrease as we lengthen the prefix. No position of $S_v$ at most $i$ is used to define them. A witness at $i$ means that $w_i$ is a candidate.

For each bare list $y$ of length at most $D$, let $F(y)$ be the maximum $`t\ge1`$ for which one choice of $S_v$, graph and omission sets has the following property. At least $L-D$ of the trials have a prefix $x$ of $y$ with a witness and $`|A_i(S_v,x)|\le\theta/t`$. Include the empty and full prefixes. Use zero if there is no such choice. A witnessed set is nonempty, so the maximum is finite.

For fixed data and $y$, the probability that this property holds is at most

```math
 2^L 2^{256ML}(\xi^2/t)^{L-D}. \tag{4}
```

Indeed specify $L-D$ witness trials and expose the ordered face outside $S_v$. Fill $S_v$ in decreasing order. At a specified trial all the candidate sets are determined. Their nesting bounds the union of those of size at most $`\theta/t`$ by $`\theta/t`$. Allow $N$ choices elsewhere. Divide by $p_mN^m$ and apply (2).

There are at most $`2^{M+D^2+3MD}\le 2^{5MD}`$ choices of data including $S_v$. With $s=16D$, integrate the tail, using $`L-D=255D>2s`$, to obtain

```math
 \mathbb E F(y)^{2s}\le 2^{1+L+256ML+5MD}\xi^{2(L-D)}\le\xi^{440D}.
```

The factor two covers the probability at one and the integral from one. Sum the means over lengths to fix $W$ such that

```math
 N^{-r}\sum_{y\in V^r}F(y)^{2s}\le\xi^{300D}\qquad(0\le r\le D). \tag{5}
```

Fix one such $m,W$ for each possible $Q$ separately. The maximum over data is important because omission sets in a run will depend on earlier choices.

## 4. How the links fit together

Use $`Q=\varnothing`$ and its fixed $W$ for the global process. We maintain the following invariant for every clique $C$ already embedded. Write $`\phi`$ for the embedding and $O_u$ for the recorded **global** omissions, always contained in $B_u$. Then

```math
 \left(\phi(C),W_{[m]\setminus\bigcup_{u\in C}O_u}\right)
 \quad\text{is a face of }\mathcal F. \tag{6}
```

For an ordinary step take $S_v=B_v$ and use (3), listing earlier neighbours from the entire construction. This preserves (6) because every new clique through $v$ uses a clique of these neighbours.

For a join to the old clique $S$, let $Q$ consist of $`\phi(S)`$ and the global positions outside $`\bigcup_{u\in S}B_u`$. This is a face by (6) and has at most $M+3M$ vertices. Work in its link with the fixed local face and the trial sets of the new piece. Use only earlier neighbours **inside the piece** in (3), with local omissions and local trial indices. Membership in the link enforces all edges of the join. The local version of (6) holds in this link, by the same argument for ordinary steps. In particular each clique of the piece together with $Q$ is a face of $`\mathcal F`$. Give all new vertices the global omissions $`O_v=B_v=\bigcup_{u\in S}B_u`$. Every clique meeting the piece and the old graph uses old vertices in $S$. Dropping unneeded entries from the face just obtained proves (6), also for cliques entirely inside the piece.

In either process consider a vertex still waiting for trial $i$. Every earlier neighbour in a preceding part of that process has omissions disjoint from its trial set, by the position condition. In the same part any already placed neighbour omitted only earlier positions. Consequently $w_i$ is still among the retained positions of every clique of the list. Taking subsets of (6), or its local version, proves (3) for $b=w_i$. Distinctness follows as part of face membership.

## 5. The embedding and its estimates

We give the probability details because a separate injectivity estimate for each piece would not suffice. A part in the following argument is either an ordinary step or a single part in a join step. Use its applicable link throughout. For a bare image list $x$ of length $r$ put

```math
 P(x)=\sum_{a=0}^{D-r}N^{-a}\sum_{z\in V^a}F(x,z)^s .
```

We have $`P(x)\ge F(x)^s`$, $`\sum_{b\in V}P(x,b)\le NP(x)`$ for $`r\lt D`$, and by Cauchy–Schwarz and (5),

```math
 N^{-r}\sum_{x\in V^r}P(x)^2\le (D+1)^2\xi^{300D}\le \xi^{290D}. \tag{7}
```

At entry to the part let $X_v$ list the images of earlier neighbours from preceding parts of this process in a fixed vertex order. Put $`a_v=P(X_v)`$, $B=2D$, $`R=8D/\xi^2`$ and

```math
 z_v=\left(2(BR)^D a_v\right)^{1/(s-D)},\qquad
 \lambda_v=\max\left(1,\max_u z_u B^{-\mathrm{dist}(u,v)}\right).
```

Distances are inside the part with zero contribution across components. Hence $`\lambda_u\le B\lambda_v`$ for adjacent vertices there.

Process trials $1$ through $M$ in order. A waiting vertex is active if it has the trial and the set in (3) has size at least $`\theta/\lambda_v`$. Its list starts at $X_v$ and appends same-part neighbours in placement order. Choose a maximal independent set of active vertices, processing them consecutively with all ties fixed. Their lists do not change within the trial. At the placement of $u$ require an unused candidate $b$ that satisfies

```math
 P(x,b)\le R\lambda_u P(x) \tag{8}
```

for each still waiting neighbour in this part with current list $x$. Choose uniformly among such candidates if there are at least half as many as in (3). Otherwise fall back to an independent uniform element of $V$. After the trials, use the same fallback for any leftovers in a fixed order. Always update histories, recording empty trial omissions for leftovers. On histories where a join would request an invalid $Q$, use the empty face instead. These conventions define all transitions even on failed paths.

Until a first fallback, (8) implies at every list of $v$ that

```math
 F(x)^s\le P(x)\le a_v(BR)^D\lambda_v^D\le\lambda_v^s/2. \tag{9}
```

A leftover vertex would have been active in at most $D$ of its trials since each such trial placed a different neighbour by maximality. In all its other trials it had a witness by Section 4. Those lists are prefixes of the final list with the same data. Thus $`F(x)\ge\lambda_v`$ for the final list, contradicting (9). A first fallback can only be caused by a shortage at an active trial.

### A bound uniform over the steps

As in the [likelihood argument](BATCHES.md#4-the-cost-of-exceptional-lists), neutralize any fixed set $I$ of target vertices by using independent uniform images at their placements, keeping schedules and updates otherwise unchanged. Let

```math
 Z=\max_{I,v}\mathbb E_I\lambda_v^{2D},\qquad K=2/\xi^2 .
```

This is finite. At every placement of $u$ the conditional probability of any prescribed image is at most $`K\lambda_u/N`$. For a given $v$ let $T$ consist of the $r$ vertices supplying $X_v$. Compare a path under $I$ with the same path under $`I\cup T`$. Only the transitions at $T$ can change their probabilities, with ratio at most $`K^r\prod_{u\in T}\lambda_u`$. The weights and schedule on a fixed history are identical. Thus

```math
 \mathbb E_I a_v\le
 K^r\left(\mathbb E_{I\cup T}a_v^2\right)^{1/2}
 \left(\mathbb E_{I\cup T}\prod_{u\in T}\lambda_u^2\right)^{1/2}
 \le K^D\xi^{145D}\sqrt Z . \tag{10}
```

For the first factor, the function $P$ in $a_v$ is fixed globally for ordinary steps. For a join step its link is fixed **before any vertex of $T$ is placed**, since only vertices in this piece enter $T$. In either case, conditional on the history fixing the link, the neutralized tuple is uniform on $V^r$. Its draws can be made in advance and used at the scheduled times. This proves applicability of (7). The other factor uses Hölder and $`r\le D`$.

At most $D^j$ vertices in the part are at distance $j$ from $v$. Bound the maximum above one in $`\lambda_v^{2D}`$ by a sum using exponent $`s-D\ge2D`$ on terms exceeding one. The distance series sums to at most two. By (10),

```math
 Z\le 1+4(BRK)^D\xi^{145D}\sqrt Z\le 1+\tfrac14\sqrt Z .
```

Here $`BRK=32D^2\xi^{-4}`$. Thus $`Z\le2`$.

### One collision estimate for the entire graph

In the ordinary unmodified run, with probability at least $3/4$,

```math
 \sum_v\lambda_v^{2D}\le8n. \tag{11}
```

This also bounds the sum of the weights by $8n$. Every active set on (11) has size at least $`\theta/(8n)^{1/(2D)}\ge\sqrt N`$.

For any fixed possible set $A$ from (3) of size $a$, let $Y$ count all hits on $A$, including repetitions, in every step. The conditional probability of a hit is at most $`K\lambda_u a/N`$ at the placement of $u$. Iterating the conditional exponential moment for an indicator gives

```math
 \mathbb E\exp\left(Y-(e-1)K(a/N)\sum_u\lambda_u\right)\le1 .
```

The next weight is known before each draw. Since $`8(e-1)Kn/N\le 1/8`$, the probability of (11) together with $`Y\ge a/4`$ is at most $`\exp(-a/8)`$. We have not conditioned the draws on (11).

There are fewer than $N^{10M}$ such sets in all links. Allow $N^{4M+1}$ choices of $Q$, which fixes the ordered face, and $N^{D+1}$ choices for the bare list. The data and trial index give at most $`M2^{5MD}`$ further choices. As $`N\ge2^{20480M}`$, we have $`N^{10M}\exp(-\sqrt N/8)\lt1/4`$. Thus some path has (11) and fewer than a quarter of every such set of size at least $`\sqrt N`$ used over the whole path.

At an active placement of $u$, (8) excludes at most $`DN/(R\lambda_u)=\theta/(8\lambda_u)`$ candidates by the averaging inequality. This is at most one eighth of the set. Together with used images it leaves over half. The first fallback is impossible. We obtain a monochromatic injection by (6), proving (1).

## 6. A remaining obstruction

The improvement for nested cones does not give (1) with $M=O(d)$ in general. Here is a family on which even the more general construction needs $M$ of quadratic order. This is a lower bound on the parameter alone.

Let $`h\ge4`$ and $t=h^4$. Start with a pool of $t$ independent vertices. For every pair in it create its own new pool of $t$ independent vertices, each adjacent to both members of the pair. Continue for $h$ levels of pools including the first, joining each new pool to **all** ancestral pairs on its branch. There are no other edges. The order is $`n=t\sum_{j=0}^{h-1}\binom{t}{2}^j`$ and the degeneracy is $2(h-1)$. Indeed the level order gives the upper bound, and even the minimum degree is $2(h-1)$ since a nonterminal vertex has at least $t(t-1)$ neighbours in child pools.

Suppose a construction in the more general form produces this graph after edge deletions. Work in its completion. We may assume $`M\lt h^2`$. Every clique in the completion has size at most $M+D+1$. Look at the last step meeting it. In an ordinary step a last vertex sees at most $D$ others in its own and earlier steps. In a join step there are at most $M$ old vertices of the clique and at most $D+1$ inside the piece by its batch condition.

Choose two vertices in the first pool nonadjacent in the completion. Given such a pair, consider its child pool. For each parent discard children appearing before or in its own part, taking the construction order of steps refined by the internal parts of each join. This discards at most $M+D$ per parent since all children are neighbours. Among the survivors at least half are of one of the following two types.

- They are inserted by ordinary steps.
- They lie in the join step of the later parent, in strictly later internal parts than any parent in that step.

Indeed a child in a strictly later join would force both parents into its old clique. The two parents were chosen nonadjacent. Retain a larger type. It contains at least $`(t-2(M+D))/2>M+D+1`$ vertices, so we can choose a new pair nonadjacent in the completion. Continue to the last pool.

From the second level on, the selected pairs in join steps all lie in one and the same piece, in strictly increasing internal parts across levels. Once an ordinary pair occurs, all subsequent pairs are ordinary, in strictly later steps. Taking one representative from each pair of the more frequent type gives a clique of size $`k\ge(h-1)/2`$, either in distinct internal parts of one join step or in distinct ordinary steps. Thus $`D\ge k-1`$ and the $k$ position sets are pairwise disjoint in the same system. We obtain $`M\ge256Dk\ge256k(k-1)`$. In particular $`M=\Omega(h^2)`$ although $`d+\log n=O(h\log h)`$.

The general [coefficient conjecture](README.md) and the [logarithmic conjecture](LAYERS.md) both remain open. See the [source and verification record](SEPARATOR-CHECKS.md).
