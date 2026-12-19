# Random partial coloring from lists

This page describes the random process for the [list theorem](LIST.md). All graphs are finite and simple. We have a graph $`F`$ of maximum degree at most $`Q`$, a list $`A_x`$ of exactly $`Q`$ colors at each vertex $`x`$, and tests $`T`$ of size $`s\le Q`$. All estimates here are for one specified vertex, set or test at a time. The [local lemma argument](LIST.md#simultaneous-choice) will impose the final requirements together.

## Parameters and two kinds of vertices

Set

```math
 p=10^{-4},\qquad \alpha=a^3,\qquad
 \lambda=\alpha^3,\qquad \varepsilon=\alpha^{1000}.
```

First choose the absolute constant $`a>0`$ sufficiently small, then $`Q`$ sufficiently large. In particular $`\alpha\log(1/\varepsilon)`$ tends to zero with $`a`$. Take a fixed partition of $`[\varepsilon,1]`$ of mesh at most $`\varepsilon^4`$, with $`p`$ and $`1/2`$ as division points. Its size depends only on $`a`$. We write $`e^{-\Omega(n)}`$ for an upper bound $`K e^{-k n}`$ with positive constants allowed to depend on $`a`$ and the partition.

Write $`N(x)=N_F(x)`$, $`d(x)=|N(x)|`$. Call a vertex **flexible** if it meets at least one condition below.

1. $`Q-d(x)\ge a^2 Q`$.
2. $`D_x=\sum_{y\in N(x)} |A_y\setminus A_x|\ge a^2 Q^2/4`$.
3. At least $`a^2Q^2`$ unordered pairs of vertices in $`N(x)`$ are nonadjacent.

Other vertices are called **rigid**. Flexibility gives extra available colors. Rigidity allows a comparison with [injections on disjoint blocks](BLOCKS.md).

## First trial

Independently at every vertex, with probability $`\alpha`$ make a proposal drawn uniformly from its list. Keep a proposal if no neighbor made the same proposal. All other vertices, including unsuccessful proposers, are available for the later rounds. The kept coloring is proper.

For any given $`x`$, at most $`2\alpha Q`$ neighbors propose except with probability $`e^{-\Omega(Q)}`$. For any given test $`T`$, at most $`2\alpha s`$ of its vertices propose except with probability $`e^{-\Omega(s)}`$. Both estimates follow from binomial tails.

### First singletons

With failure probability $`e^{-\Omega(s)}`$, the kept colors give at least $`\alpha s/4`$ singletons in $`T`$. First expose proposals outside $`T`$. Except with probability $`e^{-\Omega(Q)}`$ each member of $`T`$ has at most $`2\alpha Q`$ proposing neighbors outside it, by a union bound.

Now count colors proposed exactly once in $`T`$, by a vertex with no outside neighbor proposing that color. For each vertex the conditional probability of contributing is at least $`\alpha(1-2\alpha)(1-\alpha)`$, by a union bound for the other members of $`T`$ after fixing its proposal. The count changes by at most two under a change at one vertex, since only two colors can be affected. Bounded differences gives the claim.

### Extra colors at flexible vertices

Let $`m_x`$ count neighbors of $`x`$ keeping a first-trial color and let $`S_x`$ be $`m_x`$ minus the number of distinct such colors in $`A_x`$. For a vertex satisfying condition 2 or 3,

```math
 \Pr(S_x\lt\lambda Q)\le e^{-\Omega(Q)}. \tag{1}
```

Expose the proposals outside $`N(x)`$. As before, with failure probability $`e^{-\Omega(Q)}`$, each $`y\in N(x)`$ has at most $`2\alpha Q`$ proposing neighbors outside that set. Fix such an exposure.

Under condition 2 count colors outside $`A_x`$ proposed exactly once in $`N(x)`$, with no matching proposal at an outside neighbor of the proposer. Each contributes one to $`S_x`$. The conditional expectation is at least

```math
 (D_x-2\alpha Q^2)(\alpha/Q)(1-\alpha).
```

If only condition 3 of these two holds, count colors in $`A_x`$ proposed by exactly two members of $`N(x)`$, a nonadjacent pair, with no matching proposal at an outside neighbor of either. Again each contributes one to $`S_x`$. For every nonedge $`yz`$ in the neighborhood, there are at least

```math
 Q-|A_y\setminus A_x|-|A_z\setminus A_x|-4\alpha Q
```

candidate colors for this pair after the outside exclusions. Summing, there are at least $`a^2Q^3-QD_x-4\alpha Q^3\ge a^2Q^3/2`$ pair and color choices. Each contributes with conditional probability at least $`(\alpha/Q)^2(1-\alpha)`$. Requiring exactly two proposals in the neighborhood prevents double counting.

In both cases the expectation is at least $`2\lambda Q`$ for sufficiently small $`a`$. Changing one of the independent proposals in the neighborhood alters the count by at most two. Bounded differences proves (1).

## Later rounds

Independently assign each remaining vertex a uniform time in $`[0,1]`$. Ignore the vertices with time below $`\varepsilon`$. Process the partition intervals in decreasing order, breaking endpoint ambiguities arbitrarily. In the round with interval $`(t-w,t]`$ of length $`w`$, every vertex in this interval proposes a uniform color from its list avoiding the colors already kept by its neighbors. Use independent choices given the past. If there is no choice, make no proposal. Keep a proposal if no neighbor in this round proposes the same color. Vertices that fail in this phase are left uncolored, with no further attempts.

The proposal can be sampled by using the first available color on a fresh independent tape of uniform draws from the original list. If the available set is nonempty the tape succeeds almost surely. This representation will permit [erasures](LIST.md#erasures) after the last round. All choices at distinct vertices use independent randomness, apart from the dependence of the available sets on earlier rounds.

### Schedule estimates

Fix the first trial. For any fixed set $`U`$ of size at most $`2n`$, let $`u`$ count its remaining vertices. Except with probability $`e^{-\Omega(n)}`$, the number scheduled in each interval differs from $`wu`$ by at most $`\varepsilon^2 w n`$. Use the same bound for $`[0,\varepsilon]`$ with length $`\varepsilon`$. These are binomial estimates with a constant number of intervals, all of positive constant length.

We use this estimate on $`N(x)`$ and on each block with $`n=Q`$, and on $`T`$ and each of its two kinds of vertices separately with $`n=s`$. In particular, at most $`2\varepsilon s`$ members of $`T`$ are ignored in the last interval below $`\varepsilon`$. At most $`2w Q`$ members of a neighborhood and at most $`3w Q`$ members of a block are in a round of length $`w`$.

### Availability

At $`x`$ in a round with upper endpoint $`t`$, the number of available colors is at least

```math
 Q-m_x+S_x-(1-t)(d(x)-m_x)-\varepsilon^2 Q
 =
 t(Q-m_x)+(1-t)(Q-d(x))+S_x-\varepsilon^2Q
```

whenever the schedule estimate holds for its neighborhood. This charges one color for every earlier scheduled neighbor, even unsuccessful ones. If $`m_x\le2\alpha Q`$ and the estimate on $`S_x`$ holds when applicable, the number is at least $`Q g_x(t)`$, where

```math
 g_x(t)=(1-3\alpha)t+
 \begin{cases}
 \lambda &\text{if }x\text{ is flexible and }t\le1/2,
 \\ 0 &\text{otherwise}.
 \end{cases} \tag{2}
```

Indeed condition 1 gives $`(1-t)(Q-d(x))\ge a^2Q/2`$ in the indicated range, and $`\varepsilon^2\le\alpha t`$. Thus every specified vertex has this guarantee throughout, except with probability $`e^{-\Omega(Q)}`$. It holds for **all** later proposal histories given these initial and scheduling conditions. In particular $`g_x(t)\ge\varepsilon/2`$.

### Discarded proposals

For $`U=T`$ with $`n=s`$ or a block with $`n=Q`$, at most $`\varepsilon n`$ members are discarded owing to same-round collisions in all later rounds together, except with probability $`e^{-\Omega(n)}`$.

Use the schedule estimates for $`U`$ and for the neighborhoods of its vertices, and the initial conditions for (2) there. The failure bound includes these exceptions by a union bound. Fix this first trial and schedule. In a round of length $`w`$, given the preceding history, first expose proposals outside $`U`$. Of the at most $`3wn`$ proposers inside, count those hitting a proposal of a neighbor outside, plus the number whose color occurs more than once among the proposals inside. This upper bounds discards, even if some matches are on nonedges.

For each proposer the first probability is at most $`2wQ/(\varepsilon Q/2)`$. For the second, fix its choice and sum the matching probabilities of the others, at most $`3wn/(\varepsilon Q/2)`$. Thus the expected upper bound is at most $`30w^2 n/\varepsilon\le\varepsilon w n/2`$. Changing one inside proposal alters the bound by at most three, using that the number counted with multiplicity at least two is the total number of proposers minus the number of singletons. Bounded differences gives at most $`\varepsilon w n`$ except with probability $`e^{-\Omega(n)}`$. The conditional estimates are uniform over the earlier history. Sum over the fixed partition.

Consequently the number of uncolored vertices in a specified test before erasures is at most $`3\varepsilon s`$, except with probability $`e^{-\Omega(s)}`$. The next step is to show that many more singletons survive. [Comparison for rigid vertices](BLOCKS.md) · [Survival and completion](LIST.md)
