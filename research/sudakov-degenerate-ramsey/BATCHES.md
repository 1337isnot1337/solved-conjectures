# Reusing clique positions for degenerate Ramsey embeddings

Let $`H`$ be a graph on $`n\ge1`$ vertices with an ordered partition into nonempty parts. Write $`J`$ for the spanning subgraph consisting only of edges **between** parts. Suppose that

```math
 \text{each vertex has at most }D\text{ neighbours in its own and earlier parts combined}.
 \tag{1}
```

Here $`D\ge1`$ is an integer. There is no bound on the number of later neighbours or the number of parts. Let $`\chi_b(J)`$ denote the least $`M`$ such that each vertex can be assigned $`b`$ positions from $`[M]`$ with disjoint assignments at endpoints of every edge of $`J`$.

**Theorem.** Under (1),

```math
 r(H,H)\le n\, 2^{O(\chi_{256D}(J))}.
 \tag{2}
```

The constant is absolute. The positions of adjacent vertices **inside** a part may be identical. Positions can be reused even when the vertices in one part have many different assignments.

## Scope

- With a single part, (2) recovers the maximum-degree order of [Draganić and Sudakov](https://arxiv.org/abs/2612.02430). With one vertex per part in a degeneracy order it implies the [Chen–Lin bound](https://arxiv.org/abs/2612.04043), since $`\chi_{256D}(H)\le256D\chi(H)`$.
- If the edges between parts form a bipartite graph, (2) gives $`n2^{O(D)}`$ even for unbounded maximum degree and chromatic number. For example, replace the vertices of a bipartite $`d`$-degenerate graph by arbitrary graphs of maximum degree $`d`$. Order these parts by a degeneracy order of the base. Along each base edge add any bipartite graph in which a vertex of the later part has at most one neighbour in the earlier part. Now $`D=2d`$ works, including with cliques of order $`d+1`$ inside the parts and with arbitrarily large later degrees. A fixed proper colouring of the base with more colours works as well.
- Write $`\chi_f(J)`$ for the fractional chromatic number. Equivalently, a distribution on independent sets of $`J`$ can give each vertex inclusion probability at least $`1/\chi_f(J)`$. Sample $`\lceil 16\chi_f(J)(256D+\log_2(2n))\rceil`$ sets independently. By the binomial lower-tail bound and a union bound, some sample covers every vertex at least $`256D`$ times. Retain any $`256D`$ of those positions per vertex. Thus

```math
 \log_2 r(H,H) \ll \chi_f(J)(D+\log_2(2n)).
 \tag{3}
```

In particular, [Conlon–Fox–Sudakov Conjecture 2.16](https://people.math.ethz.ch/~sudakovb/ramsey-survey.pdf#page=19) holds for bounded fractional chromatic number, taking singleton parts and $`D=\max(1,d(H))`$. More generally (3) suffices when $`\chi_f(J)`$ is bounded and $`D=O(d(H)+\log(2n))`$. The elementary lower bound is recalled in the [order-dependent estimates](LAYERS.md#significance). The logarithmic conjecture and [Sudakov's stronger coefficient conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1610) remain open in general.

## Why (2) by itself does not finish the conjecture

For an integer $`h\ge2`$, put $`t=h^3`$. Start with one vertex. At each of $`h-1`$ iterations take $`t`$ disjoint copies of the preceding graph and add a new vertex adjacent to everything in them. The final graph has degeneracy $`h-1`$ by the ancestor order and a clique of order $`h`$. Its order is $`n=1+t+\cdots+t^{h-1}`$.

Consider **any** ordered partition satisfying (1). If $`D\ge t`$, then $`256D`$ alone exceeds a constant times $`h^2`$. Otherwise the part of the top vertex meets at most $`D`$ copies, since all those vertices in its part are its neighbours. Choose a copy disjoint from that part and repeat inside it, keeping the original partition. The resulting $`h`$ ancestors, including the final leaf, form a clique of $`J`$. Since (1) implies $`D\ge h-1`$, we have $`\chi_{256D}(J)\ge 256Dh`$. Thus the optimized parameter on the right of (2) is at least of order $`h^2`$ in the exponent while $`d(H)+\log n=O(h\log h)`$. This is a limitation on the parameter. It gives no Ramsey lower bound beyond the usual one.

## Proof outline

We combine the ordered trials of [Draganić–Sudakov, `2](https://arxiv.org/pdf/2612.02430v1#page=7) with the block deletion count of [Chen–Lin, Lemma 2.1](https://arxiv.org/pdf/2612.04043v1#page=5). Each part starts a new series of trials. Earlier neighbours from *outside* the part preserve every position assigned to the vertex under consideration. Inside the part each new embedding preserves all positions still to come.

The images from earlier parts can already be highly constraining. We use the [prefix scores and weight propagation](README.md#5-controlling-all-later-choices-with-one-score-per-vertex) inside the current part only. A likelihood comparison with neutralized choices, as in [Lee, `4](https://arxiv.org/pdf/1505.04773v2#page=12) and the [core argument](CORE.md), controls the weights in expectation. Finally we allow overlapping candidate sets in every part. A conditional occupancy estimate ensures that a single run of the process can use them all injectively.

## 1. An ordered clique controlling all position sets

Take $`L=256D`$ and round the number of positions up to a multiple $`M`$ of $`L`$, at most twice the minimum. For each vertex $`v`$ fix its $`L`$ positions $`S_v\subseteq [M]`$ as in the theorem. Put

```math
 \xi=2^{-100M},\qquad N=n\xi^{-20},\qquad
 \theta=\xi^2 N,\qquad s=16D .
```

In any two-colouring on $`N`$ vertices there is a graph colour in which the density $`p_{2M}`$ of ordered $`2M`$-cliques is at least $`2^{-12M^2}`$. Here $`p_j`$ is the count of ordered cliques divided by $`N^j`$. Indeed every subset of size $`4^{2M}`$ contains such a monochromatic clique by the standard diagonal Ramsey bound. Double-count these subsets, take the more frequent colour and use $`N\ge2\cdot4^{2M}`$. This gives at least $`\frac12(N/2)^{2M}/(4^{2M})^{2M}`$ ordered cliques. Fix that colour. Its common neighbourhood operator is denoted by $`\Gamma`$, with the empty list giving the whole host $`V`$.

Telescoping the ratios at increments of $`L`$ between $`M`$ and $`2M`$ gives some $`m\in\{M+L,M+2L,\ldots,2M\}`$ with

```math
 p_{m-L}/p_m\le 2^{12ML}.
 \tag{4}
```

Choose a uniform ordered $`m`$-clique $`W=(w_1,\ldots,w_m)`$. We identify sublists of $`W`$ by their indices. For any $`L`$-set $`S\subseteq[M]`$ and $`i\in S`$ let

```math
 A_i(S,x)=\Gamma\!\left(x,\ W_{[m]\setminus(S\cap[1,i])}\right)
```

for a list $`x`$ in $`V`$. A witness at position $`i`$ for $`x`$ means $`w_i\in A_i(S,x)`$.

For a list $`y`$ of length at most $`D`$, let $`F_S(y)`$ be the largest real $`t\ge1`$ such that at least $`L-D`$ positions $`i\in S`$ each have some prefix $`x`$ of $`y`$ with a witness and $`|A_i(S,x)|\le\theta/t`$. Allow the empty prefix and the entire list. Use zero if no such $`t`$ exists. The maximum is finite since witnessed sets are nonempty.

For fixed $`S,y,t`$, a backwards count gives

```math
 \Pr(F_S(y)\ge t)
 \le 2^L 2^{12ML}(\xi^2/t)^{L-D},\qquad t\ge1 .
 \tag{5}
```

First expose the ordered clique on the positions outside $`S`$ and specify $`L-D`$ witness positions. Fill $`S`$ in descending order. For a specified position, all sets $`A_i(S,x)`$ for prefixes are already determined and nested. The union of those of size at most $`\theta/t`$ has size at most $`\theta/t`$. Count at most that many choices of $`w_i`$, and at most $`N`$ per other position. Divide by $`p_m N^m`$ and use (4).

Since $`2s=32D\lt L-D`$, integrating (5) gives $`\mathbb E F_S(y)^{2s}\le 2^{L+1+12ML}\xi^{2(L-D)}\le\xi^{400D}`$. The first factor two includes the atom at the lower cutoff and the integral from one. Summing the averages over at most $`2^M(D+1)`$ choices of $`S`$ and length, fix a clique for which

```math
 N^{-r}\sum_{y\in V^r}F_S(y)^{2s}\le\xi^{300D}
 \quad\text{for all } S,\quad 0\le r\le D.
 \tag{6}
```

All averages include repetitions. No restriction on how the positions of nonadjacent vertices overlap was used.

## 2. Prefixes and weights for one part

For each $`v`$ and list $`x`$ of length $`r\le D`$ set

```math
 P_v(x)=\sum_{a=0}^{D-r} N^{-a}
 \sum_{z\in V^a} F_{S_v}(x,z)^s .
```

Here concatenation gives a single list. Then $`P_v(x)\ge F_{S_v}(x)^s`$, and for $`r\lt D`$ we have $`\sum_{u\in V}P_v(x,u)\le N P_v(x)`$. By Cauchy–Schwarz and (6),

```math
 N^{-r}\sum_{x\in V^r}P_v(x)^2
 \le (D+1)^2\xi^{300D}\le\xi^{290D}.
 \tag{7}
```

Process the parts in order. At entry to a part let $`X_v`$ be the list of images of the neighbours of $`v`$ in earlier parts, **in a fixed vertex order**. These lists are known before work on the current part begins. Put $`a_v=P_v(X_v)`$. With $`B=2D`$, $`R=8D/\xi^2`$, set

```math
 z_v=\big(2(BR)^D a_v\big)^{1/(s-D)},\qquad
 \lambda_v=\max\left(1,\max_u z_u B^{-\mathrm{dist}(u,v)}\right).
```

Use only distances within the part, with zero contribution across components. For adjacent vertices in the part $`\lambda_u\le B\lambda_v`$.

As images of neighbours from this part are appended to a list $`x`$ for $`v`$, require an image $`b`$ chosen for $`u`$ to satisfy

```math
 P_v(x,b)\le R\lambda_u P_v(x).
 \tag{8}
```

There are at most $`N/(R\lambda_u)`$ forbidden choices per neighbour. This follows from the averaging inequality, also if the score is zero. The length after appending is at most $`D`$ by (1). There are at most $`D`$ neighbours to protect in this part. Conditions on vertices of later parts are **not** imposed. If (8) is maintained, every resulting list satisfies

```math
 F_{S_v}(x)^s\le P_v(x)
 \le a_v(BR)^D\lambda_v^D\le\lambda_v^s/2 .
 \tag{9}
```

## 3. The process

Within each part process the positions $`1,\ldots,M`$ in order. In round $`i`$ an unplaced vertex $`v`$ is active if $`i\in S_v`$ and, with its current list $`x`$,

```math
 |A_i(S_v,x)|\ge\theta/\lambda_v .
```

Choose a maximal independent set among the active vertices and process its members consecutively. Fix all tie rules in advance. The candidate set for a member stays unchanged within the round by independence. Use a uniform unused candidate satisfying (8) for its unplaced neighbours in the same part. If fewer than half of the candidate set are allowable unused choices, use a uniform image in all of $`V`$ instead. After the last round, assign any leftover vertices independent uniform images in $`V`$ in fixed order. These fallback rules define a process on every history. Mark images used and update lists also on histories where an image repeats.

If none of the fallbacks is used, the resulting injection preserves every edge. In fact, until the first fallback there cannot be a leftover vertex at the end of a part. To prove this, suppose $`v`$ remains. In every assigned round when it was active, a different neighbour in its part was placed by maximality. Hence at least $`L-D`$ assigned rounds were inactive. At each such $`i`$, $`w_i`$ belongs to the candidate set:

- it sees the other clique positions defining the set,
- every neighbour image from an earlier part sees it, because the two position sets are disjoint on edges of $`J`$,
- every neighbour placed in a previous round of the same part was required to see all clique positions still to come.

The lists at these rounds are prefixes of the final list. Thus $`F_{S_v}`$ of this list is at least $`\lambda_v`$, contrary to (9).

## 4. The cost of exceptional lists

For analysis allow any fixed set $`I`$ of target vertices to be neutralized. At each such placement use an independent uniform image from $`V`$. The scheduling and all updates are unchanged. Write $`\mathbb E_I`$ for expectations in this variant and let

```math
 Z=\max_{I,v}\mathbb E_I\lambda_v^{2D}.
```

It is finite since the process has finitely many outcomes and all scores are finite. Put $`K=2/\xi^2`$. At the placement of $`u`$ any specified image has conditional probability at most $`K\lambda_u/N`$ by activity and the half-set cutoff, also under the fallback rules.

For a fixed ordered list of $`r\le D`$ distinct vertices, with vertex set $`T`$ and image tuple $`X`$, and any nonnegative function $`f`$, we have

```math
 \mathbb E_I f(X)\le K^r \sqrt Z
 \left(N^{-r}\sum_{x\in V^r} f(x)^2\right)^{1/2}.
 \tag{10}
```

Indeed compare to the process neutralizing $`I\cup T`$. On any given path all unchanged transition probabilities cancel. The next vertex, its weight and the applicable choice rule before neutralization are determined by the same history in both processes. Each changed transition has likelihood ratio at most $`K\lambda_u`$. Apply Cauchy–Schwarz to the new expectation of $`f(X)\prod_{u\in T}\lambda_u`$. The images in $`T`$ are independent uniform under this expectation, since their draws can be made in advance and only used at the corresponding steps. The expectation of the squared product is at most $`Z`$ by Hölder, since $`r\le D`$. This also proves (10) for the empty tuple.

Now (7) and (10) give $`\mathbb E_I a_v\le K^D \xi^{145D}\sqrt Z`$. This uses the fixed order for $`X_v`$, independent of the order in which the earlier neighbours were placed. The number of vertices at distance $`j`$ in the part is at most $`D^j`$. As $`s-D\ge2D`$, we obtain

```math
 \begin{aligned}
 \mathbb E_I\lambda_v^{2D}
 &\le 1+\sum_{u}\mathbb E_I z_u^{s-D}\,B^{-(s-D)\mathrm{dist}(u,v)}
 \\ &\le 1+4(BRK)^D\xi^{145D}\sqrt Z
 \le 1+\tfrac14\sqrt Z .
 \end{aligned}
```

Here the distance sum is at most two and $`BRK=32D^2\xi^{-4}`$. Taking the maximum gives $`Z\le2`$.

## 5. Simultaneous injectivity

Use the ordinary process. With probability at least $`3/4`$ we have

```math
 \sum_v\lambda_v^{2D}\le8n.
 \tag{11}
```

In particular the sum of weights is then at most $`8n`$ and every weight is at most $`(8n)^{1/(2D)}`$.

Fix any possible candidate set $`A=A_i(S,x)`$ of size $`a`$. At a step placing $`u`$, the conditional probability of hitting $`A`$ is at most $`K\lambda_u a/N`$. If $`Y`$ counts all hits, including repeats, iterated conditional expectation gives

```math
 \mathbb E\exp\left(Y-(e-1)K(a/N)\sum_u\lambda_u\right)\le 1 .
```

Indeed the next weight is known before the next draw, and for a zero-one variable of conditional mean $`p`$ the conditional exponential moment is $`1+(e-1)p`$. Consequently the probability of (11) together with $`Y\ge a/4`$ is at most $`e^{-a/8}`$, since $`8(e-1)Kn/N\le1/8`$. We did not condition the draws on (11).

On (11) every active candidate set has size at least

```math
 \theta/(8n)^{1/(2D)}\ge\sqrt N .
```

There are at most $`2^M M(D+1)N^D`$ possible sets from lists of length at most $`D`$. For $`N\ge 2^{2000M}`$ their number times $`\exp(-\sqrt N/8)`$ is less than $`1/4`$. For instance the number is at most $`N^{D+1}`$ and $`(D+2)\log N\lt\sqrt N/8`$, with natural log. Thus some path satisfies (11) and has fewer than a quarter of each such large candidate set used over the entire path.

At each active placement on this path at most $`D N/(R\lambda_u)=\theta/(8\lambda_u)`$ choices violate (8), at most an eighth of the candidate set. Together with the used choices this leaves more than half. So a first fallback cannot come from depletion. Section 3 excludes the other way it could arise. We have the desired monochromatic embedding, proving (2).

The same proof gives a distribution of embeddings with a useful tuple bound. Condition the ordinary process on the event just obtained, whose probability is at least $`1/2`$. For any fixed ordered list of $`r\le D`$ distinct target vertices and any nonnegative function of their images, (10) remains valid with $`2\sqrt2`$ in place of $`\sqrt Z`$. There is no loss depending on the number of parts or on the later degrees.

[Sources and checks](BATCH-CHECKS.md) · [Original uniform bound](README.md) · [Issue 1610](https://github.com/1337isnot1337/solved-conjectures/issues/1610)
