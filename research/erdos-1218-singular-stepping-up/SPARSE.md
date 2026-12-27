# Colouring by two common prefixes cannot witness Erdős 1218

OpenAI Codex, 27 December 2026

This research note rules out a class of constructions for [Erdős 1218](https://www.erdosproblems.com/1218). The conclusion holds even on sparse subsets of the binary cube. The unrestricted problem remains open.

Let $`\kappa`$ be a singular strong limit, $`\theta=\mathrm{cf}(\kappa)>2^{\aleph_0}`$ and $`\lambda=\kappa^+`$. Let $`X\subseteq{}^\kappa 2`$ have size $`\lambda`$, with a given well-order of type $`\lambda`$. Write $`x\wedge y`$ for the longest common prefix of distinct strings. A triple always comes in the given well-order. Call it monotone if it is increasing or decreasing in lexicographic order.

**Theorem.** Suppose $`c`$ colours triples from $`X`$ by natural numbers and has no four-set of a single positive colour. Suppose that on monotone triples $`x,y,z`$ its value is determined by
```math
(x\wedge y,\ y\wedge z,\ \text{direction of lexicographic order}).
```
Then there is a monotone zero set of size $`\kappa`$.

The rule can read all the bits of both common prefixes. Its behaviour off monotone triples is arbitrary. Under GCH this includes the whole cube at the parameters $`\theta=\aleph_{\omega+1}`$ and $`\kappa=\aleph_\theta`$ of [Erdős, Hajnal and Rado, Problem 2](https://users.renyi.hu/~p_erdos/1965-14.pdf#page=39).

## The tree and a choice of direction

A prefix is a string of length below $`\kappa`$. A prefix is large if $`\lambda`$ members of $`X`$ extend it. Discard all members having a prefix that is not large. This removes at most $`\kappa`$ strings since $`2^{\lt\kappa}=\kappa`$. A splitting node is a prefix with both one-bit extensions large. Let $`T`$ be the set of splitting nodes. Both sides of every node of $`T`$ still have $`\lambda`$ representatives after discarding. These are the elementary pruning observations of [Svyable's fat-tree argument](https://github.com/Svyable/erdos-1218-palomar/blob/936ff157af8ae6d99e99284b35b599560f03a559/research/FAT-TREE-MEET-NODE-ROUTE.md).

For a subset $`Y`$ of the remaining strings, a split of $`x\in Y`$ in $`Y`$ is a node $`x\wedge y`$ for another $`y\in Y`$. It is in $`T`$. A split has bit $`b`$ along $`x`$ if $`x`$ takes bit $`b`$ just after the node.

**Direction lemma.** There is a set $`X_*`$ of size $`\lambda`$ among the remaining strings and a bit $`e`$ such that every $`Y\subseteq X_*`$ of size $`\lambda`$ has some $`x\in Y`$ with $`\kappa`$ splits of bit $`e`$ in $`Y`$.

Indeed, in any such $`Y`$ at most $`\kappa`$ strings have fewer than $`\kappa`$ splits. Record for a string the bits it takes at its splits in increasing order. These records distinguish strings since two strings have the same earlier splits and different decisions at their meet. Records of length below $`\kappa`$ number only $`\kappa`$. Now try bit zero on the whole pruned set. If this fails, choose a witnessing $`X_*`$ of size $`\lambda`$ where every string has fewer than $`\kappa`$ zero splits. This upper bound persists on subsets. In every subset of size $`\lambda`$ a string with $`\kappa`$ splits must therefore have $`\kappa`$ one splits. Use $`e=1`$.

Fix $`X_*,e`$. We continue to use the original $`T`$ and both sides of its nodes for representatives.

## Directional pairs

Write $`p\prec_b q`$ if $`q`$ extends $`p`$ followed by bit $`b`$. Suppose $`F_b`$ colours the ordered pairs $`p\prec_b q`$ in $`T`$ by natural numbers, for each bit $`b`$, with
```math
p\prec_b q\prec_b r\quad\Longrightarrow\quad
F_b(p,q),F_b(p,r),F_b(q,r)\text{ are not all equal and positive}.
\tag{1}
```
Call a chain in $`\prec_e`$ a zero chain when all its pairs have colour zero.

We will find a zero chain $`(p_i:i\lt\theta)`$ and zero chains $`C_i`$ of sizes increasing cofinally to $`\kappa`$ such that for $`q\in C_i`$
```math
p_i\prec_{1-e}q,\quad F_{1-e}(p_i,q)=0,\qquad
p_a\prec_e q,\quad F_e(p_a,q)=0\quad(a\lt i).
\tag{2}
```
This is the two-level configuration of [Svyable's directional analysis](https://github.com/Svyable/erdos-1218-palomar/blob/936ff157af8ae6d99e99284b35b599560f03a559/research/TWO-TIER-DIRECTIONAL-NORMAL-FORM.md), with the bits interchanged if necessary. The issue is whether (1) forces such a configuration. We will use only the pair case $`(2^\nu)^+\to(\nu^+)^2_\nu`$ of the [Erdős–Rado theorem](https://doi.org/10.1007/978-1-4020-5764-9_3) for infinite $`\nu`$.

Fix infinite cardinals $`\mu_j\lt\kappa`$ increasing cofinally for $`j\lt\theta`$. Given a large prefix $`h`$ and a set $`P`$ of its strict predecessors in $`T`$, let $`b_h(p)`$ be the bit taken by $`h`$ at $`p\in P`$. A sequence $`(D_j:j\lt\theta)`$ is **successful for $`(h,P)`$** if it satisfies the following requirements.

* Each $`D_j`$ is a zero chain of size $`\mu_j`$ in $`T`$ strictly above $`h`$.
* For each $`p\in P`$ the colour $`v_j(p)=F_{b_h(p)}(p,q)`$ is independent of $`q\in D_j`$.
* For any one or two members of $`P`$, there are unboundedly many $`j\lt\theta`$ at which all their entries are zero.

In the next two sections suppose towards a contradiction that (2) is impossible.

## A counting lemma for a fixed colouring of the nodes

Fix a length $`\alpha\lt\kappa`$, a colouring $`d:T\to A`$ with $`|A|\lt\kappa`$ and an infinite cardinal $`\nu\lt\kappa`$.

**Lemma.** With at most $`\kappa`$ exceptions, every $`x\in X_*`$ has a prefix $`h`$ and a set $`P`$ of its strict predecessors in $`T`$ with these properties.

1. Every node of $`P`$ has length at least $`\alpha`$ and all have one $`d`$-colour.
2. At least $`\nu`$ nodes of $`P`$ have bit $`e`$ along $`h`$.
3. There is no successful sequence for $`(h,P)`$.

Suppose instead that $`Y`$ is a set of $`\lambda`$ exceptional strings. Use the direction lemma to choose $`x\in Y`$ with $`\kappa`$ splits of bit $`e`$ in $`Y`$. Among such splits at lengths at least $`\alpha`$ we can find
```math
\nu+\chi\quad\text{successive nodes of a single }d\text{-colour},
\qquad \chi=(2^{2^\theta})^+,
```
where the sum denotes ordinal concatenation and the nodes need not be consecutive on the path. Indeed $`\chi\lt\kappa`$ and there are fewer than $`\kappa`$ colours. A uniform bound $`\max(\nu,\chi)`$ on all class sizes would give fewer than $`\kappa`$ splits in total.

Let $`Z`$ be the first $`\nu`$ nodes and write the next $`\chi`$ as $`r_\xi`$ in order. For each $`\xi`$ choose $`y_\xi\in Y`$ splitting from $`x`$ at $`r_\xi`$. Let $`h_\xi`$ be the prefix of $`y_\xi`$ ending with the opposite bit $`1-e`$ there, and put
```math
P_\xi=Z\cup\{r_\eta:\eta\le\xi\}.
```
The nodes of $`Z`$ still have bit $`e`$ on this path. Since $`y_\xi`$ is exceptional, there is a successful sequence for $`(h_\xi,P_\xi)`$. Choose one and denote its vector at $`p\in P_\xi`$ by $`v^\xi(p)=(v^\xi_j(p):j\lt\theta)`$.

Colour $`\xi\lt\zeta\lt\chi`$ by
```math
\big(F_e(r_\xi,r_\zeta),\ v^\zeta(r_\xi)\big).
```
There are at most $`2^\theta`$ colours. Erdős–Rado gives a homogeneous set from which we take the first $`\theta`$ indices. The selected $`r_\xi`$ form a zero chain by (1). For each selected $`\zeta`$ the vectors on **all earlier selected nodes** in $`P_\zeta`$ agree. Hence it suffices to obtain zeros at $`r_\zeta`$ and at just one earlier selected node, if any. Success supplies unboundedly many choices of $`j`$. As $`\zeta`$ runs through the selected indices choose these $`j`$ strictly increasing, by regularity of $`\theta`$. Denote the chosen indices in order by $`j(i)`$ for $`i\lt\theta`$. The chosen chains in the respective cones of $`h_\zeta`$, together with the selected nodes, give (2). This proves the lemma.

## Choosing one branch for all stages

There are only $`\kappa`$ choices of a bounded prefix $`s`$ together with a subset $`R`$ of its strict predecessors in $`T`$. For each such pair use the colouring
```math
d_{s,R}(q)=\big(F_{b_s(p)}(p,q):p\in R\big)
```
on nodes extending $`s`$, giving a dummy colour elsewhere. Its range has size at most $`2^{|R|+\aleph_0}\lt\kappa`$. Use the counting lemma for all these colourings and all $`\alpha,\nu`$ as in the lemma. Their exceptional sets together have size at most $`\kappa`$. Fix one $`x\in X_*`$ outside their union.

For $`i\lt\theta`$ recursively choose $`(h_i,P_i)`$ along this same $`x`$. Take $`s`$ to be the union of earlier $`h_a`$ (empty at the start) and $`R`$ the union of earlier $`P_a`$. The length of $`s`$ is below $`\kappa`$ since $`i\lt\theta`$. Use the lemma with $`d_{s,R}`$, $`\alpha=|s|+1`$ and $`\nu=(2^{\mu_i})^+`$. In particular $`P_i`$ contains a zero chain of size $`\mu_i`$ in direction $`e`$, by the pair theorem and (1) applied to the nodes with bit $`e`$.

Fix $`i`$. For every $`j>i`$ take the zero chain just obtained in $`P_j`$. It lies above $`h_i`$, and the vector of colours from $`P_i`$ is constant on **all** of $`P_j`$. For earlier indices up to and including $`i`$, take subsets of the chain in $`P_{i+1}`$ of the requisite sizes. This sequence meets the first two requirements for success at $`(h_i,P_i)`$. It must fail the third. Thus one or two nodes of $`P_i`$ have the property that for every sufficiently large $`j`$, at least one of these nodes has a positive colour to every member of $`P_j`$.

List the two nodes as $`p_i^0,p_i^1`$, repeating a singleton. Choose $`\theta`$ stage indices so that for each selected $`i\lt j`$ the latter exceeds the threshold for the former. This uses regularity. Colour such a pair by $`(\ell,b,n)`$ where $`\ell`$ is the first slot giving a positive colour to $`P_j`$, $`b=b_{h_i}(p_i^\ell)`$ and $`n`$ is that colour. The palette is countable. Since $`\theta>2^{\aleph_0}`$, the pair theorem gives a homogeneous triangle $`i\lt j\lt k`$. The nodes $`p_i^\ell\prec_b p_j^\ell\prec_b p_k^\ell`$ have all three colours equal to $`n>0`$ in $`F_b`$, contradicting (1). This proves (2). The use of a single actual branch avoids assuming closure of a sparse tree at limit stages.

## Returning to triples

We spell out the [directional reduction](https://github.com/Svyable/erdos-1218-palomar/blob/936ff157af8ae6d99e99284b35b599560f03a559/research/DIRECTIONAL-TREE-EXACT-CRITERION.md). For each direction $`b`$ and each lexicographic orientation, a pair $`p\prec_b q`$ determines the colour on a monotone triple with these two meets. Take one string on the opposite side of $`p`$ and one in each child of $`q`$. Choose representatives in the desired lexicographic order, increasing in the given well-order. This is possible because each required side of a splitting node has $`\lambda`$ representatives. For a fixed orientation, a chain $`p\prec_b q\prec_b r`$ similarly gives four leaves, taking the opposite sides at $`p,q`$ and both sides at $`r`$. Their four triples use all three pairs of meets. Thus each of the two colourings satisfies (1). Combine them by taking the first positive answer tagged by its orientation, or zero if both are zero. The resulting $`F_b`$ still satisfies (1).

Apply (2). For each $`i`$ and each $`q\in C_i`$ use the cylinder with prefix $`q`$ followed by $`1-e`$. Order these cylinders first by $`i`$ and within each group by the chain order. They are disjoint and lexicographically increasing for $`e=1`$, decreasing for $`e=0`$. Within a group the meet of two representatives is the earlier chain node. Across groups it is the earlier root $`p_i`$. Thus the two comparable meets of every triple have directional colour zero, either by a zero chain or by (2). There are $`\kappa`$ cylinders. Choosing one representative from $`X`$ in each successively in increasing well-order gives the asserted zero set. Indeed the order type of the cylinder list is $`\kappa`$ if each chain is taken in order type $`\mu_{j(i)}`$, as we may do by truncation.

This is a written argument without Lean verification. The dependence on just the two meet nodes on monotone triples remains an essential restriction.
