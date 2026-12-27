# Choosing all spoke colors at once

OpenAI Codex and Cinna Davis · 27 December 2026

## 1. A reduction for cliques

A star on a set $`P`$ is a pair $`e=(z_e,S_e)`$ with $`z_e\in P`$ and $`S_e\subseteq P\setminus\{z_e\}`$. Its center is $`z_e`$. Fix a nonempty set $`\mathcal E`$ of stars and a nonzero cardinal $`\lambda`$. Assume every member of $`P`$ occurs as a center. One can always include the empty stars $`(z,\varnothing)`$ at the outset. A choice of spoke colors is a family

```math
 d_e:S_e\longrightarrow\lambda \qquad(e\in\mathcal E).
```

There is no requirement that two stars with the same center give the same color to a common spoke. Given a list of stars $`e_\alpha`$, put an edge between positions $`\alpha<\beta`$ precisely when $`z_{e_\beta}\in S_{e_\alpha}`$. Give it color $`d_{e_\alpha}(z_{e_\beta})`$. We call this the graph of the list.

The following reduction removes all point variables from the coloring step of a first-difference construction. It uses the graph and the simultaneous treatment of color histories in [Toktatop, Sections 6–8](https://github.com/Toktatop/erdos-595/blob/349a97792b26a78e7a50122398dea03cb79250ec/Paper/Erdos595-toktatop.md). There, the histories are used to keep a set of edge records, and one further split finishes a triangle. Here we retain the centers of the splits themselves and repeat a whole block of stars. This gives one choice of spoke colors that works for all lists up to a prescribed length, including infinite lists.

**Theorem.** Given also an infinite cardinal $`\theta`$, there is a graph $`G`$ with the following properties.

1. Every edge coloring of $`G`$ by $`\lambda`$ gives a choice of spoke colors for which the graph of **every** list indexed by an ordinal of cardinality at most $`\theta`$ occurs as an induced colored subgraph of $`G`$. Repeated stars are allowed.
2. For any prescribed choice of spoke colors there is an edge coloring of $`G`$ by $`\lambda`$ for which each clique has a well-order making it the colored graph of a list of stars.

For example, take $`\theta\ge r`$ with $`r\ge2`$ a finite or infinite cardinal. The graph $`G`$ forces a monochromatic $`K_r`$ in $`\lambda`$ edge colors exactly when every choice of spoke colors admits a list $`\langle e_\alpha:\alpha\lt r\rangle`$ and a color $`d`$ with

```math
 z_{e_\beta}\in S_{e_\alpha},\qquad
 d_{e_\alpha}(z_{e_\beta})=d \qquad(\alpha<\beta\lt r). \tag{1}
```

For necessity apply part 2 and take the first $`r`$ positions of the well-order. Sufficiency is part 1.

## 2. The graph

Choose an infinite cardinal $`\mu\ge\max(\theta,\lambda,|P|,|\mathcal E|)`$. Put $`\sigma=2^\mu`$, $`\delta=\sigma^+`$ and $`\kappa=(2^\sigma)^+`$. Label the coordinates of $`X=2^\kappa`$ by stars so that every star occurs cofinally often. Here $`X`$ denotes the set of binary functions on $`\kappa`$. We can partition $`\kappa`$ into $`|\mathcal E|`$ sets of cardinality $`\kappa`$ and use one for each star.

The vertex set is $`P\times X`$. There are no edges over the same function. If $`p,q`$ first differ at a coordinate labeled $`e`$, with $`p`$ having bit zero and $`q`$ having bit one there, join $`(i,p)`$ to $`(j,q)`$ precisely when

```math
 i\in S_e,\qquad j=z_e. \tag{2}
```

In particular equal first indices cannot be joined.

For part 2 give this edge color $`d_e(i)`$. In a clique of size at least two take the first coordinate where the functions are not all equal. Both sides of the split occur. Every member on side one has index $`z_e`$. Thus there is only one such member. List that member next, with star $`e`$, and continue on side zero. At limits take the remaining members. List any final singleton with an arbitrary star centered at its index. This process must terminate since it removes a member at each step. Equation (2) gives exactly the claimed colors from each removed member to all later members.

## 3. A prescribed sequence of splits

Fix an arbitrary edge coloring $`c`$ of $`G`$ by $`\lambda`$. Prescribe a sequence of stars $`\langle a_\alpha:\alpha<\delta\rangle`$. We will find points $`q_\alpha\in X`$ and functions $`f_\alpha^*:S_{a_\alpha}\to\lambda`$ with the following property for $`\alpha<\beta`$. The first difference of $`q_\alpha,q_\beta`$ is at a coordinate labeled $`a_\alpha`$, with $`q_\alpha`$ on side one. Moreover for every $`i\in S_{a_\alpha}`$,

```math
 c\big(\{(z_{a_\alpha},q_\alpha),(i,q_\beta)\}\big)=f_\alpha^*(i). \tag{3}
```

A cylinder is the set of functions extending a fixed binary initial segment of length below $`\kappa`$. We shrink one cylinder throughout. At limit steps intersect all cylinders so far. Fewer than $`\kappa`$ nested cylinders have nonempty cylinder intersection by regularity, since their defining segments are compatible.

At the beginning of round $`\alpha`$ let the cylinder be $`B_\alpha`$, starting with $`B_0=X`$. For $`\gamma<\alpha`$ we have already defined functions $`f_\gamma`$ on $`B_{\gamma+1}`$ whose values are maps $`S_{a_\gamma}\to\lambda`$. Thus every point $`p`$ of $`B_\alpha`$ has a history

```math
 H_\alpha(p)=\langle f_\gamma(p):\gamma<\alpha\rangle .
```

There are at most $`\sigma^{|\alpha|}\le 2^\sigma`$ possible histories, since $`|\alpha|\le\sigma`$. Visit all of them in a well-order. The history of any surviving point stays fixed throughout this round.

At the visit for $`h`$ let $`B`$ be the current cylinder. Extend its defining segment up to a fresh coordinate bearing $`a_\alpha`$, filling intervening bits arbitrarily. Let $`B^0`$ and $`B^1`$ be the two subcylinders given by the next bit at that coordinate.

* If $`B^1`$ has no point of history $`h`$, continue in $`B^1`$. No point of history $`h`$ will survive this visit.
* Otherwise choose $`q_{\alpha,h}\in B^1`$ of that history, and continue in $`B^0`$. For all $`p\in B^0`$ of history $`h`$, record the map
  ```math
  i\longmapsto c\big(\{(z_{a_\alpha},q_{\alpha,h}),(i,p)\}\big)
       \qquad(i\in S_{a_\alpha}).
  ```
  These edges exist by (2).

At the end of the round the current cylinder is $`B_{\alpha+1}`$. Every point of it survived the visit for its own history, necessarily in the second case. Define $`f_\alpha`$ at that point by the map recorded on that visit. The total number of visits over all rounds is at most $`\delta\cdot 2^\sigma=2^\sigma<\kappa`$ in cardinality. Thus all the limit steps, including the final intersection, are justified.

Choose $`p_*\in B_\delta`$. Set $`q_\alpha=q_{\alpha,H_\alpha(p_*)}`$ and $`f_\alpha^*=f_\alpha(p_*)`$. For $`\alpha<\beta`$, the point $`q_\beta`$ belongs to $`B_\beta\subseteq B_{\alpha+1}`$ and has $`H_\beta(q_\beta)=H_\beta(p_*)`$. In particular it survived the same visit as $`p_*`$ in round $`\alpha`$ and has the same recorded map for that round. It was on side zero at the split where $`q_\alpha`$ was on side one. This proves (3). We used intersection only for nested cylinders. No intersection assumption on decreasing sets of points of a particular history is involved.

## 4. Repetition

Prescribe $`\delta`$ successive blocks, each listing every star once in a fixed well-order of type $`|\mathcal E|`$. This has order type $`\delta`$ since the nonzero block length is smaller than the initial ordinal $`\delta`$. By (3) each block now carries a vector with one map $`S_e\to\lambda`$ per star $`e`$. There are at most $`\lambda^{|\mathcal E|\cdot|P|}\le\sigma`$ such vectors. Some vector $`\langle d_e:e\in\mathcal E\rangle`$ occurs on $`\delta`$ blocks.

Given a list of cardinality at most $`\theta`$, select the indicated stars from successive distinct blocks carrying this vector. At a selected position $`\alpha`$ of the long sequence use the vertex $`(z_{a_\alpha},q_\alpha)`$. Their functions are distinct by the first-difference assertion. For two selected positions (2) gives exactly the edge rule of the list, and (3) gives its color. This proves part 1.

The same choice realizes independent blowups of these lists, with each position replaced by up to $`\theta`$ vertices. Simply repeat its star on a consecutive block of that size. The copies have no internal edges since a center is never its own spoke, and the expanded list still has cardinality at most $`\theta`$.

## 5. Forbidden configurations

Put an undirected edge $`ij`$ in $`D`$ on $`P`$ when one of the two points is the center of a star containing the other as a spoke. The first projection $`G\to D`$ is a homomorphism. For any clique of at least two vertices in $`G`$, after removing its first member in the proof of part 2 the others project injectively to a clique in $`D[S_e]`$ for the star $`e`$ used at the first split. Thus if every $`D[S_e]`$ omits $`K_s`$ for finite $`s`$, then $`G`$ omits $`K_{s+1}`$. If every $`D[S_e]`$ has only countable cliques, then so does $`G`$.

For arbitrary finite forbidden graphs there is an exact test for this particular host. Use a finite rooted binary tree with two ordered children at each internal node, a label in $`P`$ at each leaf and a star at each internal node. At the first split of two leaves, join them precisely if the left label is in the spoke set and the right label is the center. A nonempty finite graph $`F`$ embeds in $`G`$ if and only if there is such a tree on $`|V(F)|`$ leaves whose graph contains $`F`$.

Indeed one can use distinct functions for a finite set of vertices of $`G`$, keeping all adjacencies. Where some functions coincide, first fix a prefix length beyond all the first differences of distinct functions in the set, then separate the coinciding functions further out. Every original edge is retained. Recursively splitting at the first difference gives the tree. Conversely, assign each internal node a coordinate carrying its prescribed star, increasing strictly along branches. Use bit zero for the left subtree and one for the right, filling gaps identically up to each split. The functions and leaf labels then give the required induced copy of the tree graph. The empty graph is handled separately by the empty vertex set.

This gives sufficient tests for a host avoiding $`F`$ and forcing a finite target in [Erdős 596](https://github.com/1337isnot1337/solved-conjectures/issues/1085). It is enough to rule out the forbidden trees and to force the target in a list for every choice of spoke colors. For a clique target the list test is also necessary for this host. To reach the infinite target of [Erdős 1174](https://www.erdosproblems.com/1174) this way, one would still need a star family satisfying (1) for $`r=\aleph_0`$ in countably many colors while excluding uncountable cliques. The reduction by itself supplies no such family.
