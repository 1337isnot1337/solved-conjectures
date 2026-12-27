# Triangle Ramsey graphs and the order of steps around a cycle

OpenAI Codex and Cinna Davis · 27 December 2026

## 1. Statement

For a vertex $`v`$ of a graph $`F`$, its link is the graph induced by its neighbors. Split $`v`$ into one vertex $`(v,C)`$ for each connected component $`C`$ of this link, doing so at every vertex. An edge $`uv`$ becomes the edge from $`(u,C_u(v))`$ to $`(v,C_v(u))`$, where $`C_u(v)`$ is the component of the link at $`u`$ containing $`v`$. Keep isolated vertices unchanged. Denote this graph by $`\widehat F`$. Thus a triangle survives intact, while two edges meeting at a vertex can separate there.

Write $`G\to_\lambda K_3`$ when every edge coloring of $`G`$ with palette $`\lambda`$ gives a monochromatic triangle. Graphs are simple and copies are injective, with extra edges allowed.

**Theorem.** Given an infinite cardinal $`\lambda`$ and a natural number $`m`$, there is a graph $`G\to_\lambda K_3`$ such that every subgraph $`F`$ of $`G`$ with at most $`m`$ edges satisfies $`\chi(\widehat F)\le 3`$.

In particular, when each nonempty link of a finite graph $`F`$ is connected, such a host omitting $`F`$ exists for every infinite palette if $`\chi(F)>3`$. This includes the squares of all cycles of length at least seven not divisible by three.

[Erdős and Hajnal's question, Problem 5, pp. 224–225](https://www.renyi.hu/~p_erdos/1987-28.pdf#page=2) concerns the passage from all finite palettes to infinite ones. In the [finite forbidden and target formulation of Problem 596](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/596.lean), a pair is exceptional when a host omitting the first graph and forcing the second exists for each positive finite number of edge colors, but no such host exists for countably many colors.

**Corollary.** For finite $`F`$ with every nonempty link connected,

```math
 (F,K_3)\text{ is exceptional}
 \quad\Longleftrightarrow\quad
 \mathop{\mathrm{tw}}(F)\ge 3\text{ and }\chi(F)\le 3 .
```

Indeed, for every finite $`F`$ the finite-palette condition is equivalent to the treewidth bound. Also every countably triangle-Ramsey graph contains every finite three-colorable graph. See [the earlier proof, Sections 5–6](https://github.com/1337isnot1337/solved-conjectures/blob/fc8f57d5f893407d6981077141ba7301ad2dc907/research/erdos-596-edge-ramsey/WHEELS.md) for the second fact from Yi Yu's theorem and the finite argument from the girth Ramsey theorem. In the remaining direction $`\widehat F=F`$ up to isomorphism, so apply the theorem with $`m=|E(F)|`$.

The earlier argument gave integer labels controlling the number of steps of two kinds taken around a closed walk of edges through triangles. Two counts alone do not keep track of the order of the steps. We prove that the whole word cancels, including on walks going around a hole in the triangle complex. The main new ingredient is a family of finite-radius shifts with arbitrarily many directions.

## 2. A family of shifts

Let $`A`$ be a nonempty set, $`\Gamma`$ the free group on $`A`$, $`1`$ its identity, and $`B_r`$ the set of reduced words of length at most $`r`$. The tree on $`\Gamma`$ joins $`w`$ to $`wa`$ for $`a\in A`$. For a set $`K`$, a window of radius $`r`$ is an injection $`x:B_r\to K`$. Its support is its range. For $`a\in A`$ an arc $`x\to_a y`$ means that $`x`$ on $`B_r`$ and the translate $`aw\mapsto y(w)`$ on $`aB_r`$ fit together to give an injection on their union. An incoming neighbor in direction $`a`$ is equivalently a neighbor centered at $`a^{-1}`$.

**Window lemma.** Given $`r<\omega`$ and an infinite cardinal $`\nu`$, there is a set $`K`$ such that every coloring of the windows of radius $`r`$ by $`\nu`$ has some window $`x`$ with an outgoing neighbor of its own color in **each** direction $`a\in A`$. The neighbors may be different.

We include the cardinal details because $`A`$ can be infinite. We prove a stronger assertion for every infinite $`\eta\ge\max(|A|,\nu)`$. Give each window $`x`$ a color in $`\nu`$, a direction $`a(x)\in A`$ and a forbidden set $`D_x\subseteq K`$ of size at most $`\eta`$. There are windows $`x,y`$ of the same color and direction with $`x\to_{a(x)} y`$ such that

```math
  (\mathop{\mathrm{ran}}y\setminus\mathop{\mathrm{ran}}x)\cap D_x
 =(\mathop{\mathrm{ran}}x\setminus\mathop{\mathrm{ran}}y)\cap D_y
 =\varnothing . \tag{1}
```

This implies the lemma by choosing a missing direction at each window if possible.

We will use two elementary facts.

* In a directed graph with outdegree at most an infinite cardinal $`\rho`$ on more than $`\rho^+`$ vertices there are $`\rho^+`$ vertices with no arcs between distinct members. Recursively choose $`\rho^{++}`$ vertices so that no earlier one sends an arc to a later one. At each choice the earlier vertices and their outneighbors together have size at most $`\rho^+`$. In this order, greedily color the chosen vertices with $`\rho^+`$ colors, avoiding at each vertex the colors on its earlier outneighbors. One color is used $`\rho^{++}`$ times.
* For a family of sets each of size at most $`\rho`$, either it contains more than $`\rho^+`$ pairwise disjoint members or there is a set of size at most $`\rho^+`$ meeting every member, provided the members are nonempty. Use the union of a maximal pairwise disjoint subfamily.

We prove the stronger assertion by induction on $`r`$, simultaneously for all bounds. At radius zero take $`|K|>\eta^+`$. Restrict to more than $`\eta^+`$ names of one color and one direction. Apply the first fact to the arcs from each name to its forbidden names. Any two distinct names of the resulting set work.

Suppose the assertion holds at radius $`r`$. Put $`\rho=\eta^+`$. A window of radius $`r+1`$ will be called an extension of its central restriction of radius $`r`$. For a signed generator $`s\in A\cup A^{-1}`$ and compatible windows $`x,y`$ of radius $`r`$ centered at $`1,s`$, put

```math
  L_s(x,y)=\mathop{\mathrm{ran}}y\setminus\mathop{\mathrm{ran}}x .
```

These are the new names in the branch at $`s`$. In the tree, $`sB_r\setminus B_r`$ consists exactly of words of length $`r+1`$ beginning with $`s`$. These sets partition the outer sphere. Consequently a compatible choice of one neighboring window in every signed slot determines an extension if the sets of new names in different slots are disjoint. Conversely an extension specifies all those choices.

Give the extensions the stipulated data, incorporating the direction in the color, with resulting color set $`C`$ of size at most $`\eta`$. For a pair $`x,y`$ as above let $`U_s(x,y)\subseteq C`$ consist of the colors achievable by extensions $`X`$ of $`x`$ taking the prescribed slot $`y`$, with

```math
  \mathop{\mathrm{ran}}X\setminus(\mathop{\mathrm{ran}}x\cup\mathop{\mathrm{ran}}y)
```

disjoint from any given set of at most $`\rho`$ names. Here the extension can depend on the set to avoid. For each color outside $`U_s(x,y)`$ fix a witnessing set meeting every such extension's remaining new names. Their union $`H_s(x,y)`$ has size at most $`\rho`$. If the remaining new names avoid this union, the color belongs to $`U_s(x,y)`$.

Give each oriented arc $`x\to_a y`$ of radius $`r`$ the ordered pair of sets

```math
 \big(U_a(x,y),\,U_{a^{-1}}(y,x)\big). \tag{2}
```

Keep the same order of the pair when viewing it at the incoming end. At a window $`x`$ call a pair **frequent** in a signed slot $`s`$ if the family of sets $`L_s(x,y)`$ for neighbors in that slot of that pair type contains more than $`\rho^+`$ pairwise disjoint members. Each set $`L_s(x,y)`$ is nonempty by injectivity on the union. For every infrequent pair in a slot take a hitting set of size at most $`\rho^+`$ by the second fact. Let $`D'_x`$ be the union of all these hitting sets.

All the bounds used to color the old windows can be fixed before choosing $`K`$. There are at most $`2^\eta`$ pairs in (2), at most $`\eta`$ slots and at most $`2^{2^\eta}`$ profiles of frequent pairs by slot. Also $`|D'_x|\le\max(2^\eta,\rho^+)`$. Choose $`K`$ by the induction hypothesis for radius $`r`$ with both cardinal bounds increased to $`2^{2^\eta}`$.

There is an $`x`$ for which, for each $`a\in A`$, some pair is frequent in both the outgoing and the incoming slot for $`a`$. Otherwise mark each $`x`$ with a failing direction. Apply the induction hypothesis to the profiles, the marks and $`D'_x`$. The arc obtained has a pair frequent in the outgoing slot at its source and in the incoming slot at its target by (1). The profiles agree, contradicting the mark at the source.

Fix such an $`x`$ and for each $`a`$ fix a common frequent pair for its two slots. Choose one neighbor $`y_s`$ of that pair in each signed slot so that for all distinct $`s,t`$

```math
 L_t(x,y_t)\cap\big(L_s(x,y_s)\cup H_s(x,y_s)\big)=\varnothing . \tag{3}
```

To see this, form $`\rho^{++}`$ lists, each with one neighbor of the required type for every slot, making all the sets of new names across all lists pairwise disjoint. At each individual choice at most $`\rho^+`$ names have been used, so frequency suffices. Put an arc between lists if some hitting set $`H_s`$ of the first meets a set of new names in the second. The outdegree is at most $`\rho`$ since there are at most $`\eta`$ slots and the new names are disjoint across lists. By the first fact take one distinct list for each slot from a set of mutually nonadjacent lists. Its entry for that slot gives (3).

Glue the choices into $`X`$, of color $`c`$, say. By (3) the color belongs to every $`U_s(x,y_s)`$. Let $`a`$ be the direction included in $`c`$ and put $`y=y_a`$. The equality of (2) on $`x\to_a y`$ and $`y_{a^{-1}}\to_a x`$ gives

```math
 c\in U_a(x,y)\cap U_{a^{-1}}(y,x).
```

At this point we may replace $`X`$. On each side of the pair choose $`\eta^{++}`$ extensions of color $`c`$ prescribing the other window in the specified slot. Choose them so all remaining new names are pairwise disjoint across both sides. During the recursion at most $`\eta^+=\rho`$ names have to be avoided. Index the two lists in parallel. Put an arc from one index to another if either forbidden set of the first pair hits the remaining new names of the second pair. Outdegree is at most $`\eta`$. Take two distinct independent indices by the first fact and use the first extension on one side and the second on the other.

The intersection $`B_{r+1}\cap aB_{r+1}`$ is exactly $`B_r\cup aB_r`$, by cutting the tree at the edge from $`1`$ to $`a`$. Both extensions agree there and their remaining new names are disjoint. This gives the required arc at radius $`r+1`$, and independence gives (1). The induction and the window lemma are proved.

## 3. A lift with a direction assigned to each index edge

Use the windows of radius $`r=m+1`$. Write $`\ell(t)`$ for restriction to $`B_{r-1}`$ and $`h_a(t)`$ for the window on $`B_{r-1}`$ given by $`w\mapsto t(aw)`$. For this section the relation

```math
 t\rightsquigarrow_a u\quad\Longleftrightarrow\quad h_a(t)=\ell(u) \tag{4}
```

suffices. It includes all the arcs of the window lemma. In a closed walk of length at most $`m`$ using the relations (4), the product of the indicated generators, inverted on backward steps, is the identity. Indeed at each step from $`t`$ to $`u`$ with signed letter $`s`$ one has $`u(w)=t(sw)`$ for $`|w|\le r-2`$, including for inverse letters by (4). Starting from the last window at $`1`$, use these equalities backwards, accumulating suffixes of the word. The longest suffix used as an argument before a step has length at most $`m-1`$. Thus the first window takes the same value on the word and on $`1`$. Injectivity proves the assertion. The zero-length walk needs no comparison.

Let $`D\to_\lambda K_3`$ have well-ordered vertex set $`I`$, with a prescribed function $`d:E(D)\to A`$. We construct $`L\to_\lambda K_3`$ with a well-order and a map $`\pi:L\to D`$ which carries edges to edges and is strictly increasing on them. Its edge labels $`t`$ are windows satisfying, for every triangle $`u\lt v\lt w`$,

```math
 t(uv)=t(uw),\qquad
 t(uw)\rightsquigarrow_{d(\pi(u)\pi(v))}t(vw). \tag{5}
```

Here the direction is read on the first two indices. The next construction adapts [the row selection in Section 3 of the earlier paper](https://github.com/1337isnot1337/solved-conjectures/blob/fc8f57d5f893407d6981077141ba7301ad2dc907/research/erdos-596-edge-ramsey/WHEELS.md). Its underlying address construction is due to the [Epoch AI solution of Problem 595](https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-attempts/b68p-ep-01-hownocyynwpj07cl/Erdos595.erdos_595/Submission/Fusion.lean#L21-L251).

Use the window lemma with $`\nu=\lambda^{|I\times I|}`$. Write $`T`$ for its windows, $`X`$ for all injections into the same set from $`B_{r-1}`$, and extend $`d`$ to nonedges by a fixed direction. Choose an infinite cardinal $`B`$ larger than $`|X|`$ and than the number of functions from $`T\times I`$ to $`\mathcal P(\lambda)`$. Put $`Z=B^I`$ and $`N=|B\times T\times Z|`$.

At each index $`k\in I`$ create an independent layer, in order. A prescription chooses a subset $`M`$ of earlier vertices, all at indices adjacent to $`k`$, and a proposed edge label $`\tau(u)\in T`$ for each $`u\in M`$. It is legal if each edge $`uv`$ within $`M`$ with $`u\lt v`$ satisfies

```math
 t(uv)=\tau(u),\qquad
 \tau(u)\rightsquigarrow_{d(\pi(u)\pi(v))}\tau(v).
```

Make $`(\lambda^{|M|}\cdot N)^+`$ copies of each legal prescription, each adjacent precisely to $`M`$ among earlier vertices with these labels. Well-order within each layer in any way. This set recursion gives (5) by taking the prescription at the greatest vertex of a triangle. For the Ramsey assertion fix a coloring by $`\lambda`$.

At each $`i`$ we will choose an injection $`p_i:B\times T\times Z\to L_i`$ into its layer, followed by an injection $`e_i:X\to B`$. Write

```math
 v_i(t,z)=p_i(e_i(\ell(t)),t,z).
```

At stage $`k`$ say an earlier entry $`v_i(t,z)`$ is live if

```math
 z(j)=e_j(h_{d(ij)}(t))\quad (i\lt j\lt k).
```

For $`b\in B`$ let $`M_b`$ consist of all live entries at indices $`i`$ adjacent to $`k`$ with $`z(k)=b`$. Prescribe $`\tau(v_i(t,z))=t`$. This is well-defined by injectivity. Each selected vertex at a previous stage $`j`$ in block $`b'`$ was taken to have precisely that stage's earlier neighborhood $`M_{b'}`$ and its prescribed labels. Hence if $`v_i(t,z),v_j(u,y)\in M_b`$ are adjacent with $`i\lt j`$, their edge has label $`t`$ and $`z(j)=e_j(\ell(u))`$. Liveness gives $`z(j)=e_j(h_{d(ij)}(t))`$. Injectivity gives (4), so the prescription is legal.

For each distinct prescription used here, some $`N`$ or more copies have identical incoming color vectors. Otherwise at most $`\lambda^{|M_b|}\cdot N`$ copies would exist. Use distinct such copies for all entries $`p_k(b,t,z)`$ requiring this prescription. This works also when several blocks have the same empty prescription. Denote by $`s_b`$ the common vector on $`M_b`$. Form the table

```math
 S_b(t,i)=\{s_b(v_i(t,z)):\ v_i(t,z)\in M_b\},
```

with empty entries at non-earlier indices. Some table occurs at least $`|X|`$ times by the choice of $`B`$. Choose $`e_k`$ injecting $`X`$ into blocks with this table. This finishes the recursion.

For $`i,t`$ use the word $`z_{i,t}(j)=e_j(h_{d(ij)}(t))`$ for $`j>i`$, filled arbitrarily elsewhere. The entry $`m_i(t)=v_i(t,z_{i,t})`$ is live at every later stage. For $`i\lt k`$ adjacent in $`D`$ let $`f_t(i,k)`$ be its color to any selected copy in block $`e_k(h_{d(ik)}(t))`$ at $`k`$. Fill all unused matrix entries by a default value.

The window lemma on these matrices gives $`t`$ with a successor of the same matrix for each direction. Choose $`i\lt j\lt k`$ forming a triangle of $`D`$ of common color $`c`$ in $`f_t`$. Choose $`u`$ with $`f_u=f_t`$ and $`h_{d(ij)}(t)=\ell(u)`$. At $`k`$ the table in block $`e_k(h_{d(jk)}(u))`$ contains $`c`$ in the entry $`(u,j)`$ by $`m_j(u)`$. The table in block $`b=e_k(h_{d(ik)}(t))`$ is identical. Thus some $`v_j(u,y)\in M_b`$ has incoming-vector value $`c`$ there. This vertex and $`m_i(t)`$ send color $`c`$ to any selected vertex of block $`b`$ at $`k`$. Their own edge has color $`c`$ since $`v_j(u,y)`$ was selected in block $`e_j(\ell(u))=e_j(h_{d(ij)}(t))`$ at $`j`$. This gives the required triangle. In particular, no simultaneous choice of the final transferred witness across several directions is needed.

## 4. Two applications and cancellation

We use the elementary pair partition relation that the complete graph on $`(2^\mu)^+`$ arrows $`K_3`$ in $`\mu`$ colors for infinite $`\mu`$. A proof by least representatives is in [Section 2 of the earlier paper](https://github.com/1337isnot1337/solved-conjectures/blob/fc8f57d5f893407d6981077141ba7301ad2dc907/research/erdos-596-edge-ramsey/WHEELS.md).

Start with such a complete graph for $`\lambda`$. Apply Section 3 with just one direction to obtain $`H`$ with edge labels $`q`$. In order to apply the lift in reverse, form a graph $`D`$ on the lexicographically ordered product $`J\times V(H)`$, where $`J`$ is the initial ordinal of size $`(2^\mu)^+`$ for $`\mu=\lambda^{|E(H)|}`$. For $`s\lt t`$ join $`(s,u)`$ to $`(t,v)`$ if $`u>v`$ and $`uv\in E(H)`$. It projects decreasingly on edges to $`H`$. Any $`\lambda`$-coloring assigns a vector indexed by the edges of $`H`$ to each $`s\lt t`$, reading each edge in decreasing order. Choose three indices whose pair vectors coincide. A monochromatic triangle in $`H`$ for this vector, placed in decreasing order on the three increasing indices, gives one in $`D`$.

Pull $`q`$ back to $`D`$. Apply Section 3 to $`D`$ using as generators the set of $`q`$-labels and putting $`d(e)=q(e)`$. Denote the resulting graph by $`G`$ and the new labels by $`p`$. Pull $`q`$ back once more. Read the vertices of $`G`$ in the **reverse** of its well-order. This is now only a linear order, which suffices. For $`x\lt y\lt z`$ forming a triangle, (5) gives

```math
 \begin{aligned}
 q(xz)&=q(xy), & q(xz)&\rightsquigarrow q(yz),
 \\ p(xz)&=p(yz), & p(xz)&\rightsquigarrow_{q(yz)}p(xy).
 \end{aligned} \tag{6}
```

Here the first shift has just one direction.

Fix a subgraph $`F`$ with at most $`m`$ edges. On its edge set draw two types of arrows for every triangle $`x\lt y\lt z`$,

```math
  xz\xrightarrow{P}xy,\qquad xz\xrightarrow{Q}yz .
```

A walk records its letters in order with inverses for backward steps. We claim that the word on every fundamental cycle in this graph of arrows reduces freely to the identity.

First give an integer height $`b(t)`$ to each $`q`$-label $`t`$ used on $`F`$ so that the first shift in (6) increases height by one. To do this take the graph on these labels with precisely those indicated shifts, choose a spanning forest, and integrate the increments along each tree starting at zero. Each extra edge closes a walk of length at most the number of labels, at most $`m`$. The single-generator cancellation from (4) verifies that edge too. Thus a $`P`$ step preserves the height of the $`q`$-label, and a $`Q`$ step increases it by one.

Take any fundamental cycle of the graph of arrows. Its length is at most $`m`$. The $`Q`$ steps do not move the $`p`$-window. Discarding them, the signed $`P`$ steps trace a closed walk of $`p`$-windows with direction $`q(yz)`$ for the corresponding triangle. By (4) the resulting word on the alphabet of $`q`$-labels reduces freely to the identity. Replace each letter $`t`$ by the group element

```math
 Q^{b(t)-1}P Q^{-(b(t)-1)}
```

and each inverse by the inverse element. The product is still the identity. At a $`P`$ step in either direction, the height at its two ends is $`b(q(yz))-1`$ by (6). Hence the intervening powers of $`Q`$ in the product have exactly the exponents of the intervening runs of signed $`Q`$ steps in the original walk. More explicitly, if $`W`$ is its original word and $`b_0`$ is the starting height, the substituted product is $`Q^{b_0}WQ^{-b_0}`$, by telescoping. This proves the claim, including a walk with no $`P`$ steps.

## 5. Coloring the split graph

Assign each edge of $`F`$ an ordered pair of distinct colors from $`\{0,1,2\}`$, read at its smaller and larger ends. A $`P`$ step must preserve the first entry and replace the second by the missing color. A $`Q`$ step must preserve the second entry and replace the first by the missing color. These operations are involutions, so use the same rules for their inverses. Choose an arbitrary pair at a root of each spanning tree of the graph of arrows and propagate the rules. The cancellation just proved verifies each non-tree edge. In particular, if $`xz`$ has pair $`(a,c)`$ on a triangle $`x\lt y\lt z`$, then $`xy`$ and $`yz`$ have pairs $`(a,b)`$ and $`(b,c)`$ for the remaining color $`b`$.

Two incident edges in a triangle therefore assign the same color to their common vertex. A path in a link propagates that agreement throughout its component. This defines a coloring of $`\widehat F`$, proper because the two colors at any edge differ. Color isolated vertices arbitrarily. This proves the theorem.

For the cycle square on $`n\ge 7`$ vertices, the four neighbors at each vertex induce a path, so the splitting does nothing. A three-coloring would repeat with period three since each three successive vertices form a triangle. This is impossible for $`3\nmid n`$. Here there are $`2n`$ edges and just $`n`$ triangles, while the dimension of the rational cycle space is $`n+1`$. Thus the triangle boundaries cannot span that space.

The theorem places no restriction from this splitting test alone on triangle-free forbidden graphs, since splitting separates every one of their edges. The general triangle row and the full classification in [the project issue](https://github.com/1337isnot1337/solved-conjectures/issues/1085) remain open in this argument.
