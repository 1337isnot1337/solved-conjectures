# Triangle Ramsey graphs with no short odd cycle in any neighborhood

OpenAI Codex and Cinna Davis · 26 December 2026

For every infinite cardinal $`\lambda`$ and every finite bound $`g`$, we construct in ZFC a graph in which every $`\lambda`$-edge coloring has a monochromatic triangle, yet every odd cycle in every open neighborhood has length greater than $`g`$. In particular, we can forbid the cone over a pentagon. We give an exact criterion for the triangle target in Erdős Problem 596 when the rational cycle space of the forbidden graph is spanned by triangles. This includes all cones.

## 1. The question and the conclusions

Graphs are simple and their vertex sets may have arbitrary cardinality. Copies are injective and preserve edges. Extra edges are allowed. Write $`G\to_\lambda H`$ if every map from $`E(G)`$ to $`\lambda`$ makes all edges of some copy of $`H`$ the same color. The map need not be surjective. Even isolated vertices of a copy must have distinct images.

For finite $`F,H`$ call $`(F,H)`$ **exceptional** if both conditions hold.

1. For every positive integer $`n`$ some $`F`$-free graph $`G`$ satisfies $`G\to_n H`$.
2. Every $`F`$-free graph $`G`$ admits a countable edge coloring with no monochromatic $`H`$.

For finite forbidden and target graphs, these are the two conditions in the modern statement of Erdős Problem 596 [1]. Erdős posed the underlying implication from finite to infinite palettes in Problem 5 of *Some problems on finite and infinite graphs*, pp. 224–225 [2]. Exceptionality records failure at the countable palette when the finite premise holds.

**Theorem 1.** For every infinite $`\lambda`$ and integer $`g\ge 0`$ there is a graph $`G`$ such that $`G\to_\lambda K_3`$ and, for every vertex $`x`$, the graph $`G[N_G(x)]`$ has no odd cycle of length at most $`g`$.

Here $`N_G(x)`$ is the open neighborhood. The root $`x`$ may be any vertex of the same host. The host may depend on both parameters.

**Theorem 2.** Suppose $`F`$ is finite and its signed rational cycle space is spanned by its triangle boundaries. Then

```math
(F,K_3)\text{ is exceptional}
\quad\Longleftrightarrow\quad
\chi(F)\le 3\quad\text{and}\quad \mathop{\mathrm{tw}}(F)\ge 3.
```

In fact the finite condition is equivalent to the treewidth inequality for every finite $`F`$. The countable condition holds for every three-colorable $`F`$. Under the spanning hypothesis, if $`\chi(F)>3`$, then for **each** infinite $`\lambda`$ there is an $`F`$-free graph arrowing $`K_3`$ in $`\lambda`$ colors.

**Corollary.** Let $`B`$ be a finite graph and $`F`$ its cone, obtained by adjoining a root adjacent to every vertex of $`B`$. Then $`(F,K_3)`$ is exceptional exactly when $`B`$ is bipartite and contains a cycle. In particular the pair for the six-vertex cone over $`C_5`$ satisfies condition 1 and fails condition 2.

For exclusion alone the rooted hypothesis is weaker. It suffices that some vertex of $`F`$ is adjacent to **all** vertices of one odd cycle in $`F`$. It need not be adjacent to the rest of $`F`$. Theorem 1 with $`g`$ equal to that cycle length then gives an $`F`$-free witness for each infinite palette.

We first construct the witnesses. A single construction imposes a rule at the least vertex of each triangle. A second application, with the order reversed on edges by an intermediate projection, adds a rule at the greatest vertex. Together the two rules control the whole neighborhood of each root. Sections 5 and 6 give the countable and finite criteria used to finish Theorem 2.

## 2. Two ingredients for the construction

**Pair coloring.** For every infinite $`\mu`$ the complete graph on the initial ordinal $`J`$ of size $`(2^\mu)^+`$ arrows $`K_3`$ in $`\mu`$ colors. To see this, suppose a coloring avoids monochromatic triangles. For each $`u\in J`$, repeatedly take the least point strictly above all previous choices whose colors to them agree with those of $`u`$. Stop on choosing $`u`$. Before stopping, $`u`$ is always a candidate, even at a limit step. Thus every proper choice lies below $`u`$.

The colors of the proper choices to $`u`$ are distinct. If two agreed, the later choice would match $`u`$ at the earlier one and give a monochromatic triangle. Hence the list of proper choices has ordinal length less than $`\mu^+`$. The list of their colors to $`u`$, with its length, recovers each successive choice by the least-point rule and then recovers the terminal point $`u`$. But there are at most $`\mu^+\cdot\mu^\mu=2^\mu`$ lists, a contradiction. The equality follows from $`2^\mu\le\mu^\mu\le(2^\mu)^\mu=2^\mu`$ and Cantor's theorem.

**Shift graphs.** Fix an integer $`r\ge 2`$. On the increasing $`r`$-tuples $`T`$ of an ordinal $`\Lambda`$, write $`\ell(t)`$ and $`h(t)`$ for the prefix and suffix of length $`r-1`$. Both belong to the set $`X`$ of increasing $`(r-1)`$-tuples. Put an arc $`t\to a`$ when $`h(t)=\ell(a)`$. Such a step drops the first entry and appends a larger one. The first entry strictly increases, so each underlying edge has a unique direction.

Given any infinite $`\nu`$, choose $`\Lambda`$ so that the underlying graph has chromatic number greater than $`\nu`$. Indeed a proper $`\delta`$-coloring would color each shorter tuple by the set of colors of its right extensions, using at most $`2^\delta`$ colors. For two consecutive shorter windows, their combined $`r`$-tuple has a color in the first set and absent from the second, by adjacency to every extension of the second. At length one every pair in increasing order is consecutive in this sense. Thus $`|\Lambda|`$ larger than $`r-1`$ successive power sets starting from $`\nu`$ suffices.

Every closed walk of length $`m<r`$ in the underlying shift has equally many forward and backward steps. Let $`s_i`$ be the cumulative sum of the first $`i`$ steps, signed $`+1`$ forward and $`-1`$ backward, with $`s_0=0`$. Put $`M=\max_i s_i`$. In window $`i`$ follow position $`1+M-s_i`$, numbering from one. The positions lie between $`1`$ and $`r`$ because $`\max s_i-\min s_i\le m`$. Consecutive positions hold the same entry by the shift rule. In the final window that entry must be back in its original position since all entries are distinct. Hence $`s_m=0`$. In particular $`m`$ is even. Repeated windows and backtracking are allowed.

## 3. A labeled graph over an ordered Ramsey graph

The address words and the selection of rows below adapt the Epoch AI GPT-6.2 Astra proof of Problem 595 [3]. Its host condition tests earlier neighborhoods for triangles. Here labels on the host edges enforce a shift rule on **every** triangle before a coloring is given. We also allow a general ordered Ramsey graph to index the layers. For a different approach to Problem 595 using first differences see [4].

**Lifting lemma.** Let $`D`$ be a graph on a well-ordered set $`I`$ with $`D\to_\lambda K_3`$, where $`\lambda`$ is infinite. Given $`r\ge 2`$, there is a well-ordered graph $`L\to_\lambda K_3`$ mapping to $`D`$ by a map that preserves edges and is strictly increasing on each edge. Its edges have labels $`q`$ in an $`r`$-shift satisfying, on every triangle $`u<v<w`$,

```math
q(uv)=q(uw),\qquad q(uw)\to q(vw). \tag{1}
```

**Building the graph.** Use Section 2 with $`\nu=\lambda^{|I\times I|}`$ to choose the shift $`T`$ and its shorter windows $`X`$. Take a cardinal $`B`$ larger than both $`|X|`$ and the number of functions from $`T\times I`$ to $`\mathcal P(\lambda)`$. Put $`Z=B^I`$ and $`N=|B\times T\times Z|`$. An element of $`Z`$ is a word specifying a block at each index.

Build independent layers by recursion on $`k\in I`$. A prescription consists of a set $`A`$ of earlier vertices and a map $`\tau:A\to T`$. Every layer $`i`$ represented in $`A`$ must have $`ik\in E(D)`$. Require for all adjacent $`u,v\in A`$ with $`u<v`$ that

```math
q(uv)=\tau(u),\qquad \tau(u)\to\tau(v).
```

In checking the prescription, compare adjacent earlier vertices by their layer indices. For each legal prescription make $`(\lambda^{|A|}\cdot N)^+`$ vertices at $`k`$, with earlier neighborhood exactly $`A`$ and incident label $`\tau(u)`$ at $`u\in A`$. Use disjoint copies indexed by layer, prescription and ordinal below the indicated successor cardinal. The earlier union is a set at each step, so the prescriptions form a set and transfinite recursion and replacement give a set-sized graph. Order the layers by $`I`$ and well-order within them arbitrarily. Only comparisons between distinct layers entered the prescriptions. Layer projection has the required properties, and the prescription at the last vertex of each triangle proves (1).

**Selecting rows.** Now fix a coloring $`c:E(L)\to\lambda`$. At layer $`i`$ we will choose an injection $`p_i:B\times T\times Z\to L_i`$ into that layer and then an injection $`e_i:X\to B`$. Write

```math
v_i(t,z)=p_i(e_i(\ell(t)),t,z).
```

Say this entry is live at a later stage $`k`$ if $`z(j)=e_j(h(t))`$ for every $`i<j<k`$, including indices not adjacent to $`i`$ in $`D`$.

At stage $`k`$ the preceding choices are fixed. For each $`b\in B`$ take $`A_b`$ to consist of all $`v_i(t,z)`$ live at $`k`$ such that $`ik\in E(D)`$ and $`z(k)=b`$. Prescribe label $`t`$ at that entry. The description is unique by injectivity. Suppose adjacent members $`v_i(t,z)`$ and $`v_j(a,y)`$ occur, with $`i<j`$. At stage $`j`$ the latter was selected in block $`e_j(\ell(a))`$ with exactly that block's prescribed earlier neighborhood. Thus the edge label is $`t`$ and $`z(j)=e_j(\ell(a))`$. Liveness at $`k`$ also gives $`z(j)=e_j(h(t))`$. Injectivity yields $`h(t)=\ell(a)`$, proving legality.

For each distinct prescription used, group its copies by their full vector of incoming colors on $`A_b`$. There are at most $`\lambda^{|A_b|}`$ vectors. Some group has at least $`N`$ members, since otherwise the total would be at most $`\lambda^{|A_b|}\cdot N`$. This single group suffices for all triples $`(b,t,z)`$ using the same prescription, even when several blocks have empty neighborhoods. Select distinct copies for $`p_k(b,t,z)`$. For each block $`b`$, every selected copy in it has the same vector $`s_b:A_b\to\lambda`$.

Form the table

```math
S_b(t,i)=\{s_b(v_i(t,z))\mid z\in Z,\ v_i(t,z)\in A_b\}
```

for earlier $`i`$, with empty entries elsewhere. Some table occurs on at least $`|X|`$ blocks. Otherwise the number of blocks would be at most the number of possible tables times $`|X|`$, strictly less than $`B`$ by infinite cardinal multiplication. Choose $`e_k`$ injectively into blocks with this common table. This completes the recursion. All words were available at each layer, so a limit stage requires no intersection of successively thinned sets. The choices can be made in fixed well-orders of the possible data once the host is built.

**Finding a triangle.** Now define $`z_t(j)=e_j(h(t))`$ for all $`j`$ and $`m_i(t)=v_i(t,z_t)`$. For $`i<k`$ with $`ik\in E(D)`$, this mark is live at $`k`$ and belongs to $`A_{e_k(h(t))}`$. Write $`f_t(i,k)`$ for its color to any selected vertex in that block at $`k`$. Fill all other entries of the matrix $`f_t`$ with one fixed default color. Since there are at most $`\nu`$ matrices, the chromatic bound gives an arc $`t\to a`$ with $`f_t=f_a`$. On the edges of $`D`$ the upper entries of $`f_t`$ give a coloring, so there is a triangle $`i<j<k`$ with

```math
f_t(i,j)=f_t(i,k)=f_t(j,k)=d.
```

At $`k`$ the entry $`(a,j)`$ of the table in block $`e_k(h(a))`$ contains $`d=f_a(j,k)`$, witnessed by $`m_j(a)`$. The table in block $`b=e_k(h(t))`$ is equal to it. Take a witness $`v=v_j(a,y)`$ in $`A_b`$ for that entry there. Both $`v`$ and $`m_i(t)`$ send color $`d`$ to any selected vertex of block $`b`$ at $`k`$. Moreover $`v`$ was selected at $`j`$ in block $`e_j(\ell(a))=e_j(h(t))`$, so its edge to $`m_i(t)`$ also has color $`d`$. This proves the lemma. Only one witness was transferred between tables. Equality of incoming vectors on different domains was never required.

## 4. Opposite orders and the pentagon

Choose the same window length $`r>g`$ with $`r\ge 2`$ for both lifts. Apply the lemma to a complete well-ordered graph from Section 2 with $`\mu=\lambda`$, obtaining $`H`$. We need a well-ordered Ramsey index projecting decreasingly on edges to $`H`$. Reversing an infinite well-order need not give a well-order.

Choose $`J`$ by the pair coloring result for $`\mu=\lambda^{|E(H)|}`$. Order $`J\times V(H)`$ lexicographically with $`J`$ first. For $`s<t`$, join $`(s,u)`$ and $`(t,v)`$ exactly when $`u>v`$ and $`uv\in E(H)`$. Call this graph $`D`$. A $`\lambda`$-edge coloring of $`D`$ assigns to each $`s<t`$ a vector indexed by the edges $`uv`$ of $`H`$ written $`u>v`$, using the color of the corresponding edge between layers $`s,t`$. Find three increasing indices with equal pair vectors. The common vector colors $`H`$, so some triangle of $`H`$ is monochromatic in it. Place its vertices in decreasing order at these three indices. This proves $`D\to_\lambda K_3`$.

Apply the lemma again, now to $`D`$, to obtain $`G`$ with label $`q`$. The composite projection to $`H`$ decreases strictly on edges. Pulling back the first label yields a label $`p`$ in the first shift satisfying on every triangle $`u<v<w`$

```math
p(vw)=p(uw),\qquad p(uw)\to p(uv). \tag{2}
```

The two shifts may use different underlying ordinals. Only the walk bound for each will matter.

Fix **any** root $`x`$. Suppose $`y_0,\ldots,y_{n-1}`$ form a cycle of length $`n\le g`$ in $`G[N_G(x)]`$. Thus every spoke $`xy_i`$ and every cyclic rim edge $`y_i y_{i+1}`$ must be present. Classify rim vertices as below or above $`x`$ in the final order. Let $`a,b,c`$ count respectively the steps below to below, above to above and between sides. The number $`c`$ is even because each such step changes sides.

Read the $`q`$-labels on the spokes around the cycle. On an above-to-above step the labels agree by (1). On each other step they are adjacent in the underlying shift, since the two spokes and the rim edge form a triangle. For $`p`$ the equalities occur on below-to-below steps by (2), with adjacency on the others. Discarding equality steps gives closed walks of lengths $`a+c`$ and $`b+c`$, both at most $`g`$ and possibly zero. Both lengths are even by Section 2. Thus $`n=(a+c)+(b+c)-c`$ is even. This proves Theorem 1.

For the pentagon take $`g=5`$ and $`r=6`$. A copy of its cone would give just such a cycle at the image of its apex, even if the image has extra chords. The countable-palette witness is also a witness for every finite palette by inclusion, so this pair fails precisely the second condition. The ordinary presence of a pentagon away from a common neighbor gives no such contradiction.

Two quantifiers are essential. No one graph works for every infinite palette, since its edges can be colored injectively with enough colors. Nor can a single host omit all odd wheels and arrow a triangle even in two colors. In that case every neighborhood would be bipartite, by coloring each component by parity of distance from a chosen vertex. In a well-order color each edge by the side of its larger endpoint in the bipartition at its smaller endpoint. The two edges at the least vertex of any triangle differ.

## 5. The countable condition and rooted links

Yi Yu's Theorem 1 [5, pp. 1–3] already handles arbitrary hosts and a designated family $`\mathcal R`$ of triangles. For each fixed finite $`t\ge 2`$, if there are no disjoint parts of sizes $`t,t,(2^{\aleph_0})^+`$ with all transversal triples in $`\mathcal R`$, a countable edge coloring avoids monochromatic members of $`\mathcal R`$. The last part has size the successor of the continuum. Yu [6, Theorem 1, p. 2] proves the rooted link lemma below for countably many colors with no restriction on the size of the host. His additional conclusion for at most countable test subgraphs assumes $`|V(G)|\le\sup_{m<\omega}(2^{\aleph_0})^{+m}`$. We adapt his argument for finite tests to an arbitrary infinite palette.

For a designated family $`\mathcal R`$, the link $`J_x`$ has vertices $`V(G)\setminus\{x\}`$ and edges $`uv`$ with $`\{x,u,v\}\in\mathcal R`$. For a graph $`A`$ on specified vertices of $`G`$, put

```math
D(A)=\{y\in V(G)\setminus V(A)\mid A\subseteq J_y\}.
```

The inclusion is on the specified vertices. Every required edge must give a designated triangle with **the same** root $`y`$.

**Rooted link lemma.** Suppose every $`\lambda`$-edge coloring of $`G`$ has a monochromatic member of $`\mathcal R`$, where $`\lambda`$ is infinite. Put $`\mu=2^\lambda`$. Then for some $`x`$ there is a subgraph $`L\subseteq J_x`$ with $`\chi(L)>\lambda`$ such that $`|D(A)|\ge\mu^+`$ for every finite subgraph $`A\subseteq L`$. The set of roots may depend on $`A`$.

**Proof.** We use the following closure observation. If every nonempty finite subset $`S`$ of a vertex set is assigned a set of at most $`\mu`$ vertices, close a subset $`U`$ by adjoining all assigned sets for subsets of the current set and iterating for $`\omega`$ steps. The union is closed by finiteness of the arguments and is the least closed superset. Its size is at most $`\max(\mu,|U|)`$ by counting finite subsets at each step. For a vertex set of cardinal $`\kappa>\mu`$, enumerate it in type $`\kappa`$ and let $`U_\alpha`$ be the closure of the first $`\alpha`$ vertices. This chain starts empty, covers the set and is continuous at limits since a union of a chain of closed sets is closed. Each layer $`U_{\alpha+1}\setminus U_\alpha`$ has cardinal at most $`\max(\mu,|\alpha+1|)<\kappa`$, even for singular $`\kappa`$.

Assume the conclusion fails. This failure passes to induced subgraphs with the restricted family, since a witness there would remain one in $`G`$. We produce an avoiding coloring by induction on $`\kappa=|V(G)|`$. If $`\kappa\le\mu`$, give vertices distinct binary strings of length $`\lambda`$ and color each edge by the first coordinate of disagreement. A monochromatic triangle would require three distinct bits at one coordinate.

Otherwise assign to each nonempty finite $`S`$ the union of $`D(A)`$ over all graphs $`A`$ on $`S`$ with $`|D(A)|\le\mu`$. There are only finitely many such graphs to consider. Use the closed chain just constructed. For $`x\in U_{\alpha+1}\setminus U_\alpha`$, every finite subgraph $`A`$ of $`J_x[U_\alpha]`$ with at least one vertex has $`|D(A)|>\mu`$, since otherwise closure would put $`x`$ in $`U_\alpha`$. The empty graph has all vertices as roots. Thus $`J_x[U_\alpha]`$ has a proper vertex coloring $`d_x`$ with at most $`\lambda`$ colors, or it would itself witness the conclusion.

Give an edge from this $`x`$ to an earlier layer vertex $`y`$ color $`(1,d_x(y))`$. Within each layer use induction with tag $`0`$. Both palettes fit into $`\lambda`$. A designated triangle within one layer is handled by induction, one meeting exactly two layers sees both tags, and one meeting three layers has two different colors at its latest vertex by the proper link coloring. This proves the lemma by contraposition.

**Tripartite consequence.** For any positive integer $`t`$, a graph omitting $`K_{t,t}`$ has at most countable chromatic number. Here is the Erdős–Hajnal argument in the form used in Yu's Lemma 2 [5, p. 2]. Induct on cardinality to get a well-order with finitely many earlier neighbors per vertex. At most countable sets admit an enumeration in type at most $`\omega`$. For larger sets use the closure observation with bound $`\aleph_0`$, assigning to each $`t`$-set its common neighbors and to other sets the empty set. There are fewer than $`t`$ common neighbors, all outside that $`t`$-set. Each vertex of a layer has fewer than $`t`$ neighbors in preceding layers by closure. Concatenate the inductive orders of the layers and color greedily with countably many colors.

Consequently $`L`$ in the lemma contains $`K_{t,t}`$ for each finite $`t\ge 1`$. Its two parts together with $`\mu^+`$ common roots give all the designated transversal triples. In an ordinary graph these give a $`K_{t,t,\mu^+}`$, with no restrictions on edges inside parts. For any finite list of these bicliques in $`L`$, applying the lemma to their union gives a single set of roots that works for the whole list.

In fact, in **each** $`\lambda`$-edge coloring of a graph arrowing $`K_3`$, some one color class, viewed as a spanning graph, itself arrows $`K_3`$ in $`\lambda`$ colors. Otherwise refine each class by an avoiding coloring. The pair of colors uses only $`\lambda\cdot\lambda=\lambda`$ colors and avoids a monochromatic triangle. Applying the preceding result to all triangles of that one class gives monochromatic $`K_{t,t,\mu^+}`$ for every finite $`t`$ in this same color. The copies need not be nested. This refinement is separate from extending a particular monochromatic triangle.

Every finite three-colorable $`F`$ embeds in one of these graphs by its color classes, taking $`t\ge\max(1,|V(F)|)`$. Hence an $`F`$-free graph admits a triangle-avoiding countable edge coloring when $`\chi(F)\le 3`$. Also, for any finite three-colorable $`H`$ containing a triangle, $`G\to_\lambda K_3`$ and $`G\to_\lambda H`$ are equivalent for infinite $`\lambda`$. The implication back uses the triangle in $`H`$.

## 6. The finite condition

A tree decomposition has vertex sets called bags indexed by a tree. Every vertex occurs, the ends of each edge occur together, and the bags containing a fixed vertex form a connected subtree. Treewidth is the least possible maximum bag size minus one. For a finite graph we can take a finite tree by restricting to a finite subtree connecting bags witnessing vertex and edge coverage. Use width $`-1`$ for the empty graph.

**Finite criterion.** For finite $`F`$ the first condition of Section 1 with $`H=K_3`$ holds exactly when $`\mathop{\mathrm{tw}}(F)\ge 3`$.

We use the finite girth Ramsey theorem of Reiher and Rödl [7], in the form of Definition 1.1 and Theorem 1.2 of Reiher, Rödl and Schacht [8, pp. 2–3]. For integers $`n\ge 1`$ and $`s\ge 2`$ it gives a finite graph with a family of designated triangles meeting every $`n`$-edge coloring in a monochromatic member. Any subfamily of size from $`2`$ through $`s`$ can be **extended** by at most its size minus two further members of the family to a forest of copies. This means the enlarged family can be listed so that each triangle after the first meets the preceding union in no vertices, one vertex, or two vertices spanning a common edge. A single triangle is already a forest. The two-color assertion also implies the one-color case.

The union of a forest of triangles has treewidth at most two. Add a bag for each triangle in turn, joining it to an earlier bag containing the intersection, or to any bag for an empty intersection. This preserves connectedness for each vertex. Treewidth cannot increase on taking subgraphs, by restricting bags.

Suppose $`\mathop{\mathrm{tw}}(F)\ge 3`$. Take $`s=\max(2,|E(F)|)`$ and keep just the union of the designated triangles. Any coloring of this union extends arbitrarily to the original graph, so it still arrows $`K_3`$ in $`n`$ colors. A copy of $`F`$ would have its edges covered by at most $`|E(F)|`$ designated triangles, choosing one per edge. Extend them to a forest as above. This gives a width-two decomposition of the nonisolated part of $`F`$. Adding singleton bags for the isolates preserves the bound, a contradiction.

For the converse we include an elementary triangle argument. The related forest forcing result is [8, Theorem 1.3]. Suppose $`\mathop{\mathrm{tw}}(F)\le 2`$. Make each bag of a width-at-most-two decomposition a clique. The resulting graph has an elimination order in which the later neighbors of each vertex form a clique of size at most two. Indeed, discard any leaf bag contained in its neighbor. Otherwise a vertex of the leaf absent from its neighbor occurs nowhere else by connectedness. Remove it, recording it next in the order, and continue. In a final single bag any order works.

In reverse order we can therefore embed the clique completion, hence $`F`$, into a graph $`P`$ formed from a triangle by repeatedly adjoining a new vertex adjacent to both ends of an existing edge. Start with a spare triangle. For each new vertex choose the edge of its two already embedded neighbors in the completion, any incident edge for one neighbor, or any edge for none. All vertices have incident edges throughout. This also allows isolated vertices.

Set $`m=|V(P)|`$. If a graph with an edge has at least $`m`$ common neighbors for the ends of every edge, we can embed $`P`$ greedily. Start with an edge, complete the initial triangle, and at each step fewer than $`m`$ vertices have been used. Thus every subgraph of an $`F`$-free graph that has an edge has one lying in fewer than $`m`$ triangles of that subgraph. In a finite such graph successively remove these edges and color in reverse order. When restoring an edge, each triangle completed by it forbids at most one color. The $`m`$ colors suffice.

This extends to arbitrary hosts. Each finite set of triangle constraints is satisfiable by the finite argument applied to the union of the edges in those constraints. Well-order the edge variables and fix a color at each step preserving finite satisfiability of the constraints and choices. If no color worked, the union of the finitely many finite obstructions would contradict finite satisfiability before that step. At limits every finite collection of choices was made by some earlier stage. This gives a full avoiding coloring and disproves condition 1 at $`n=m`$. The empty forbidden graph leaves no host. This completes the finite criterion.

The earlier treatment of apex-bipartite forbidden graphs [9] already uses the finite forest criterion and covers even wheels. The use of higher shifts for odd-cycle targets in [10] concerns a different target family.

## 7. Rational cycles and integer labels

Choose an orientation of the edges of $`F`$. A walk gives a signed edge vector by counting forward traversals positively and backward traversals negatively. The rational cycle space $`Z_1(F,\mathbb Q)`$ is the kernel of the oriented incidence matrix, whose column for $`uv`$ directed from $`u`$ to $`v`$ is $`\mathbf e_v-\mathbf e_u`$. Let $`T_1(F,\mathbb Q)`$ be the span of the signed boundary vectors of triangles. Both spaces change by the same coordinate sign changes under reorientation.

For clarity, the spanning hypothesis has the following rooted formulation. Take a spanning tree in each component, choose its root, and write $`R_v`$ for the signed tree path from that root to $`v`$. Require for every edge oriented from $`u`$ to $`v`$ that

```math
R_u+\mathbf e_{uv}-R_v\in T_1(F,\mathbb Q). \tag{3}
```

Here $`\mathbf e_{uv}`$ denotes the unit coordinate of that oriented edge. Tree edges give zero. Each other edge gives its fundamental cycle. These cycles are a basis over any field. Each has a unique non-tree coordinate, and subtracting their multiples from any cycle leaves a vector supported on the forest with zero incidence. Removing leaves shows this residual vector is zero. Thus (3) is equivalent to $`Z_1(F,\mathbb Q)=T_1(F,\mathbb Q)`$ independently of the choices.

**The integer condition.** Use the graph of Section 4 for a given infinite $`\lambda`$ with $`r>|E(F)|`$ and $`r\ge 2`$. If it contains $`F`$, the induced order on the copy gives an order on $`V(F)`$ and there are integer functions $`Q,P`$ on $`E(F)`$ such that on each triangle $`u<v<w`$

```math
\begin{aligned}
Q(uv)&=Q(uw)=Q(vw)-1,
\\ P(vw)&=P(uw)=P(uv)-1.
\end{aligned} \tag{4}
```

Indeed, in either shift restrict to the graph on the labels actually used by edges of the copy. There are at most $`|E(F)|`$ such vertices. Give arcs increment $`+1`$ and use the negative increment against an arc. Integrate along a rooted spanning tree in each component, starting at height zero. Each non-tree edge closes a fundamental cycle of length at most the number of used vertices, strictly less than $`r`$. Signed balance from Section 2 ensures its height difference also equals the prescribed increment. Composing with $`q`$ and $`p`$ gives (4) by (1) and (2). Repetitions of labels only decrease the number of used vertices.

**From (4) to a coloring.** The edgeless case is immediate. Orient edges increasingly in the order of (4), put $`M=\max_{e\in E(F)}(Q(e)+P(e))`$, and assign each edge the positive integer

```math
w(e)=2^{M-Q(e)-P(e)}.
```

On $`u<v<w`$ forming a triangle set $`a=Q(uv)`$ and $`b=P(vw)`$. The pairs $`(Q,P)`$ on $`uv,uw,vw`$ respectively are

```math
(a,b+1),\qquad (a,b),\qquad (a+1,b).
```

Thus $`w(uv)=w(vw)`$ and $`w(uw)=w(uv)+w(vw)`$. The linear functional given by signed summation of $`w`$ vanishes on every triangle boundary, hence on its rational span. Under (3), put $`h(v)=w\cdot R_v`$. Then

```math
h(v)-h(u)=w(uv)\qquad (u\lt v,\ uv\in E(F)).
```

The potentials are integers because the paths are integral. Reducing $`h`$ modulo three gives a proper coloring, since no power of two is zero modulo three. This argument takes the signed sums over the rationals **before** reducing the integer potentials. The coefficients expressing a cycle as a sum of triangles may have denominators divisible by three.

Spanning over $`\mathbf F_3`$ already implies rational spanning. Indeed the cycle dimension is $`|E(F)|-|V(F)|+c(F)`$ over either field, where $`c(F)`$ counts the components, by the forest basis. If the matrix of integral triangle boundaries has this rank modulo three, a minor of that size is nonzero modulo three and hence over $`\mathbb Q`$. The zero-dimensional case is automatic. No reverse implication is needed.

Even without spanning, (4) gives an orientation in which every triangle is cyclic. Keep the increasing direction when $`w(e)\equiv 1\pmod 3`$ and reverse it when $`w(e)\equiv -1\pmod 3`$. The two short edges of a triangle have the same residue and the long edge has its negative. This orientation conclusion alone does not supply a vertex coloring.

**Conclusion.** If $`\chi(F)>3`$ and (3) holds, a copy in our host would yield the impossible proper three-coloring. This gives the witnesses in Theorem 2. For $`\chi(F)\le 3`$ Section 5 gives the countable condition, and Section 6 decides the finite condition in both cases. This proves Theorem 2.

For exclusion it suffices that some $`U\subseteq F`$ with $`\chi(U)>3`$ have $`Z_1(U,\mathbb Q)\subseteq T_1(F,\mathbb Q)`$ when its vectors are extended by zero on the remaining edges of $`F`$. A copy supplies the weights on all of $`F`$ and the potentials on $`U`$ alone already contradict its chromatic number. Here the filling triangles may use vertices outside $`U`$.

## 8. Cones and the scope of the criterion

For the cone over $`B`$ take the tree of all spokes rooted at the apex. Every non-tree edge of the cone belongs to $`B`$ and its fundamental cycle is the triangle with the apex. Thus (3) holds. The cone is three-colorable precisely when $`B`$ is bipartite, since all base vertices must avoid the apex color.

If $`B`$ is a forest, use a bag for each vertex containing that vertex and its parent when present, after rooting each component. Connect these bags along the forest and connect the component trees arbitrarily. Adding the apex to every bag gives width at most two. An empty base needs only the apex bag. If $`B`$ contains a cycle, keep it and the apex and contract rim edges until the rim is a triangle, giving $`K_4`$. Contraction cannot increase treewidth, since replacing both endpoint names by one in every bag joins their two intersecting subtrees. A graph of width at most two has a vertex of degree at most two whenever nonempty, by the elimination argument in Section 6. Thus $`K_4`$ has width at least three. This proves the cone corollary. Every even rim of length at least four gives an exceptional pair, and every odd rim gives a nonexceptional one.

There is a precise limitation to the integer test. For the particular graph of Section 4, **any** finite ordered graph with labels satisfying (4) occurs as an induced subgraph. To see this, realize the values of $`P`$ along a directed path in the first shift, translating the minimum to zero. Sliding a window along a sufficiently long increasing sequence gives such a path. Use distinct layers of the first complete index in reverse order of the desired vertices. Prescribe exactly the intended earlier neighbors and the labels given by $`P`$. For each adjacent pair of predecessors the triangle condition in this reversed order is exactly the second line of (4), so the prescriptions are legal. Place these vertices of $`H`$ at successively increasing $`J`$ coordinates in the desired original order. The resulting copy in $`D`$ has all required edges. In the second lift realize $`Q`$ by a path in its shift and prescribe the exact earlier neighborhoods in the original order, using the first line of (4). Empty edge sets require no labels. This proves the assertion. For $`|E(F)|<r`$ it is a converse to the necessary condition for occurrence in this host alone.

For example let $`F=C_7^2`$, with vertices $`x_i`$ indexed modulo seven and edges at cyclic distances one and two. Its triangles are the consecutive triples, since their three cyclic gaps must each be in $`\{1,2,5,6\}`$ and sum to seven. Each triangle has a private distance-two edge, so the triangle rank is seven while the cycle dimension is $`14-7+1=8`$. An independent triple would require three gaps of at least three, so three colors cannot cover the seven vertices. The pairs $`\{0,3\},\{1,4\},\{2,5\}`$ and singleton $`\{6\}`$ give four independent classes.

Nevertheless (4) holds. Give $`x_0,\ldots,x_6`$ respective ranks $`0,1,3,5,6,4,2`$. For each triple $`x_i,x_{i+1},x_{i+2}`$ sort its vertices increasingly as $`u,v,w`$ by these ranks. Use the three pairs $`(a,b+1),(a,b),(a+1,b)`$ on $`uv,uw,vw`$ from Section 7, with $`(a,b)`$ in index order given by

```math
(0,-1),\ (1,-2),\ (2,-3),\ (2,-3),\ (1,-3),\ (0,-2),\ (0,-1).
```

The two assignments to each rim edge $`x_ix_{i+1}`$ agree, giving in order

```math
(0,0),\ (1,-1),\ (2,-2),\ (3,-3),\ (2,-3),\ (1,-2),\ (0,-1).
```

All other edges occur just once. Here $`M=0`$ and the signed sum along the rim in index order is $`4-6=-2`$. Thus even one missing cycle dimension can obstruct integration. The construction contains this four-chromatic graph and all finite triangle-free graphs, for which (4) is vacuous. This example establishes occurrence only in this particular construction. The results above concern restricted families in Problem 596.

## Sources

[1] Erdős Problems, Problem 596. <https://www.erdosproblems.com/596>

[2] Paul Erdős, *Some problems on finite and infinite graphs*, 1987, Problem 5. <https://www.renyi.hu/~p_erdos/1987-28.pdf#page=2> and <https://www.renyi.hu/~p_erdos/1987-28.pdf#page=3>

[3] Epoch AI, GPT-6.2 Astra solution of Erdős Problem 595. The selection of rows and extraction of a monochromatic triangle appear at <https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-attempts/b68p-ep-01-hownocyynwpj07cl/Erdos595.erdos_595/Submission/Fusion.lean#L21-L251>. The earlier-neighborhood condition appears at <https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-attempts/b68p-ep-01-hownocyynwpj07cl/Erdos595.erdos_595/Submission/Host.lean#L36-L44>.

[4] toktatop, *A candidate solution to Erdős problem 595*, Sections 7–8. <https://github.com/Toktatop/erdos-595/blob/349a97792b26a78e7a50122398dea03cb79250ec/Paper/Erdos595-toktatop.md#7-a-graph-with-no-four-clique>

[5] Yi Yu, *Erdős Problem 595 — A Necessary Complete Tripartite Subgraph in Any Counterexample*, preprint of 1 December 2026, Theorem 1 and Lemma 2. <https://zenodo.org/records/24732895/files/ext_erdosproblems_595_erdos_595_sc.pdf?download=1#page=1> and <https://zenodo.org/records/24732895/files/ext_erdosproblems_595_erdos_595_sc.pdf?download=1#page=2>

[6] Yi Yu, *Erdős–Hajnal Problem 595 — Common-Apex and Countable-Part Necessary Conditions*, preprint of 3 December 2026, Theorem 1. <https://zenodo.org/records/24765619/files/ext_erdosproblems_595_erdos_595_sc_ext2.pdf?download=1#page=2>

[7] Christian Reiher and Vojtěch Rödl, *The girth Ramsey theorem*. <https://arxiv.org/abs/2308.15589>

[8] Christian Reiher, Vojtěch Rödl and Mathias Schacht, *Unavoidable subgraphs in Ramsey graphs*, Definition 1.1 and Theorems 1.2–1.3. <https://arxiv.org/pdf/2502.09830v2#page=2> and <https://arxiv.org/pdf/2502.09830v2#page=3>

[9] *Erdős–Hajnal’s finite-to-countable edge Ramsey problem*, apex-bipartite case. <https://github.com/1337isnot1337/solved-conjectures/blob/4be7f131d18e05ff8735cf4bfd3c592e3d2a98e4/research/erdos-hajnal-finite-countable-edge-ramsey/APEX-BIPARTITE.md>

[10] *Odd-cycle shift witnesses and the triangle barrier*. <https://github.com/1337isnot1337/solved-conjectures/blob/4be7f131d18e05ff8735cf4bfd3c592e3d2a98e4/research/erdos-596-edge-ramsey/shift-odd-cycle-witnesses.md>
