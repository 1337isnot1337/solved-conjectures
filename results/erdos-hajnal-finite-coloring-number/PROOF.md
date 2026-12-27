# The sharp finite coloring number bound at $`\aleph_{\omega+1}`$

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The two formulations

Suppose a graph has $`\aleph_{\omega+1}`$ vertices and every subgraph on at most $`\aleph_\omega`$ vertices has coloring number at most $`k`$, where $`k\ge 3`$ is finite. Can one bound the coloring number of the whole graph strictly below $`2k-2`$? **No.** For each such $`k`$ the bound $`2k-2`$ is attained.

Work in ZFC. Identify cardinals with initial ordinals and put $`\mu=\aleph_\omega`$ and $`\tau=\mu^+=\aleph_{\omega+1}`$. Graphs are simple and undirected. A $`q`$-order is a well-order of the vertices in which each vertex has strictly fewer than $`q`$ earlier neighbors. The coloring number $`\mathop{\mathrm{Col}}(G)`$ is the least cardinal $`q`$ for which such an order exists. Restriction to any subgraph preserves the bound.

**Theorem.** For each integer $`k\ge 2`$ there is a graph $`G`$ on $`\tau`$ vertices with

```math
\mathop{\mathrm{Col}}(G)=2k-2,\qquad
\mathop{\mathrm{Col}}(H)\le k\quad
\text{for every }H\subseteq G\text{ with }|V(H)|\lt\tau.
```

Some finite induced subgraph of $`G`$ has coloring number $`k`$.

The upper bound $`2k-2`$ for all graphs satisfying the local hypothesis already follows from the finite subgraphs by P. Erdős and A. Hajnal, *On chromatic number of graphs and set-systems* (1966), Theorem 9.1, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=20>. We give an explicit order attaining this bound for our example. For $`k=2`$ take a single edge and $`\tau`$ isolated vertices. Henceforth $`k\ge 3`$.

In Definitions 8.1–8.2, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=18>, $`R(a,k,b,\ell)`$ means that every graph on $`a`$ vertices whose induced subgraphs on fewer than $`b`$ vertices have coloring number at most $`k`$ has coloring number at most $`\ell`$. Problem 10.3, p. 86, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26>, asks whether $`R(\omega_{\omega+1},\beta,\omega_{\omega+1},\delta)`$ holds for some $`3\le\beta\lt\omega`$ and $`\beta\le\delta\lt 2\beta-2`$. Taking $`k=\beta`$ rules out every pair.

In *Unsolved problems in set theory* (1971), pp. 37–38, <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=21> and <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=22>, Erdős and Hajnal credit R. Rado with the underlying problem. Their Symbol VII writes the same implication as $`(a,b)\overset{\mathrm{VII}}{\longrightarrow}(k,\ell)`$. Problem 49 assumes the generalized continuum hypothesis and asks, with $`a=b=\tau`$, whether the implication holds for some $`\ell\lt 2k-2`$. The theorem excludes every such $`\ell`$ throughout the preceding range $`2\le k\lt\omega`$, with no additional hypothesis.

The construction uses countable graphs with two types of leaves. In a small subgraph we can order the copies so that at each copy almost all leaves of one type can be placed after its core vertices. In a global $`(2k-3)`$-order every copy would have to supply at least one leaf later than its neighbor. Each vertex could serve this purpose in only finitely many copies. We first construct the sets of leaves that make these two requirements incompatible.

## 2. Two countable sets at each index

**Lemma 1.** There are a set $`I`$ of size $`\tau`$ and, for each $`i\in I`$, two disjoint countably infinite sets $`X_i,Y_i`$ such that, writing $`s_i=X_i\cup Y_i`$, the following hold.

1. There is no finite-to-one function $`f`$ on $`I`$ with $`f(i)\in s_i`$ for all $`i`$.
2. Every $`J\subseteq I`$ of size less than $`\tau`$ admits a well-order $`\prec`$ such that for each $`i\in J`$ one of $`X_i,Y_i`$ meets $`\bigcup_{j\prec i}s_j`$ in only finitely many points.

We use the following theorem of M. Magidor and S. Shelah, *When does almost free imply free? (For groups, transversals, etc.)* (1994), §1, Theorem 4, pp. 773–774, <https://shelah.logic.at/files/95399/204.pdf#page=5> and <https://shelah.logic.at/files/95399/204.pdf#page=6>. A club in a limit ordinal is an unbounded set closed under taking limit points below that ordinal. A stationary subset of an uncountable regular cardinal meets every club.

**Magidor–Shelah.** Let $`\kappa\lt\lambda`$ be infinite regular cardinals. Write $`\rho=\lambda^{+\kappa}`$ for the result of iterating cardinal successor $`\kappa`$ times, taking suprema at limits. There exist a stationary set $`S\subseteq\rho^+`$ of ordinals of cofinality $`\lambda`$ and sets $`A_\alpha\subseteq\rho`$ of order type $`\kappa`$ for $`\alpha\in S`$ with the following property. For every $`U\subseteq S`$ nonstationary in $`\rho^+`$ one can choose, for $`\alpha\in U`$, clubs $`D_\alpha\subseteq\alpha`$ and sets $`B_\alpha\subseteq A_\alpha`$ with $`|A_\alpha\setminus B_\alpha|\lt\kappa`$ such that the products $`B_\alpha\times D_\alpha`$ are pairwise disjoint.

Use $`\kappa=\aleph_0`$ and $`\lambda=\aleph_1`$. Then $`\rho=\sup_{n\lt\omega}\aleph_{1+n}=\mu`$ and $`\rho^+=\tau`$. In particular the $`B_\alpha`$ are cofinite in the corresponding $`A_\alpha`$. We need the conclusion only for bounded $`U`$.

**Construction of the sets.** For each $`\alpha\in S`$ fix a strictly increasing continuous cofinal map $`e_\alpha:\omega_1\to\alpha`$ and enumerate $`A_\alpha`$ increasingly as $`(a_\alpha(n))_{n\lt\omega}`$. Choose distinct sequences $`u_\alpha:\omega\to\mu`$. Indeed a list $`(v_\xi)_{\xi\lt\mu}`$ misses a sequence whose $`n`$th entry avoids all $`v_\xi(n)`$ for $`\xi\lt\aleph_n`$. Thus there are at least $`\mu^+`$ sequences.

Let $`L`$ be the club of nonzero limit ordinals below $`\omega_1`$. For each $`\delta\in L`$ choose a strictly increasing sequence cofinal in $`\delta`$ of length $`\omega`$, with range $`C_\delta`$. Set $`I=S\times L`$, which has size $`\tau`$ since $`S`$ is unbounded in the regular cardinal $`\tau`$. For $`i=(\alpha,\delta)`$ put

```math
\begin{aligned}
 X_i&=\{(0,e_\alpha(\delta),a_\alpha(n),u_\alpha\!\upharpoonright n):n\lt\omega\},
 \\ Y_i&=\{(1,\alpha,\xi):\xi\in C_\delta\}.
\end{aligned}
```

The first coordinates separate the two types. Distinct $`s_i`$ have finite intersection. For fixed $`\alpha`$, different $`\delta`$ give disjoint $`X_i`$ by injectivity of $`e_\alpha`$. Two ladders $`C_\delta,C_{\delta'}`$ with $`\delta\lt\delta'`$ meet only in the finitely many terms of the second below $`\delta`$. For different $`\alpha`$ the $`Y_i`$ are disjoint. Equality of two labels in the $`X_i`$ forces equal lengths of the indicated initial segments, and distinct sequences agree on initial segments of only finitely many lengths. For a related initial-segment condition on families of countable sets, see S. Shelah and P. Väisänen, Definition 2.8(C), <https://shelah.logic.at/files/95393/787.pdf#page=6>.

**No finite-to-one choice.** Suppose $`f`$ were such a choice. We use Fodor’s pressing-down lemma, which says that a function taking values strictly below its arguments on a stationary subset of a regular uncountable cardinal is constant on a stationary subset.

Fix $`\alpha\in S`$. If $`f(\alpha,\delta)`$ always belonged to $`Y_{(\alpha,\delta)}`$, its last coordinate would be strictly below $`\delta`$ on $`L`$. Pressing down in $`\omega_1`$ would make the whole label constant on a stationary set. Thus for each $`\alpha`$ choose $`\delta_\alpha\in L`$ with $`f(\alpha,\delta_\alpha)\in X_{(\alpha,\delta_\alpha)}`$.

Now press down $`\alpha\mapsto e_\alpha(\delta_\alpha)\lt\alpha`$ on $`S`$ in $`\tau`$. On a stationary subset of size $`\tau`$ the second coordinate is fixed. The first coordinate is zero. The last two coordinates together have at most $`\mu`$ possible values, since there are only $`\mu`$ finite sequences from $`\mu`$. Finite fibers could cover at most $`\mu`$ indices. This contradiction proves part 1.

The use of products and pressing down follows Magidor and Shelah’s Corollary 5, p. 774. There the sets have size $`\lambda`$. Here the ladder at $`\delta`$ lets us use countable sets and press down twice. For the general precedent for part 2 with finitely many pieces, see S. Shelah, *Incompactness in regular cardinals* (1985), Theorem 3.10, <https://shelah.logic.at/files/95824/161.pdf#page=22> and <https://shelah.logic.at/files/95824/161.pdf#page=23>. We prove part 2 directly for these two pieces.

## 3. Ordering any smaller family

Fix $`J\subseteq I`$ of size less than $`\tau`$. Its projection $`U`$ onto $`S`$ is bounded in $`\tau`$ by regularity, hence nonstationary. Choose $`B_\alpha,D_\alpha`$ for this $`U`$ as in Section 2. We will find pairwise disjoint sets $`R_i`$ for $`i\in J`$, each cofinite in one of $`X_i,Y_i`$.

**When $`e_\alpha(\delta)\in D_\alpha`$.** For $`i=(\alpha,\delta)`$ keep in $`R_i`$ just the members of $`X_i`$ with $`a_\alpha(n)\in B_\alpha`$. Only finitely many labels are lost. Equal retained labels at two different $`\alpha`$ would give a common pair $`(a_\alpha(n),e_\alpha(\delta))`$ in two disjoint products. At the same $`\alpha`$, equality forces the same $`\delta`$.

**When $`e_\alpha(\delta)\notin D_\alpha`$.** For each $`\alpha\in U`$ the set

```math
 E_\alpha=\{0\}\cup e_\alpha^{-1}[D_\alpha]
```

is club in $`\omega_1`$. Closedness follows by continuity. The range of $`e_\alpha`$ and $`D_\alpha`$ are clubs in $`\alpha`$ with unbounded intersection. Indeed, above any starting point one can alternate increasing choices from the two clubs for $`\omega`$ steps. Their common limit lies below $`\alpha`$ since $`\mathop{\mathrm{cf}}(\alpha)=\omega_1`$, and belongs to both clubs.

Here $`\delta\notin E_\alpha`$. The supremum of $`E_\alpha\cap\delta`$ belongs to $`E_\alpha`$ and is strictly below $`\delta`$. Thus $`\delta`$ lies strictly between consecutive points $`\eta,\zeta`$ of $`E_\alpha`$. Restrict $`C_\delta`$ to $`(\eta,\zeta)`$. All but finitely many terms remain. For this $`\alpha`$ and this interval, enumerate the relevant $`\delta`$ in finite or natural-number order, which is possible since $`\zeta\lt\omega_1`$. From each restricted ladder delete its intersections with the earlier ladders in this enumeration. Only finitely many further terms are lost, by pairwise finite intersection and the finite number of predecessors. Use the surviving $`\xi`$ to form $`R_i`$ from the labels $`(1,\alpha,\xi)`$ of $`Y_i`$. Distinct intervals are disjoint, different $`\alpha`$ have different tags, and these labels are disjoint from all labels of the first type.

**From the disjoint sets to an order.** Draw a directed edge $`i\to j`$ on $`J`$ whenever $`s_i\cap R_j\ne\varnothing`$. Each index has at most countably many outgoing neighbors because the $`R_j`$ are disjoint and $`s_i`$ is countable. Hence only countably many indices are reachable from any one index by finite directed paths.

Fix an auxiliary well-order of $`J`$. Let $`b(j)`$ be the least index in this order from which $`j`$ is reachable, allowing a path of length zero. Each fiber of $`b`$ is countable. An edge $`i\to j`$ implies $`b(j)\le b(i)`$ in the auxiliary order, by extending a path to $`i`$.

Order the fibers by increasing value of $`b`$, and within each fiber use a finite or natural-number order. No $`s_j`$ from an earlier fiber meets $`R_i`$, since that would give an edge $`j\to i`$. Within its own fiber $`i`$ has only finitely many predecessors, and each of their sets meets $`s_i`$ in finitely many points. Thus $`R_i`$ meets the entire preceding union in a finite set. The same holds for the part in which $`R_i`$ is cofinite. This proves Lemma 1.

## 4. A countable graph with two types of leaves

Set $`d=k-1`$. We give the two-type case of the construction of Erdős and Hajnal, with the counts needed for an explicit upper bound. See Definition 9.7 and Lemma 9.8, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=24> and <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=25>, and property $`\varphi(2,0,k)`$ in Lemmas 10.4–10.5, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26> and <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=28>.

**Lemma 2.** There is a countable graph $`P`$ with vertex set $`B\sqcup A_1\sqcup A_2`$. The core $`B`$ and both leaf sets are countably infinite. Each $`A_t`$ consists of leaves with their unique neighbors in $`B`$. Write $`A=A_1\cup A_2`$.

1. For $`t\in\{1,2\}`$ and any finite $`F\subseteq A_t`$ there is a $`(d+1)`$-order putting $`(A\setminus A_t)\cup F`$ before $`B`$ and $`B`$ before $`A_t\setminus F`$.
2. There is no $`(2d-1)`$-order with all of $`A`$ before $`B`$.
3. There is a $`2d`$-order with all of $`A`$ before $`B`$.
4. Some nonempty finite subset of $`B`$ induces a graph of minimum degree at least $`d`$.

The orders within the early and late groups of leaves in part 1 are arbitrary well-orders. The same freedom holds for the leaves in part 3.

**The obstruction in part 2.** In both constructions the core consists of consecutive nonempty finite layers $`V_0,V_1,\ldots`$. We arrange that for $`n\ge 1`$, every vertex in $`V_n`$ has at least $`2d-1`$ neighbors in

```math
 A\cup V_{n-1}\cup V_n.
```

Suppose all leaves precede the core in a $`(2d-1)`$-order. Let $`z_n`$ be the last vertex of $`V_n`$ in that order. If $`z_{n-1}`$ precedes $`z_n`$, all the indicated neighbors of $`z_n`$ are earlier. Thus $`z_n`$ must precede $`z_{n-1}`$ for every $`n\ge 1`$. This infinite descent contradicts well-ordering.

**Cycles for $`d=2`$.** Make $`V_n`$ a four-cycle in cyclic order $`v_n,w_{n,1},w_{n,2},w_{n,3}`$. Join $`w_{n,3}`$ to $`v_{n+1}`$. Attach one fresh leaf to each $`w`$, of type 1 at $`w_{n,1}`$ and type 2 at the other two. These are all the edges. Each vertex in a positive layer has its two cycle neighbors and either a leaf or a neighbor in the preceding layer. This gives part 2. With all leaves first, list the layers in increasing order and each cycle in the displayed order. There are at most three earlier neighbors per vertex, as required in part 3. One cycle gives part 4.

For part 1, put the early leaves first. Choose a finite initial segment of whole layers containing the neighbors of every leaf in $`F`$. List this segment in reverse of the displayed core order. Each $`v`$ has at most two earlier neighbors and each $`w`$ has at most one earlier core neighbor and its leaf.

Process the remaining layers in increasing order. In layer $`n`$ temporarily omit $`w_{n,t}`$ from the cycle. List the resulting path starting at $`v_n`$ in order of increasing distance from $`v_n`$, then put $`w_{n,t}`$ last in its layer. The only possible earlier neighbor of $`v_n`$ is in the preceding layer. Other path vertices have one earlier path neighbor and at most one early leaf. The last vertex has two earlier cycle neighbors and its leaf is delayed. Append all delayed leaves. Each has just one neighbor, giving part 1.

## 5. The blocks for larger bounds

Suppose $`d\ge 3`$ and put $`b=\binom{d}{2}`$, so $`b\gt d-1`$. Each layer, in order, has two short blocks of length $`b`$ and a long block of length $`2b`$. Number the positions within each block from zero. The natural core order reads layers, blocks and positions in increasing order.

**Edges.** Join two distinct vertices in the same block if their positions differ by at most $`d-1`$. In a long block also match position $`j`$ to $`j+b`$ for $`0\le j\lt b`$. The matching edges are new since $`b\gt d-1`$.

Between each pair of consecutive blocks, including those on opposite sides of a layer boundary, give each of the last $`b`$ vertices of the earlier block one edge to the later block. In increasing order of source position, assign $`d-1-j`$ of these vertices to position $`j`$ for $`j=0,\ldots,d-2`$. This uses each source once since

```math
 \sum_{j=0}^{d-2}(d-1-j)=b.
```

For a core vertex let $`q`$ count its later neighbors from the within-block distance rule alone. Attach $`d-1-q`$ fresh leaves to that vertex. Use type 1 in the first short block of each layer and type 2 in the second short block and the long block. The last vertex of each short block has $`d-1`$ leaves, so each type occurs infinitely often. This completes the graph.

**Counts in the natural order.** At position $`j`$ the distance rule contributes $`\min(j,d-1)`$ earlier core neighbors. The preceding block supplies the deficit up to $`d-1`$, except that the very first block has no preceding block. The matching contributes one more earlier neighbor precisely in the second half of a long block.

Each vertex has exactly one later core neighbor in addition to the $`q`$ counted above. In the first half of a long block this is its matching partner. Everywhere else it is the neighbor in the next block. Hence at every vertex

```math
 \#\{\text{later core neighbors}\}+\#\{\text{attached leaves}\}
 = (q+1)+(d-1-q)=d.
```

With all leaves first and the core in natural order there are at most $`d+(d-1)=2d-1`$ earlier neighbors at any core vertex. This proves part 3 of Lemma 2.

In a positive layer, any vertex of a short block or of the first half of a long block has $`d-1`$ earlier core neighbors, all in the same or preceding layer. Its $`d`$ later core neighbors and leaves counted together are all in its own layer or among the leaves. A vertex in the second half of a long block has $`d`$ earlier core neighbors. Discounting its edge to the next layer leaves $`d-1`$ later core neighbors and leaves combined. Thus the count for the descent in Section 4 is at least $`2d-1`$ in every case. This proves part 2.

Within a single long block every vertex has at least $`d-1`$ distance neighbors and its distinct matching partner. This proves part 4.

**Delaying one type of leaf.** Fix $`t,F`$ as in part 1. In every layer mark the $`t`$th short block. Start at a marked block beyond all neighbors of the leaves in $`F`$ and call it $`P_0`$. Write $`P_1,P_2,\ldots`$ for the successive marked blocks after it. No leaf attached to any $`P_i`$ is early.

Place the early leaves, then the finite core segment strictly before $`P_0`$ in reverse natural order. At stage $`i=0,1,\ldots`$ do the following.

1. List all vertices strictly between the blocks $`P_i`$ and $`P_{i+1}`$ in reverse natural order, reversing both the block order and the order inside each block.
2. List $`P_i`$ in forward order.

Finally place the delayed leaves. All reversed segments are finite, and every core vertex is listed once, so this is a well-order.

In the initial reversed segment every earlier core neighbor is a natural successor. The same is true in each intervening segment in step 1. At that stage the previously completed part of the core lies strictly before $`P_i`$, and no edge jumps over the still unlisted block $`P_i`$. The displayed identity bounds the earlier count, including early leaves, by $`d`$.

In step 2 a vertex has at most $`d-1`$ natural predecessors as neighbors. Its only possible earlier neighbor among natural successors is the one in the next block. There is no early leaf at this vertex. Thus the count is again at most $`d`$. The leaves have degree one, proving part 1 and completing Lemma 2.

## 6. Identifying equal labels

As in the construction in Erdős and Hajnal’s Lemma 10.4, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=27> and <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=28>, we let copies overlap at leaves. Use one copy of $`P`$ for every $`i\in I`$. Its core $`B_i`$ is private, disjoint from all other cores and from all labels. Identify the two leaf sets bijectively with $`X_i`$ and $`Y_i`$, respectively. Equal labels in different copies are a single vertex of $`G`$. Add just the edges of the copies.

Each label is a leaf **within each copy containing it**. It can have many neighbors in $`G`$, one in each of those private cores. There are no edges between labels or between different cores. The $`\tau`$ nonempty private cores give at least $`\tau`$ vertices, and the union of $`\tau`$ countable copies gives at most $`\tau`$.

**Small subgraphs.** Let $`W\subseteq V(G)`$ have size less than $`\tau`$ and set

```math
 J=\{i\in I:W\cap B_i\ne\varnothing\}.
```

Then $`|J|\le |W|\lt\tau`$. Enlarge $`W`$ to include all vertices of the copies indexed by $`J`$. The induced graph on the enlarged set consists of those copies and isolated labels from $`W\setminus\bigcup_{i\in J}s_i`$, since no further core has been added.

Process $`J`$ in the order from Lemma 1. At index $`i`$ choose a part meeting the preceding union in a finite set $`F`$. Exactly the labels in $`F`$ from this part have already been placed. Put all unplaced labels of the other part next, then $`B_i`$ in the order from Lemma 2(1), then all still unplaced labels of the chosen part. Append the isolated labels after all stages.

When a label is first placed it has no neighbor in an earlier core, since processing that core would already have placed the label. It has at most one earlier neighbor in the current core. At a core vertex all incident edges belong to its own copy, and the leaves preceding the core are precisely those required by Lemma 2(1). The concatenation is therefore a $`(d+1)`$-order. Restricting to $`W`$ gives the local bound $`k`$ and also works after any edge deletions.

By Lemma 2(4) a finite induced subgraph inside a single core has minimum degree at least $`d`$. Its last vertex in any order has at least $`d`$ earlier neighbors. Together with the local bound this gives coloring number exactly $`k`$.

**The whole graph.** If a $`(2d-1)`$-order existed, each copy would have some label later than its unique neighbor in that copy. Indeed, otherwise restrict the order to that copy and move all its labels to the front, keeping the core order. Each incident label already preceded its neighbor, so earlier counts at core vertices stay unchanged, and the labels now have no earlier neighbors. This contradicts Lemma 2(2).

Choose one such late label $`f(i)\in s_i`$ per copy. Every index choosing a given label contributes a distinct earlier neighbor of that label, in its own private core. Thus each fiber has size at most $`2d-2`$, contradicting Lemma 1(1).

Finally well-order all labels first, then concatenate the core orders from Lemma 2(3) in any well-order of $`I`$. Each core vertex has exactly the earlier neighbors it has in its own copy with all leaves first. This is a $`2d`$-order. We have proved $`\mathop{\mathrm{Col}}(G)=2d=2k-2`$.
