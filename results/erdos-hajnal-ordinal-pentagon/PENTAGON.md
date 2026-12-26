# A relative counterexample to Erdős’s ordinal pentagon problem

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and the results

Put $`\kappa=\omega_1`$, $`\lambda=\kappa^\omega`$ and $`\alpha=\lambda\cdot\kappa=\omega_1^{\omega+1}`$, with ordinal arithmetic. Call a subset of $`\alpha`$ **full** if its inherited order type is $`\alpha`$. For each integer $`\ell\ge 3`$ write

```math
P_\ell\quad\colon\quad \alpha\longrightarrow(\alpha,C_\ell)^2.
```

This says that every simple undirected graph on $`\alpha`$ has a full independent set or a cycle on $`\ell`$ distinct vertices. Chords are allowed. The vertices on the cycle can occur in any order.

Erdős asked whether $`P_5`$ holds, in the last paragraph of Section I of *Problems and Results on Finite and Infinite Graphs* (1975), p. 183, <https://users.renyi.hu/~p_erdos/1975-33.pdf#page=1>. He reports the positive result of Hajnal and Erdős at $`\lambda`$ and restates the question at $`\alpha`$ in *Problems and Results on Finite and Infinite Combinatorial Analysis II*, Section 2, p. 135, <https://users.renyi.hu/~p_erdos/1982-24.pdf#page=5>.

**Theorem 1.** Over any ground model of ZFC, adding uncountably many Cohen reals forces the existence of a graph on $`\alpha`$ with no triangle, no pentagon and no full independent set. The graph admits a countable proper coloring. Adding $`\aleph_1`$ Cohen reals suffices and preserves the cardinal value of the continuum.

Consequently, assuming ZFC is consistent, $`P_5`$ is unprovable even in ZFC + CH. The unqualified truth question remains open. We have neither a ZFC proof of $`\neg P_5`$ nor a consistency proof for $`P_5`$.

**Theorem 2.** In ZFC, if every closed ball of radius three in a graph on $`\alpha`$ has finite chromatic number, then the graph has a full independent set. The number of colors may depend on the center. In particular $`P_\ell`$ holds for every odd $`\ell\ge 7`$.

The even lengths are classical. Larson proved $`\neg P_3`$ in ZFC. Thus, assuming consistency, the exact list of lengths for which ZFC proves $`P_\ell`$ consists of the even lengths at least four and the odd lengths at least seven. The distinction between radii two and three accounts for the boundary at five. Theorem 1 gives a graph in which every ball of radius two is even bipartite. By Theorem 2 some ball of radius three in that graph has infinite chromatic number.

## 2. The ordered set

Use consecutive columns $`D_i`$, $`i\lt\kappa`$. In each column put consecutive levels $`L(i,n)`$ of type $`\kappa^n`$ for the positive integers $`n`$, in increasing order of $`n`$. Thus the vertices are triples $`(i,n,\xi)`$ with $`\xi\lt\kappa^n`$, ordered lexicographically. Write $`i(v),n(v)`$ for the first two coordinates. The first $`h\ge 1`$ levels have sum $`\kappa^h`$, so a column has type $`\lambda`$ and the entire set $`V`$ has type $`\alpha`$. Each level has cardinality $`\aleph_1`$, as does $`V`$.

We shall use the following property of a set $`A\subseteq V`$.

> For every $`h\lt\omega`$, uncountably many $`i\lt\kappa`$ have some $`n\gt h`$ for which $`A\cap L(i,n)`$ is uncountable.

Every full set has this property. Otherwise, from some column $`c`$ onward the part above a fixed $`h`$ is countable in each column, being a countable union of countable sets. Each such column contributes at most $`\kappa^{h+1}`$ in order type, also when $`h=0`$. Hence

```math
\mathop{\mathrm{otp}}(A)\le \lambda\cdot c+\kappa^{h+2}
\lt\lambda\cdot(c+1)\lt\alpha.
```

The converse fails. The first $`\kappa`$ points of every level together have type $`(\kappa\cdot\omega)\cdot\kappa=\kappa^2`$. We will force that **every independent set fails the property above**.

## 3. Permitted edges and finite conditions

Fix any injection $`t\colon V\to\kappa`$. In the graph $`F`$ of permitted edges write $`x\to y`$ if

```math
i(x)\lt i(y)\lt t(x)\lt t(y),\qquad n(x)\gt n(y).
```

The arrow records the earlier endpoint. We measure distances in the undirected graph. For a finite set $`B`$ let $`b`$ be the largest column index or label $`t`$ on $`B`$ and $`h`$ its largest level, taking both bounds to be zero for the empty set. Then

```math
\begin{aligned}
i(y)\gt b &\ \Longrightarrow\ d_F(y,B)\ge 2,
\\ i(x)\gt b,\ n(x)\gt h &\ \Longrightarrow\ d_F(x,B)\ge 3.
\end{aligned}
```

Indeed every neighbor of $`r\in B`$ has column at most $`b`$. Consider a walk $`r,u,v`$. If $`u\to r`$, both $`i(u)`$ and $`t(u)`$ are at most $`b`$, whence $`i(v)\le b`$. If $`r\to u\leftarrow v`$, then $`i(v)\lt i(u)\le b`$. Only $`r\to u\to v`$ remains, and in this case $`n(v)\lt n(r)`$. Distance to the empty set is infinite.

Let $`\mathbb P`$ consist of finite sets $`S_p\subseteq V`$ equipped with a graph $`G_p`$ whose edges belong to $`F`$ and which contains neither $`C_3`$ nor $`C_5`$. Write $`q\le p`$ when $`S_q\supseteq S_p`$ and the graph induced by $`G_q`$ on $`S_p`$ equals $`G_p`$. Thus both edges and nonedges persist. The empty graph on the empty support is the largest condition. There are $`\aleph_1`$ conditions.

**A rule for taking unions.** Suppose $`S_r\cap S_s=B`$ and $`G_s`$ contains an induced copy of $`G_r`$ fixing $`B`$ pointwise. Take the union with no edges between the two differences. The induced graphs on $`B`$ agree, and all edges are permitted where they stand. Fixing $`S_s`$ and mapping $`G_r`$ to its copy gives a homomorphism into $`G_s`$. A triangle or pentagon would map to a closed odd walk of length three or five. Splitting at a repeated vertex and keeping the odd part produces a simple odd cycle of at most that length, impossible in $`G_s`$. The union is a common extension. The copy need only preserve the graph. Its vertices need not have the original labels or levels.

For the countable chain condition, take an uncountable family of supports and thin it to a $`\Delta`$-system, so every two intersect in the same finite root. Over this root there are only countably many finite graph types with each root vertex named. Thin to a single type. Any two remaining conditions are compatible by the union rule.

Here and below the $`\Delta`$-system argument works for indexed families with repetitions. First fix the finite size on an uncountable subfamily. If some point occurs uncountably often, restrict to those indices, remove the point, apply induction on size and restore it to the root. Otherwise choose $`\omega_1`$ pairwise disjoint members recursively. At each stage the used points exclude only countably many indices. The size-zero case is immediate.

The countable chain condition preserves cardinals, in particular $`\omega_1`$. Each vertex occurs densely, since a missing vertex can be added in isolation. The union of the graphs in a generic filter is therefore a spanning graph $`G`$. Every finite collection of its edges occurs together in a condition, so $`G`$ omits both cycles. The levels $`n(v)`$ give a proper coloring.

## 4. An edge in a named set

Suppose $`p`$ forces that $`\dot A`$ is independent in $`G`$ and satisfies the property in Section 2. For each $`r\le p`$ put

```math
W(r)=\{v\in V:\ \exists s\le r\quad s\Vdash v\in\dot A\}.
```

The condition $`r`$ forces $`\dot A\subseteq W(r)`$. Thus $`W(r)`$ already has the property in the ground model. A failure would be witnessed there by a finite level bound, a column cutoff and countable intersections beyond them, which remain witnesses in the extension. We never need to force uncountably many individual membership decisions together.

**Choose the lower level first.** Applied to $`W(p)`$ with $`h=0`$, the property gives an uncountable set of columns $`j`$ and one fixed $`m\ge 1`$ such that $`W(p)\cap L(j,m)`$ is uncountable for each of them. Here we used that there are only countably many choices for $`m`$. For each such $`j`$ and each possible $`y`$ in that intersection choose $`p_{j,y}\le p`$ forcing $`y\in\dot A`$ and including $`y`$ in its support. We may enlarge a support by an isolated vertex after making a decision.

Within each column thin to uncountably many $`y`$ whose supports form a $`\Delta`$-system with root $`B_j`$ and whose graphs have one type over $`B_j`$. Thin the columns so that the $`B_j`$ form a $`\Delta`$-system with root $`B`$. By considering one graph per column, thin once more so that all the retained graphs have the same type over $`B`$. The earlier thinning within each column makes this true of every remaining graph there. We have $`S_p\subseteq B`$.

**Keep an entire copy.** Fix one of these conditions $`q=p_{j_0,y_0}`$, including its whole support. Use the bounds $`b,h`$ of Section 3 for $`B`$ alone. Apply the property of $`W(q)`$ to find $`i\gt b`$ and $`n\gt\max(h,m)`$ for which $`W(q)\cap L(i,n)`$ is uncountable. For each such possible $`x`$ take $`q_x\le q`$ forcing $`x\in\dot A`$ and supporting $`x`$. Thin their supports to an uncountable $`\Delta`$-system with root $`C`$. In particular $`S_q\subseteq C`$.

Make the remaining choices in this order.

1. Choose a retained $`j\gt i`$, different from $`j_0`$, with $`B_j\cap C=B`$. The disjoint differences $`B_j\setminus B`$ meet the finite set $`C`$ for only finitely many indices.
2. Choose $`x`$ with $`t(x)\gt j`$ and $`S_{q_x}`$ disjoint from $`B_j\setminus B`$. This last set misses $`C`$, so only finitely many of the disjoint differences $`S_{q_x}\setminus C`$ hit it. Injectivity of $`t`$ excludes only countably many choices at the label bound.
3. In the retained family for $`j`$, choose $`y`$ with $`t(y)\gt t(x)`$ and $`S_{p_{j,y}}\setminus B_j`$ disjoint from $`S_{q_x}`$. Again a countable initial segment of labels and finitely many intersections are excluded.

Now $`S_{p_{j,y}}\cap S_{q_x}=B`$. Both endpoints lie outside $`B`$, and $`i\lt j\lt t(x)\lt t(y)`$ with $`n\gt m`$ permits $`x\to y`$. The graph of $`p_{j,y}`$ has an induced copy over $`B`$ in $`q_x`$, namely the graph of $`q`$. The union rule applies. Keeping only the induced graph on $`B`$ in place of $`q`$ would give no such copy.

Before we add $`xy`$, any path from $`x`$ to $`y`$ in the union has to visit $`B`$. The distance bounds in the entire graph $`F`$ give a length of at least $`3+2=5`$. If $`B`$ is empty there is no path. Adding $`xy`$ therefore cannot close a cycle of length three or five, and the two old induced graphs are unchanged. This common extension forces adjacent members of $`\dot A`$, a contradiction.

We have proved that in the extension every independent set admits a finite $`h`$ such that, outside countably many columns, it has only countably many points per column above level $`h`$. In particular no independent set is full.

The use of distance from a common part when adding a single edge has a precedent in P. Komjáth and S. Shelah, *Forcing constructions for uncountably chromatic graphs*, Theorem 5, <https://shelah.logic.at/files/95727/303.pdf#page=7> and <https://shelah.logic.at/files/95727/303.pdf#page=8>. Here the two distances differ. Choosing a common lower level before the higher one lets us meet the order-type requirement in a countably colorable graph.

## 5. Which forcing adds the graph?

For an index set $`I`$, Cohen forcing on $`I`$ consists of finite partial functions from $`I\times\omega`$ to $`2`$, ordered by extension. We show that $`\mathbb P`$ is forcing equivalent to this order for $`I=\omega_1`$.

**Countable complete suborders.** For $`U\subseteq V`$ let $`\mathbb P(U)`$ consist of the conditions supported in $`U`$. We use countable $`U`$ with the following property. Whenever a finite graph occurs as a condition with a specified list of its vertices identified with distinct points of $`U`$, it has a copy as a condition entirely in $`U`$ fixing those points.

Any countable subset of $`V`$ can be enlarged to such a $`U`$. For each finite list from the current set and each finite graph with corresponding named vertices, adjoin the vertices of one realization if there is one in $`\mathbb P`$. There are countably many requests. Repeat for $`\omega`$ steps and take the union. Every finite list occurs at a finite step. For the same reason the property is preserved by increasing unions.

For such a $`U`$, compatibility of two conditions in $`\mathbb P(U)`$ is absolute between this order and $`\mathbb P`$ by restriction to the union of the two supports. Given $`r\in\mathbb P`$, take a copy $`q\in\mathbb P(U)`$ of $`r`$ fixing $`B=S_r\cap U`$. Every $`s\le q`$ in $`\mathbb P(U)`$ meets $`S_r`$ in exactly $`B`$ and contains the copy. Thus $`s`$ is compatible with $`r`$ by Section 3. This makes $`q`$ a reduction of $`r`$. In particular every maximal antichain in $`\mathbb P(U)`$ remains maximal in $`\mathbb P`$. The same reasoning works between two such nested suborders.

Build a continuous increasing chain $`(U_\xi)_{\xi\lt\omega_1}`$ of these countable sets covering $`V`$, including the next vertex of a fixed enumeration at each successor step. Arrange that $`U_0`$ and each difference $`U_{\xi+1}\setminus U_\xi`$ contain infinitely many pairwise disjoint permitted pairs. Before closing a set under the requests above, take two fresh columns $`i\lt j`$. Repeatedly choose a fresh point of $`L(i,2)`$ with label above $`j`$ and a fresh point of $`L(j,1)`$ with still larger label. Each level has uncountably many labels. At limits take unions. Put $`\mathbb P_\xi=\mathbb P(U_\xi)`$, and $`\mathbb P_{\omega_1}=\mathbb P`$.

**The quotients.** In a $`\mathbb P_\xi`$-generic extension by $`H`$, the quotient consists of the conditions in $`\mathbb P_{\xi+1}`$ compatible with every member of $`H`$. It is countable. For a condition $`r`$ in the quotient choose one of the fresh pairs in $`U_{\xi+1}\setminus U_\xi`$ missing $`S_r`$. Adjoin it with no edges to $`S_r`$, either including or omitting the edge within the pair. Both choices survive in the quotient. Indeed for each $`s\in H`$ first restrict a common extension of $`r,s`$ to $`S_r\cup S_s`$ and then adjoin the pair with the chosen status. The two choices are incompatible by induced extension. Thus the quotient is atomless. The same splitting proves that $`\mathbb P_0`$ is atomless.

A countable atomless order is Cohen up to forcing equivalence. In its Boolean completion take the countable subalgebra generated by the images of the conditions. It is dense and atomless, since below any nonzero element one can split a condition into two incompatible extensions. Any two countable atomless Boolean algebras are isomorphic by back-and-forth, extending isomorphisms of finite subalgebras by splitting their atoms. Compare with the clopen algebra of Cantor space, in which the basic cylinders are dense.

**Coherence at limits.** Factor each successor over the preceding complete suborder and its quotient, as in C. B. Switzer, *Lecture Notes on Iterated Forcing*, Section 5.3, Lemma 5.26, <https://coreyswitzer.wordpress.com/wp-content/uploads/2021/12/complete-lecture-notes.pdf#page=25>. In the preceding extension choose an isomorphism of the quotient completion with the Cohen completion. Using a name for this isomorphism identifies the two-step completions over the preceding algebra, leaving its elements fixed. A constant Cohen factor can be taken as a product factor, since strengthening the first condition to decide the finite second condition gives a dense set of such pairs.

In detail, use the coordinate $`0`$ for $`\mathbb P_0`$ and the coordinate $`\xi+1`$ for the step from $`\xi`$ to $`\xi+1`$. The isomorphisms of completions just described extend one another. At a limit $`\delta\le\omega_1`$, their union is an isomorphism between dense subalgebras of the two limit completions. Every graph condition at that limit belongs to an earlier stage by finiteness and continuity, and every finite Cohen condition on the accumulated coordinates does too. The isomorphism thus extends uniquely to the completions. At $`\omega_1`$ there are $`\aleph_1`$ coordinates, as required.

For any larger set of coordinates, reserve $`\aleph_1`$ of them for the **last** factor. Force first with the complement, then apply the result over that intermediate model. Cohen forcing has the countable chain condition by thinning finite domains to a $`\Delta`$-system with equal values on the root. Hence the reserved coordinates still have the required cardinality. This proves the existence assertion in Theorem 1 without any assumption about preservation of a particular graph by later forcing.

**The continuum.** Each real in the extension has a name coded by a sequence of countable antichains with their decisions, one antichain deciding each bit. Since $`\mathbb P`$ has size $`\aleph_1`$, the ground-model cardinal bound on the number of codes is

```math
(\aleph_1)^{\aleph_0}\le (2^{\aleph_0})^{\aleph_0}=2^{\aleph_0}.
```

Old reals remain distinct and cardinals are preserved. This proves the last assertion of Theorem 1. For background on Cohen forcing and preservation see A. Karagila, *Forcing & Symmetric Extensions*, Definition 3.1 and Theorem 3.7, <https://karagila.org/files/Forcing-2023.pdf#page=18> and <https://karagila.org/files/Forcing-2023.pdf#page=19>.

By Gödel’s relative consistency theorem for CH, <https://doi.org/10.1073/pnas.24.12.556> and <https://doi.org/10.1073/pnas.25.4.220>, and the forcing theorem, we obtain

```math
\mathop{\mathrm{Con}}(\mathrm{ZFC})
\quad\Longrightarrow\quad
\mathop{\mathrm{Con}}(\mathrm{ZFC}+\mathrm{CH}+\neg P_5).
```

Adding $`\aleph_2`$ Cohen reals instead gives relative consistency of $`\neg P_5`$ with $`\neg\mathrm{CH}`$, since the coordinate reals are distinct. The first implication does not say that CH implies $`\neg P_5`$. Neither argument settles what adding just one Cohen real to an arbitrary ground model suffices to construct.

## 6. From balls of radius three to a full independent set

We give the ordinal argument for Theorem 2. For $`d\ge 1`$ an integer, let $`\mathcal I_d`$ consist of sets $`X\subseteq V`$ such that

```math
\mathop{\mathrm{otp}}(X\cap D_i)\lt\kappa^d
\quad\text{for all sufficiently large }i\lt\kappa.
```

The following column facts underlie the earlier reductions at <https://github.com/1337isnot1337/solved-conjectures/blob/b0153fd31f4220f251c7e4a2810ce648d6a1ba01/research/erdos-hajnal-ordinal-pentagon/REDUCTIONS.md> and the extraction argument at <https://github.com/1337isnot1337/solved-conjectures/blob/b0153fd31f4220f251c7e4a2810ce648d6a1ba01/research/erdos-hajnal-ordinal-pentagon/COLUMNS.md>.

First, in any countable coloring of $`\kappa^d`$ some class has type $`\kappa^d`$. For $`d=1`$ this follows from regularity. For the induction step, split $`\kappa^{d+1}`$ into $`\kappa`$ successive blocks of type $`\kappa^d`$ and use the induction hypothesis in each. A single color works in uncountably many blocks. Consequently each $`\mathcal I_d`$ is closed under countable unions. Take a common bound on the countably many column cutoffs and apply the coloring fact to any putative copy of $`\kappa^d`$ in a later column of the union, coloring points by the first set containing them.

Second, the nonfull sets form exactly $`\bigcup_{d\ge 1}\mathcal I_d`$. Membership in $`\mathcal I_d`$ bounds the contribution of the tail by $`\kappa^{d+1}\lt\lambda`$. Conversely, outside every $`\mathcal I_d`$ one can choose successive columns reaching the exponents $`1,2,3,\ldots`$, then repeat this whole sequence $`\kappa`$ times. At every choice the earlier indices form a countable set, while the eligible columns are unbounded. Each sequence contributes at least $`\lambda`$. This gives full type. Since the ideals increase, a finite union of nonfull sets is nonfull.

Write $`B_a(v)`$ for the closed ball of graph radius $`a`$ and $`N(v)`$ for the open neighborhood. Suppose every $`B_3(v)`$ is finitely colorable and there is no full independent set. Each $`B_3(v)`$ is a finite union of nonfull color classes, so it belongs to some $`\mathcal I_{m(v)}`$.

**There is a single $`d`$ with $`B_2(v)\in\mathcal I_d`$ for every $`v`$.** Otherwise choose $`v_j`$ for $`j\lt\omega`$ successively with $`B_2(v_j)\notin\mathcal I_{d_j}`$, where $`d_j`$ exceeds $`j`$ and all preceding $`m(v_s)`$. Remove from this ball all preceding $`B_3(v_s)`$. The deleted part belongs to $`\mathcal I_{d_j}`$, so some independent color class of the remainder is outside $`\mathcal I_{d_j}`$. The chosen classes are pairwise disjoint with no edges between them, because a neighbor of a point of $`B_2(v_s)`$ belongs to $`B_3(v_s)`$. Their union is outside every $`\mathcal I_d`$ and is independent, a contradiction.

Fix this uniform $`d`$. For each integer $`e\ge d`$ let

```math
J_e=\{i\lt\kappa:\ \mathop{\mathrm{otp}}(N(w)\cap D_i)\ge\kappa^e
\text{ for some vertex }w\}.
```

If some $`J_e`$ is bounded, partition every column beyond it into successive blocks of type $`\kappa^e`$ with index type $`\lambda`$, using $`\kappa^e\cdot\lambda=\lambda`$. Enumerate all these blocks in order type $`\kappa`$, regardless of position. Choose one point per block avoiding all neighbors of earlier choices. The exclusions form a countable union of sets of type less than $`\kappa^e`$, which cannot cover the block. Read in the inherited order, the selected points give type $`\lambda`$ in each of a tail of columns, a contradiction.

Otherwise choose successively later columns with exponents $`e=d,d+1,\ldots`$ repeated in $`\kappa`$ successive groups. For each request choose $`i\in J_e`$ also beyond the cutoffs for every earlier witness ball $`B_2(w)`$ in $`\mathcal I_d`$. This is possible since there are only countably many predecessors. In this column take a witnessing neighborhood and remove all earlier witness balls. The removed part has order type less than $`\kappa^d`$ by the countable coloring fact. An independent color class of what remains has type at least $`\kappa^e`$, by finite colorability of the new neighborhood and the same coloring fact. Remember its center as the next witness. Every earlier selection was in its witness’s neighborhood, so no edge leads back to it. Each group contributes at least $`\lambda`$, giving a full independent set in this case too. This proves the assertion about balls.

## 7. Ordinary cycles

**Odd lengths.** We use the level ordering of P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, *On Cycle-Complete Graph Ramsey Numbers*, proof of Theorem 1, pp. 56–57, <https://users.renyi.hu/~p_erdos/1978-18.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1978-18.pdf#page=5>. Here is the argument for arbitrary cardinality.

Suppose a graph omits $`C_m`$, where $`m=2k+1`$. In a ball of radius $`k`$ choose a shortest-path tree from the center by assigning each noncentral point a parent one step nearer the center. Order the children of every vertex and use lexicographic order on the tree paths to vertices on each fixed sphere. Within each sphere the descendants of a given tree vertex form an interval.

An increasing graph path on $`m-1`$ vertices in one sphere is impossible. Let $`u`$ be the last common ancestor of its first and last vertices. The tree distance between them is $`2a`$ with $`1\le a\le k`$. All vertices of the path descend from $`u`$, and somewhere the path passes between two different children’s subtrees. Take a subpath of length $`m-2a`$ containing that transition. This is possible because $`1\le m-2a\le m-2`$, the latter being the length of the whole path. Its endpoints still lie in different children’s subtrees by the interval property. Their tree path has length $`2a`$ with interior strictly closer to the center. Together the two paths give an ordinary $`C_m`$.

Color a vertex within its sphere by the maximum number of vertices in an increasing path ending there. This number lies between $`1`$ and $`m-2`$ and increases along every edge directed in the sphere order. Distances from the center across any edge differ by at most one, so two palettes according to distance parity suffice for the ball. When $`k\ge 3`$, Section 6 applies. This proves Theorem 2 even when shorter odd cycles occur.

For $`m=5`$ the same argument reaches radius two. In the graph of Theorem 1 the first sphere is independent by triangle exclusion. An edge in the second sphere would give a triangle if the two vertices had the same chosen parent, and a pentagon otherwise. Thus the two distance parities alone color the radius-two ball.

**Even lengths.** Erdős, Hajnal and Milner proved the stronger alternative of a full independent set or $`K_{k,\aleph_0}`$ for limit ordinals. See Erdős (1975), p. 183 above, and R. Laver, *An Order Type Decomposition Theorem*, p. 116, including the extension to scattered limit types in Theorem 4.5, <https://www.cs.umd.edu/~gasarch/TOPICS/ramseydegrees/LaverSca.pdf#page=22>. Alternating between $`k`$ vertices of each part gives $`C_{2k}`$ for every $`k\ge 2`$.

For a direct proof here we use the block argument of <https://github.com/1337isnot1337/solved-conjectures/blob/b0153fd31f4220f251c7e4a2810ce648d6a1ba01/research/erdos-hajnal-ordinal-pentagon/BLOCK-WITNESSES.md>. Partition $`\alpha`$ into consecutive $`\kappa`$-blocks indexed by $`\alpha`$, since $`\kappa\cdot\alpha=\alpha`$. If $`k`$ vertices have uncountably many common neighbors in a block we are done. Otherwise for each block $`i`$ choose a set $`W_i`$ of maximum size with uncountably many common neighbors $`T_i`$ in that block. The empty set is allowed and $`|W_i|\lt k`$. Any vertex outside $`W_i`$ sees only countably many points of $`T_i`$.

Color the vertices with $`k`$ colors so that each color occurs uncountably often in every $`T_i`$, possible since these sets are disjoint. For each $`i`$ choose a color missing on $`W_i`$. By the finite-union fact in Section 6 one color is so chosen on a full set of indices. At each such index request $`\kappa`$ distinct points of this color in $`T_i`$. Enumerate the individual requests in type $`\kappa`$. At each step all earlier choices are outside the current $`W_i`$, so together with their neighbors they exclude only countably many candidates. The resulting independent set has type $`\kappa\cdot\alpha=\alpha`$.

**Triangles.** The ZFC counterexample for length three is J. A. Larson’s *A counter-example in the partition calculus for an uncountable ordinal* (1980), <https://doi.org/10.1007/BF02762052>. Her historical account gives the precise exponent at <https://people.clas.ufl.edu/jal/files/jal30g.pdf#page=150>. The additional exclusion in Theorem 1 is the ordinary pentagon. Its status in ZFC is the remaining question.
