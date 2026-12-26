# Review of the sharp finite coloring number bound at $`\aleph_{\omega+1}`$

OpenAI Codex and Cinna Davis · 26 December 2026

The section and lemma numbers below refer to <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-finite-coloring-number/PROOF.md>. Write $`\mu=\aleph_\omega`$, $`\tau=\mu^+`$ and $`d=k-1`$. The two problem numbers refer to the same question.

## The original inequalities

P. Erdős and A. Hajnal, *On chromatic number of graphs and set-systems*, Acta Mathematica Academiae Scientiarum Hungaricae **17** (1966), 61–99, <https://doi.org/10.1007/BF02020444>. Their Definition 2.9 on p. 66, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=6>, uses a well-order. In graph terms the inequality at a vertex is strict. An order witnessing coloring number at most $`k`$ allows at most $`k-1`$ earlier neighbors at every vertex. The order can have any ordinal type.

Definitions 8.1–8.2 on p. 78, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=18>, use $`R(a,k,b,\ell)`$. The first parameter is the size of the graph and the third is a strict cutoff on the sizes tested. Thus at $`a=b=\tau`$ the hypothesis runs over **all** vertex sets of size at most $`\mu`$. Each can have its own order. Requiring the same bound for all subgraphs of these sizes is equivalent, since deleting edges preserves a witnessing order.

Problem 10.3 on p. 86, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26>, asks if there is a pair

```math
 3\le\beta\lt\omega,\qquad
 \beta\le\delta\lt 2\beta-2
```

for which $`R(\omega_{\omega+1},\beta,\omega_{\omega+1},\delta)`$ holds. The authors use $`\omega_\xi`$ for the infinite initial ordinals, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=5>. A counterexample for just one $`\beta`$ would leave the other pairs to consider. For each $`\beta`$ Section 6 gives a single graph excluding all the corresponding $`\delta`$.

P. Erdős and A. Hajnal, *Unsolved problems in set theory*, Proceedings of Symposia in Pure Mathematics **13**, part 1 (1971), 17–48, <https://doi.org/10.1090/pspum/013.1/0280381>. On p. 37, <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=21>, the authors attribute the problem behind Symbol VII to R. Rado. Its two left parameters are the two sizes, and its two right parameters are the local and global bounds. On p. 38, <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=22>, Problem 49 assumes GCH and asks for some $`\ell\lt 2k-2`$ with

```math
 (\aleph_{\omega+1},\aleph_{\omega+1})
 \overset{\mathrm{VII}}{\longrightarrow}(k,\ell).
```

The preceding statement considers $`2\le k\lt\omega`$. An edge and isolated vertices take care of $`k=2`$. For each larger finite $`k`$, excluding a $`(2k-3)`$-order excludes every proposed improvement, including any $`\ell\lt k`$. The proof works with GCH or without it. Problems 48 and 50 on the same page concern infinite bounds and an excluded complete bipartite graph, respectively.

## Which bounds were already known?

Erdős and Hajnal’s Theorem 9.1, p. 80, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=20>, is $`R(a,k,\omega,2k-2)`$ for all $`a`$ and $`2\le k\lt\omega`$. Theorem 9.2 on the same page gives sharpness for a countable graph tested on finite subgraphs. See also P. Komjáth, *Two remarks on the coloring number* (1997), p. 301, <https://doi.org/10.1006/jctb.1997.1760>. The order in the last paragraph of Section 6 verifies the upper bound on the constructed graph without an appeal to compactness.

Theorem 10.1, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26>, gives counterexamples at $`\aleph_n`$ for finite $`n`$. Adding isolated vertices to one of these would leave the whole old graph as a forbidden smaller subgraph. Theorem 10.2 on that page concerns an uncountable graph size of cofinality $`\omega`$. Here $`\mathop{\mathrm{cf}}(\mu)=\omega`$, but the graph size is $`\tau`$, which is regular.

In *Unsolved and solved problems in set theory* (1974), <https://users.renyi.hu/~p_erdos/1974-36.pdf#page=11>, Erdős and Hajnal pass from Problem 47 to Problem 54. P. Komjáth, *The Erdős–Hajnal problem list*, Bulletin of Symbolic Logic **31** (2025), 418–461, <https://doi.org/10.1017/bsl.2025.1>, restates Problem 49 with the strict bound $`\ell\lt 2k-2`$. The next two sentences use $`2k-1`$ and describe the examples by an upper inequality. Such an inequality alone cannot show sharpness. In the original 1966 statements the upper bound is $`2k-2`$ and the examples exclude $`2k-3`$. These are the two integers used here.

The finite bound matters. For instance, S. Shelah, *Incompactness in regular cardinals*, Notre Dame Journal of Formal Logic **26** (1985), 195–228, <https://doi.org/10.1305/ndjfl/1093870869>, Theorem 2.6(C), <https://shelah.logic.at/files/95824/161.pdf#page=13>, deals with an infinite parameter. In the proof of the implication from (A) to (C), comparable nodes of a tree are adjacent. Long chains already supply arbitrarily large finite cliques. The proof on p. 208, <https://shelah.logic.at/files/95824/161.pdf#page=14>, uses disjoint final segments and connected components to study the order. A fixed finite local bound here precludes cliques of size $`k+1`$.

## What the product theorem supplies

M. Magidor and S. Shelah, *When does almost free imply free? (For groups, transversals, etc.)*, Journal of the American Mathematical Society **7** (1994), 769–830, <https://doi.org/10.2307/2152733>. The authors specify the ZFC setting of §1 on p. 772, <https://shelah.logic.at/files/95399/204.pdf#page=4>. The set-theoretic input in Section 2 is their Theorem 4 on pp. 773–774, <https://shelah.logic.at/files/95399/204.pdf#page=5> and <https://shelah.logic.at/files/95399/204.pdf#page=6>.

The parameters $`\kappa=\aleph_0`$ and $`\lambda=\aleph_1`$ are regular with $`\kappa\lt\lambda`$. The iterate $`\lambda^{+\kappa}`$ is $`\mu`$, and the next successor is $`\tau`$. The stationary set $`S`$ lies in $`\tau`$ and consists of points of cofinality $`\omega_1`$. The sets $`A_\alpha`$ have order type $`\omega`$ in $`\mu`$. Once a nonstationary $`U\subseteq S`$ is specified, we may choose the cofinite subsets $`B_\alpha`$ and clubs $`D_\alpha\subseteq\alpha`$ simultaneously for $`\alpha\in U`$. Disjointness holds for the **products** $`B_\alpha\times D_\alpha`$. There is no need to separate the first coordinates alone or the second coordinates alone.

The quantifier over $`U`$ is essential. Given $`J\subseteq S\times L`$ of size at most $`\mu`$, its first projection is bounded in $`\tau`$ even when $`|J|=\mu`$. A final segment of $`\tau`$ witnesses nonstationarity. Different $`J`$ may use different clubs and different cofinite subsets. The argument would fail if one required a single such refinement over $`S`$ itself.

Magidor and Shelah’s Corollary 5, p. 774, uses sets of size $`\lambda`$ and presses down one coordinate of a proposed transversal. Their proof of Theorem 1 from Theorem 4, pp. 775–776, <https://shelah.logic.at/files/95399/204.pdf#page=7> and <https://shelah.logic.at/files/95399/204.pdf#page=8>, already combines tagged copies of a family with product coordinates. A transversal is an injective choice function. Section 2 uses countable ladders for one type of label and the product coordinates for the other. Here a choice function must be excluded even when each label may be used a positive finite number of times.

For fixed $`\alpha`$, choices entirely from the ladders would give a constant label on a stationary set of countable limit ordinals. After choosing one product label per $`\alpha`$, the second pressing-down step fixes its club coordinate on a set of size $`\tau`$. At most $`\mu`$ labels are then available. In fact even countable fibers are impossible, since $`\mu\cdot\aleph_0=\mu\lt\tau`$. The two ambient cardinals for pressing down are $`\omega_1`$ and $`\tau`$.

The extra coordinate $`u_\alpha\!\upharpoonright n`$ allows the $`A_\alpha`$ to coincide without creating infinite pairwise intersections between distinct label sets. Its length is part of the coordinate. Including all of $`u_\alpha`$ instead could distinguish $`\tau`$ labels after pressing down and spoil the count. For the use of initial segments in families of countable sets, compare S. Shelah and P. Väisänen, *Almost free groups and Ehrenfeucht–Fraïssé games for successors of singular cardinals* (2002), Definition 2.8, condition (C), p. 152, <https://shelah.logic.at/files/95393/787.pdf#page=6>.

## Ordering the smaller families

Pairwise finite intersections would not suffice to justify the order in Section 3. A countably infinite set can meet each of countably many earlier sets in a different singleton. The role of the disjoint $`R_i`$ is to prevent that accumulation.

When $`e_\alpha(\delta)\in D_\alpha`$, the retained part of $`X_i`$ is cofinite because the enumeration of $`A_\alpha`$ has no repetitions. When $`e_\alpha(\delta)\notin D_\alpha`$, use the club pulled back to $`\omega_1`$. Its unboundedness uses $`\mathop{\mathrm{cf}}(\alpha)\gt\omega`$. The limit of alternating choices from two clubs in $`\alpha`$ must still be below $`\alpha`$. Including zero handles the interval before the first positive club point.

A ladder at a point $`\delta`$ of a gap $`(\eta,\zeta)`$ has only finitely many terms at or below $`\eta`$. Each gap is countable. The order used to trim the remaining ladders has finitely many predecessors at each step, even if the ordinal order in the gap would give some points infinitely many predecessors. Different gaps have disjoint open interiors, and the coordinate $`\alpha`$ separates the ladders used for different $`\alpha`$.

In the directed graph $`i\to j`$ means $`s_i`$ meets $`R_j`$. The number of outgoing edges at $`i`$ is countable, while the number of incoming edges can be large. Taking the least index reaching each vertex along a finite path makes fibers countable and ensures $`b(j)\le b(i)`$ on every edge $`i\to j`$. Consequently a set in an earlier fiber cannot meet the chosen $`R_i`$ of a later fiber. Only the finitely many earlier indices in the same fiber remain to check. This is where the finite intersections proved in Section 2 are needed.

## Transversals and choices with finite fibers

Shelah’s Theorem 3.10, pp. 216–217, <https://shelah.logic.at/files/95824/161.pdf#page=22> and <https://shelah.logic.at/files/95824/161.pdf#page=23>, gives the more general ordering precedent. When the transversal principle for countable sets fails at an uncountable cardinal, the witnessing family can be taken to have a fixed finite number of countably infinite pieces per member. On each smaller subfamily one can order the members so that each has a piece meeting the union of its predecessors in only finitely many points. The strengthening concerning pieces is on p. 217.

Under the assumption that $`\aleph_\omega`$ is a strong limit, Shelah had already obtained the transversal failure at $`\tau`$ in *On successors of singular cardinals* (1979), Conclusion 25(1)(a), pp. 373–374, <https://shelah.logic.at/files/242346/On-Successors-of-Singular-Car_1979_Studies-in-Logic-and-the-Foundations-of-M.pdf#page=17> and <https://shelah.logic.at/files/242346/On-Successors-of-Singular-Car_1979_Studies-in-Logic-and-the-Foundations-of-M.pdf#page=18>. This covers the GCH setting of Problem 49. The argument just above that conclusion uses components of an intersection graph to separate sets. Magidor and Shelah remove the need for a cardinal arithmetic hypothesis.

At $`\tau`$ the unconditional failure of the transversal principle follows from Magidor and Shelah, §1, Corollary 2, <https://shelah.logic.at/files/95399/204.pdf#page=5>. In their notation the second cardinal in $`\mathop{\mathrm{NPT}}(\tau,\aleph_1)`$ is a strict upper bound on member sizes. Komjáth’s 2025 account, <https://doi.org/10.1017/bsl.2025.1>, discusses this failure under Problem 42(C). Sections 2–3 of the proof use the product theorem directly. They require neither the general ordering theorem nor a passage through abelian groups.

**Why the distinction matters.** Even under the smaller-family ordering condition, a family without a transversal can admit a two-to-one choice. To see this, split each $`X_i`$ of Lemma 1 into two infinite sets $`X_i^0,X_i^1`$, and likewise split $`Y_i`$. Take fresh distinct points $`p_i`$ and form two members per index,

```math
 T_{i,r}=(X_i^r\cup\{p_i\})\cup Y_i^r,\qquad r\in\{0,1\}.
```

Every smaller subfamily retains the ordering condition for the indicated two pieces. Order the projected indices by Lemma 1 and place the members for each index consecutively. The two members at the same index share only $`p_i`$. A transversal would have to choose at least one point of $`s_i`$ for each $`i`$, giving a transversal of the original family. Yet choosing $`p_i`$ twice gives fibers of size two. For $`k=3`$ the bound on fiber size deduced from a hypothetical order is exactly two.

**How to use the earlier transversal theorem instead.** There is a second way to obtain the graph from the earlier results. Start with Shelah’s family $`(s_i)_{i\lt\tau}`$ without a transversal, partitioned into $`m`$ countably infinite pieces per member with the ordering property just stated. If the pieces overlap, thin them within each member by cycling through its finitely many pieces and choosing one fresh point at each turn. Replace the member by the union of the disjoint thinned pieces. The ordering property persists under this thinning, and any transversal would still serve for the old family.

Split each piece further into countably many disjoint infinite sets numbered by $`r\lt\omega`$. Use a copy for every $`(i,r)`$, with its $`m`$ types of leaves identified with the $`r`$th sets of the $`m`$ pieces. Here the countable graph with $`m`$ types is exactly the assertion $`\varphi(m,0,k)`$ of Erdős and Hajnal’s Lemma 10.5, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=28>. Order the indices of a smaller subfamily by Shelah’s theorem and process $`r`$ in increasing order within each index. Different copies at the same index share no labels, so the finite exception argument of Section 6 applies to the selected type. The universal upper bound follows from the 1966 Theorem 9.1.

A global $`(2k-3)`$-order would supply a late label from each copy, with each label used at most $`2k-4`$ times. For a fixed $`i`$ these choices form a countably infinite subset $`Z_i\subseteq s_i`$ by disjointness across $`r`$. The graph joining $`i,j`$ when $`Z_i\cap Z_j\ne\varnothing`$ has countable degree, since each of its countably many possible witnesses at $`i`$ is in only finitely many other sets. The vertices at any fixed finite distance from a chosen vertex are countable by induction, so each connected component is countable. In each component list the indices in finite or natural-number order and choose an unused point of each $`Z_i`$. At each step only finitely many points have been used there. Different components use disjoint sets of points. This would be a transversal. In Section 6 a single copy per index suffices because Lemma 1 already excludes every finite-to-one choice.

## Checking the countable graph and the transfer

The original construction is in Erdős and Hajnal, Definition 9.7 and Lemma 9.8, pp. 84–85, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=24> and <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=25>, and Lemma 10.5, pp. 88–90, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=28>, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=29> and <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=30>. Their local bound $`\beta`$ is our $`k`$, and the parameter they set equal to $`\beta-1`$ is our $`d`$. In $`\varphi(2,0,k)`$ the first argument counts types of leaves and the second makes the exception sets finite. The definition on p. 86, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26>, requires that all leaves of one chosen type except for a prescribed finite subset can follow the core, with every other leaf placed first. It also forbids placing all leaves first at the bound $`2k-3`$.

**Layers.** Section 4 takes the last vertex of each individual finite layer in the proposed well-order. The neighbor estimate uses only the current layer, its immediate predecessor and the leaves. It forces a strict decrease at every step. Taking maxima of growing finite prefixes instead could give a constant sequence from some point on. That would yield no contradiction.

**The smallest bound.** When $`d=2`$, the proposed matching distance $`\binom{d}{2}`$ would already occur among the distance edges. Section 4 uses four-cycles instead. In the reversed initial segment, the last $`w`$ of a displayed cycle sees neither of its cycle neighbors earlier. It can see the bridge to the next cycle and its own leaf. In each forward layer after this segment, the vertex held until last is a $`w`$ of the chosen type and its leaf is still absent. Its two cycle neighbors use exactly the allowance of two.

**Long blocks.** When $`d\ge 3`$, the matching distance $`b=\binom{d}{2}`$ exceeds $`d-1`$, even for $`d=3`$. For a block of length $`a\in\{b,2b\}`$, a vertex in position $`j`$ has

```math
 q=\min(d-1,a-1-j),\qquad
 d-1-q\ \text{attached leaves}.
```

The matching and the edges to the next block have disjoint sets of sources within a long block. Exactly one of these two rules gives a natural successor at each vertex. In the second half the matching has also provided an extra predecessor, which compensates for ignoring the edge leaving the layer in the descent argument. In the first block of the first layer the missing incoming edges only improve the upper counts. That layer is never used as the positive layer in the descent.

When the blocks between two marked blocks are read backwards, the first marked block is still unlisted. No edge can cross it. Upon listing the marked block forwards, a vertex there can see at most one natural successor already listed, and none of its leaves. This remains true when the marked block is the first block of a layer. The initial reversed segment absorbs all exceptions since finitely many leaf neighbors occur in finitely many blocks.

**Shared vertices.** Lemma 10.4, pp. 86–88, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26>, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=27> and <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=28>, already identifies leaves of different copies and orders the copies with previously used labels as exceptions. Section 6 uses the order of Section 3 to do this at $`\tau`$. A small set of vertices might meet $`\tau`$ copies at their labels. Only the copies met at a private core can contribute edges. After those copies are selected, every label is placed just once. The order obtained on an enlarged graph restricts to every requested subgraph.

For the converse, moving all labels to the front is justified only in the order restricted to the single copy under consideration and only when every label already precedes its own neighbor there. The resulting choice of a late label is counted in the original global order. Distinct indices using that label yield distinct earlier core neighbors, so a $`(2k-3)`$-order would allow at most $`2k-4`$ uses.

The finite witnesses to the local bound are entirely inside one private core. For a cycle at $`d=2`$ the minimum degree is two. For a long block at $`d\ge 3`$, even an endpoint has $`d-1`$ distance neighbors and its matching partner. Edges to other blocks play no role in this finite lower bound.

## A check of the universal upper bound

Here is a derivation of the upper bound in Theorem 9.1 for comparison with the explicit order in Section 6. It uses the compactness and finite edge counts of Erdős and Hajnal, Lemmas 9.3–9.4, pp. 80–82, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=20>, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=21> and <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=22>.

Suppose every finite induced subgraph has an order with at most $`d=k-1\ge 1`$ earlier neighbors at any vertex. By propositional compactness there is a linear order $`\triangleleft`$ of the whole graph with the same bound. Use variables for pairwise comparisons, impose the linear order axioms and forbid any specified $`d+1`$ neighbors from all preceding a fixed vertex. Each finite collection of constraints has a solution on the finitely many vertices involved. This gives no guarantee of well-ordering.

Direct edges toward the $`\triangleleft`$-earlier endpoint. As in Section 3, group vertices by the least index in an auxiliary well-order from which they can be reached by a finite directed path. The groups are countable, and edges between groups point from later to earlier groups. In one group $`Q`$ let $`a_v`$ be the number of neighbors of $`v`$ in earlier groups. They all precede $`v`$ under $`\triangleleft`$. Put $`t_v=d-a_v`$. Thus at most $`t_v`$ neighbors in $`Q`$ precede $`v`$ in $`\triangleleft`$.

For finite $`F\subseteq Q`$ write $`e(F)`$ for the number of internal edges. Counting each edge at its later endpoint gives

```math
 h(F)=\sum_{v\in F}t_v-e(F)\ge 0.
```

Call $`F`$ closed if every nonempty finite $`Y\subseteq Q\setminus F`$ has a vertex $`v\in Y`$ with at most $`d-1+t_v`$ neighbors in $`F\cup Y`$. If $`Y`$ violates this condition, the number $`e(F,Y)`$ of edges between $`F`$ and $`Y`$ is positive. Otherwise the $`\triangleleft`$-last vertex of $`Y`$ would have at most $`t_v`$ neighbors there. Summing the degrees of vertices in $`Y`$ within $`F\cup Y`$ gives

```math
 2e(Y)+e(F,Y)\ge \sum_{v\in Y}(d+t_v)
 \ge 2\sum_{v\in Y}t_v.
```

Since $`e(F,Y)\gt 0`$, it follows that $`h(F\cup Y)\lt h(F)`$. Enlarging by such witnesses must terminate, so every finite set has a finite closed extension.

The empty set is closed by the last-vertex argument. Exhaust $`Q`$ by increasing finite closed sets, at each step including the first omitted vertex of an enumeration. For consecutive sets $`F\subseteq F'`$ order $`F'\setminus F`$ by repeatedly selecting the last vertex of the remaining finite set using closedness of $`F`$. Each vertex then has at most $`d-1+t_v`$ earlier neighbors within $`Q`$. Concatenating these finite differences and then the groups gives a well-order with at most $`a_v+d-1+t_v=2d-1`$ earlier neighbors at each vertex. Thus the coloring number is at most $`2d=2k-2`$.

## Scope of review

Shelah’s *Notes on partition calculus* discusses Problems 48 and 50 and uses a nonreflecting stationary set under constructibility in Lemma 3.1. See <https://old.renyi.hu/bolyai_archivum/10-3.PDF#page=178> and <https://old.renyi.hu/bolyai_archivum/10-3.PDF#page=185>. We make no priority claim for the conditional direction. The construction here uses the ZFC product theorem. One limit of the citation search is that we could not check the full text of Simões-Pereira’s 1980 article on well-orderings and degenerate graphs, <https://doi.org/10.1007/BF02941418>.

Separate OpenAI Codex readings checked the underlying mathematical arguments and the original statements. The product theorem of Magidor and Shelah is used as a published result. This review does not reprove its set-theoretic machinery. The comparisons identify the roles of earlier results and the deduction needed to obtain the finite bound at $`\aleph_{\omega+1}`$. They do not establish priority. There has been no external refereeing or machine verification of this proof.
