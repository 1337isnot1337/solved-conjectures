# Folded joint-monodromy tests for arbitrary equal-size matching quotient cores

1 January 2027. Research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This extends the uniform-fiber forest and unicyclic reconstruction notes to arbitrary cycle rank under a finite explicit weighted-count budget. It replaces individual cycle traces by logarithmic-order joint fixed-point tests, with deterministic folding to reduce their costs. It is a sufficient structural certificate, not unrestricted Kelly–Ulam. Written self-audit only; no independent review, Lean certification, or priority claim.

## 1. Recognized quotient and arbitrary monodromy tuples

Use the ordinary-deck setting of [ORDINARY-UNIFORM-FIBER-QUOTIENTS.md](ORDINARY-UNIFORM-FIBER-QUOTIENTS.md): a named equitable partition with recovered populations and quotient. Discard saturated cross blocks (empty or full) to form the mixed class graph. Suppose a mixed component consists of a connected core graph $H$ with all core classes of equal size $m\ge2$, every core edge a perfect matching or its bipartite complement, and every core or attached nonroot cell internally clique or independent. Outside the core allow rooted trees of uniform-fiber edges directed away from the core, as in the preceding theorem. This includes arbitrary connected mixed graphs with all cells of equal size (take the whole graph as core); no cycle-rank bound on $H$ is imposed.

On a matching-complement edge, use the unique nonneighbor as the selected matching; when both descriptions apply choose the actual matching. For a fixed named base edge, this sign convention is common to every mate. The selected matchings are bijections between the corresponding fibers. Fix a root class $C_0$, a spanning tree of $H$, and an orientation of the edges outside it. Label the fibers by transporting any root labeling along the spanning tree, so tree matchings become identity. Each of the $s=|E(H)|-|V(H)|+1$ remaining edges gives a permutation $P_i$ of $[m]$.

A class-preserving isomorphism between two graphs with this quotient is equivalent, on the normalized core, to simultaneous conjugacy of the tuple $(P_1,\dots,P_s)$. It must have the same label permutation in every fiber since tree matchings are identity. Conversely a simultaneous conjugacy gives the core isomorphism; attached uniform-fiber trees extend it by pairing fibers of their functions over corresponding parent vertices. All saturated blocks are then respected. This is the classical permutation-voltage description of graph coverings (Gross–Tucker), applied also to complemented matching blocks. If $s=0$ all matching choices already normalize to identity and the forest theorem suffices.

The previous single-cycle local trace inversion determines one permutation up to conjugacy, but it is not enough merely to determine every generator's individual cycle type, or even every product's fixed-point count, for general simultaneous conjugacy.

## 2. Bounded words determine rooted permutation-action signatures

Write words in the $s$ generators and their inverses, with the action convention that letters act in the order written. The generator tuples can be regarded as two actions of the same free group on sets $X,X'$ of size $m$. For a point $a$, its short-word signature is the Boolean vector

$$\sigma(a)=(\mathbf1_{\{a\cdot w=a\}}: |w|\le2m-1).$$

Only finitely many reduced words are needed, and the same coordinate set is used for both actions.

**Rooted signature lemma.** If points $a\in X$ and $a'\in X'$ have equal short-word signatures, their generator-labelled rooted orbits are isomorphic.

Choose for each $v$ in the orbit of $a$ one shortest word $w_v$ with $a\cdot w_v=v$, choosing the empty word for $a$. Its length is at most $m-1$ since shortest paths in the generator graph have no repeated vertices. Send $v$ to $a'\cdot w_v$. If two different $u,v$ have the same image, then $w_u w_v^{-1}$ fixes $a'$ but not $a$, contradicting the signature since its reduced length is at most $2m-2$. The proposed map is injective.

For any generator or inverse $g$, write $u=v\cdot g$. The word $w_v g w_u^{-1}$ fixes $a$ and has length at most $2m-1$. It therefore fixes $a'$, so the proposed map respects the transition $g$. Its image contains $a'$ and is closed under all generator and inverse actions; hence it is the whole orbit of $a'$. This proves rooted isomorphism.

The same argument proves a useful adaptive improvement: if the maximum diameter of the actual generator orbits is $d$, it suffices to consider words of length $2d+1$, without assuming that a candidate has that diameter. For example, if one generator is an $m$-cycle, the action is transitive and $d\le\lfloor m/2\rfloor$. Such a smaller cutoff can be used whenever the hypothesis for the actual action is justified; the unconditional cutoff remains $2m-1$.

If the two actions have the same **multiset** of signatures, their multiset of rooted labelled orbits is therefore the same. This implies isomorphism of their unrooted generator actions: for each unrooted orbit type of size $b$, sum the populations of all rooted signatures belonging to that type and divide by $b$. Orbits of different unrooted types cannot share a signature by the lemma. The resulting multiplicities agree, yielding simultaneous conjugacy. No assignment of individual repeated signatures is necessary.

## 3. Only logarithmically many jointly fixed words are needed

Let

$$t=\lfloor\log_2 m\rfloor+1.$$

For a set of short words $J$, let $f_X(J)$ be the number of points of $X$ fixed by every word of $J$; $f_X(\varnothing)=m$. These are precisely the positive Boolean moments of the signature multiset.

We recall and prove the elementary minimum-volume trade bound. Suppose an integer function $\Delta$ on a $p$-dimensional Boolean cube is nonzero and satisfies

$$\sum_u\Delta(u)\prod_{i\in I}u_i=0\qquad (|I|\le t).$$

Then its positive mass is at least $2^t$. For $t=0$ the total is zero and the nonzero integer function must have positive mass at least one. For $t\ge1$, choose a coordinate on which the support is not constant; such a coordinate must exist since a single nonzero point could not have total zero. Both restrictions to the two values at that coordinate are nonzero. Each satisfies the moment conditions through degree $t-1$: the restriction at one is obtained by multiplying the test monomial by that coordinate, and the restriction at zero by the complementary factor $1-u_i$. Induction gives positive mass at least $2^{t-1}$ in each slice. The slices are disjoint and hence the masses add. If the cube has no such varying coordinate, the nonzero hypothesis was already impossible. This is the classical minimum volume $2^t$ of a nonempty $[t]$-trade, e.g. Ghorbani–Kamali–Khosrovshahi–Krotov, [arXiv:1810.02296v2](https://arxiv.org/abs/1810.02296).

Apply this to the difference of the multiplicity functions of the two signature multisets. If $f_X(J)=f_{X'}(J)$ for every $|J|\le t$, its moments vanish through degree $t$. But its positive mass is at most $m<2^t$, so the difference is zero. Thus:

**Joint fixed-point theorem.** The simultaneous conjugacy type of an $s$-tuple of permutations of $m$ letters is determined by the number of common fixed points of every set of at most $\lfloor\log_2 m\rfloor+1$ words of individual length at most $2m-1$.

This is a finite, explicitly bounded variant of subgroup fixed-point (Burnside mark) data. There is no assumption that the group generated by the tuple is known, abelian, or acts transitively. The trade argument gives logarithmic intersection order independently of the number of word coordinates. It does not bound the number of coordinate sets to query efficiently.

For comparison, single-word counts genuinely lose information. For the group $G=C_2\times C_2$, let $X$ consist of its regular action and two fixed points (six points total); let $Y$ consist of the three coset actions $G/H$ for the three order-two subgroups (two points each). For the identity both have six fixed points, and for any nonidentity element both have two. Yet $X$ has two points fixed by both independent generators, whereas $Y$ has none. Thus their tuples are not simultaneously conjugate. This illustrates the Burnside-mark versus permutation-character distinction, not a counterexample to Kelly–Ulam.

## 4. Ordinary-deck access to joint fixed tests, with folding

Suppose every core class $C$ has an exact indicator represented by rooted profiles whose exponents at the root are positive, of cost $\gamma_C$. Full-walk-class indicators have the explicit expression of degree at most $r$ in the preceding note, and low-cost profile algebra can give other such expressions. These are identities on the full graph, not labels read from a deleted card.

Represent a generator $P_i$ by its fundamental base walk from $C_0$: follow tree edges to the oriented edge's source, traverse that edge, follow tree edges back from its target. Reverse this path for $P_i^{-1}$. Concatenate these fundamental walks for a word and cancel immediate reverse traversals when convenient; the selected bijections cancel exactly on a retraced edge.

For a set $J$ of nonempty words, form a finite rooted graph $F_J$ by taking one closed base-walk pattern per word, gluing their initial and terminal points into one common root. All other occurrences are separate pattern positions initially, each marked by its base class. Each pattern edge requires adjacency or nonadjacency as dictated by the selected matching on that base edge. Repeated images are allowed. For a fixed image of the common root, all other images along every word are forced by the selected matching bijections. The pattern has a solution precisely if all the words fix that root. Thus its total number of class-preserving partial-adjacency homomorphisms equals $f_X(J)$, with no automorphism normalization factor, since the positions and root are specified.

The following reduction can greatly lower a pattern's cost. If two edges at the same pattern vertex lead to positions marked by the same adjacent base class, identify their other endpoints and merge the duplicate edge requirements. Both edges select the same matching relative to that base edge, so any map into any such core must identify the two images. This is valid for incoming edges as well, because the selected matching is bijective and its reverse is the inverse matching. Iterating terminates with a graph locally injective over the base (no duplicate next-class choices). Identifications only merge positions of the same class; no loop can arise since all base edges join distinct classes. Duplicate edge requirements have the same sign and hence are consistent. Every old map factors uniquely through each fold, and every new map composes with the quotient to an old one. Therefore the count is unchanged. A nonroot leaf can also be pruned, repeatedly, since its required image is uniquely specified by its neighbor once the remainder maps. Retain the distinguished root even if it becomes a leaf. These are the standard deterministic folds of Stallings's finite-graph method; only their elementary map-preservation property is used here.

Denote the resulting folded, rooted pattern by $\widehat F_J$, and its label at position $v$ by $C(v)$. If

$$\sum_{v\in V(\widehat F_J)}\gamma_{C(v)}<n,$$

its count is reconstructed from the ordinary deck. To see this, put the exact positive-root indicator expression for class $C(v)$ at each pattern vertex. Expand the attachments of their rooted patterns. Every position now carries a positive walk exponent, with the stated strict total cost. Replace a demanded nonedge by the factor $1-A_{ab}$ and expand these factors by inclusion-exclusion. Because endpoints of every required matching or matching-complement edge are marked by different classes, the nonedge convention is exactly bipartite complementation. All remaining terms are weighted ordinary homomorphism counts, determined by Rutz's [pinned weighted counting lemma, Section 2](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex), including when attached nonroot images coincide. Duplicate positive edge factors may be collapsed by the binary adjacency entries. We use only this lemma, which has no distinct-walk assumption. The resulting rational function is the exact integer fixed-point count since the rooted indicators evaluate to zero or one.

The cost of the unmerged bouquet is an explicit upper bound on the folded cost. If $v_0,\ldots,v_\ell=v_0$ is a based base walk for one word, its contribution beyond the shared root is $\sum_{a=1}^{\ell-1}\gamma_{C(v_a)}$. Define $D$ to be the maximum cost of all noninitial positions of any chosen fundamental generator or inverse walk, counting its return point (so concatenation costs at most the sum of such costs). For all tested sets of words, the unmerged bouquet cost is at most

$$\gamma_{C_0}+t(2m-1)D.$$

The strict bound with this cruder expression is sufficient; using individually folded graphs, shared prefixes, inverse retracing and shorter representative words can be much cheaper. The choice of root and spanning tree is free and can be optimized from the named core graph and known label costs. Computation is finite, not claimed efficient or generally budget-feasible.

## 5. Reconstruction theorem and adaptive certificate

**Theorem.** In the ordinary-deck setting of Section 1, suppose for each arbitrary equal-size matching core, every set $J$ of at most $t=\lfloor\log_2 m\rfloor+1$ reduced generator words of length at most $2m-1$ has a folded representative whose class-indicator cost is strictly less than the graph order. Then the core and all its prescribed attached uniform-fiber trees are ordinary-deck reconstructible up to named-class isomorphism. In particular a graph whose mixed components are all of this type or the previously established forest/unicyclic types is completely reconstructed by its ordinary deck.

Proof: Section 4 reconstructs the common fixed count for every such $J$, Section 3 gives the entire multiset of signatures, Section 2 gives simultaneous conjugacy, and Section 1 extends that isomorphism through the trees and saturated blocks. No labelled surviving card identities, rank assumption, or known group action is used.

For an adaptive variant, the quotient gives a finite list of possible normalized monodromy tuples up to simultaneous conjugacy. For any two inequivalent remaining candidates, Sections 2–3 yield a set $J$ witnessing unequal common fixed counts with the same logarithmic bound. If at least one such witness for that pair has an affordable folded pattern, its ordinary count rules out one of them. It suffices that this can be done for every pair of remaining candidates, even if many joint tests are too costly and the uniform budget theorem fails. This is an exact certificate, not a claim of polynomial time or of uniqueness in all cases. Unaffordable witness patterns remain a genuine obstruction to this approach.

The unicyclic theorem has a different and much cheaper single-mark trace argument, including its automatic moment budget on full walk classes. The general logarithmic folded-word criterion is intended for several independent monodromies and may need extra class-marker budget or an appropriate external reservoir.

## 6. Credits and audit

- Gross–Tucker, [Generating all graph coverings by permutation voltage assignments, 1977](https://doi.org/10.1016/0012-365X(77)90131-5), establishes the classical permutation-voltage covering formulation; its primary text/abstract was checked. The lift theory and earlier repository size-two signed-cycle methods are credited in the uniform-fiber notes.
- Stallings, [Topology of finite graphs, 1983](https://www2.math.ou.edu/~nbrady/teaching/s11-5863/stallings.pdf), is prior art for graph immersion folding. The deterministic fold and pruning are given directly for the present signed matching labels; no novelty claim for subgroup core graphs or folding.
- Burnside marks characterize finite permutation sets via all subgroup fixed counts; see [GAP manual, Tables of Marks](https://docs.gap-system.org/doc/ref/chap70_mj.html). The finite signature proof gives an explicit short-word restriction without presupposing a known finite group. The logarithmic intersection limit is the elementary classical trade bound, not a new minimum-volume theorem; Ghorbani–Kamali–Khosrovshahi–Krotov primary preprint as cited above.
- The extra synthesis here is the ordinary vertex-deck realization of folded joint word tests under a strict positive-exponent budget, and the explicit arbitrary-cycle-rank core reconstruction certificate. Targeted primary searches for graph lift monodromy, fixed-set marks, Boolean trades, Stallings folds, and ordinary graph reconstruction located these established components but no verified identical combined statement. This is a bounded search, not evidence of priority.
- Audit: the root action convention fixes orientation in the stabilizer tests; equal signatures identify rooted actions by actual transition maps. Both slices of a nonzero trade are nonzero and inherit degree-$t-1$ moments; the mass bound uses integer multiplicities and strict $m<2^t$. Folded maps preserve common fixed counts, and no loop, inconsistent sign, or injectivity assumption is introduced. Every reconstructed weighted pattern has all positive exponents and total strictly less than $n$. The quotient and indicators are recognized from ordinary-deck data as hypotheses; we do not infer a colored vertex-deleted deck. The illustrative equal-character actions do not claim equal ordinary graph decks. General Kelly–Ulam remains unresolved.


## 7. Sharper cost using conditional class palettes

When the reconstructed equitable partition is the actual full-walk-class partition, one can improve the folded pattern cost further without changing the fixed-point invariant. Let $\widehat F_J$ have its prescribed base labels and specified (edge or nonedge) matching requirements. Order its positions with the root first and each subsequent position having at least one earlier adjacent pattern position (possible since the folded pattern is connected).

For a current position $v$ with intended class $D$, define a candidate palette $\mathcal A_v$ of full classes as follows. For each earlier pattern neighbor of intended class $C$:
- if the required pair is an edge, retain only classes $E$ with $b_{CE}>0$;
- if the required pair is a nonedge, retain only classes $E$ with $b_{CE}<m_E$.

Intersect these requirements over all earlier pattern neighbors. The root's palette is all $r$ walk classes. The actual prescribed class is in each palette by the mixed-block hypotheses. These are safe support restrictions: once the earlier position's class $C$ is correct, equitability says that the edge/nonedge constraint cannot have an endpoint in a discarded class. In the nonedge case this includes the possible repeated image when $C=E$; $b_{CC}\le m_C-1$ so that class is not wrongly excluded.

Instead of the global indicator of $D$, use the **conditional positive-root polynomial**

$$p_{D,\mathcal A_v}(x)=\frac{x}{\xi_D}\prod_{\substack{E\in\mathcal A_v\\E\ne D}}\frac{x-\xi_E}{\xi_D-\xi_E}.$$

It has cost $|\mathcal A_v|$, is exactly one on $D$, and zero on every other feasible class. It may have arbitrary values on infeasible classes. This does not affect the pattern count: for any map satisfying all the required edge/nonedge constraints, the first position whose image has the wrong class makes its own conditional factor zero. All prior positions were in their intended classes, so the image class of this first wrong position necessarily lies in its candidate palette. If no image has the wrong class, all factors equal one. Hence the full product with the edge/nonedge constraints is exactly the true class-decorated indicator. Expanding the rational polynomials into positive powers and the nonedge factors by inclusion-exclusion makes the count reconstructible under the improved strict budget

$$r+\sum_{v\ne\mathrm{root}}|\mathcal A_v|<n.$$

All choices are based on the known named quotient and pattern, not the unknown embedding. One can choose different valid orderings to lower the cost, and also use a cheaper globally valid indicator at a position when available. For example, with only matching mixed blocks, no saturated joins and independent core classes, a neighbor-step conditional palette has size at most the number of classes adjacent to the earlier label in the mixed graph, rather than the total class count. For complemented matching steps use the nonneighbor palette, which can be larger. For a vertex with several earlier constraints, their intersection can be much smaller still. The logarithmic joint-fixed-point theorem and orbit assembly are unchanged; this conditional cost is an alternative sufficient bound, not a general guarantee that every marked pattern fits.
