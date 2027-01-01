# First-chord-arrival reconstruction without weighted markers

1 January 2027. Research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This gives a no-marker-budget structural reconstruction criterion for arbitrary cycle rank, including certain noncactus equal-size matching cores. It also gives a different no-budget algorithm for disjoint-support permutations on bouquets of cycles. The key input is the classical actual-omission diagonal resolvent; no new novelty claim for that input. Not a resolution of general Kelly–Ulam; direct written self-audit only, no independent review or formal verification.

## 1. Input and local word expansion

Assume the ordinary deck determines an intrinsic named equitable quotient $B$ and the class label at every omission, as in [ORDINARY-OMISSION-TAGGED-MONODROMY.md](ORDINARY-OMISSION-TAGGED-MONODROMY.md). Let a mixed component have a connected core $H$ of classes of common size $m\ge2$, each core edge mixed and a perfect matching or its complement. Every cell of the component is internally empty or complete. Outside the core there may be uniform-fiber trees directed away from the core, as in the preceding notes. Saturated cross blocks vanish on the ordinary Euclidean contrast space $K$.

Fix a root class $C$ in the core and a spanning tree of $H$. As in [the folded monodromy theorem](ORDINARY-FOLDED-JOINT-MONODROMY.md), normalize the selected matching labels along the tree. Each oriented nontree edge $e$ has a permutation $P_e$ on a common $m$-element coordinate set. A class-preserving graph isomorphism is equivalent to simultaneous conjugacy, with arbitrary uniform-fiber trees then extended uniquely up to fiber bijections. A matching-complement edge contributes its negative selected permutation on contrasts; a matching contributes its positive permutation.

At every actual omitted $v\in C$ the ordinary deck gives all $(A^k)_{vv}$ by $p_{G-v}/p_G$. This is classical. Subtract the known quotient contribution $(B^k)_{CC}/m$. The tree-born modes of every attached tree have no coordinate at a core class, and all other mixed components are orthogonal to the core coordinate. On the remaining core-seeded modes, the expanded matrix powers are precisely weighted walks in the named component with the selected permutations on nontree core edges, scalar signs on core tree edges, weights $\pm\sqrt t$ on attached uniform-fiber edges, and scalar internal shifts $0,-1$ as stationary steps. A based closed walk has a word in the $P_e$ and their inverses, with the scalar weight equal to the product of these known factors. Summing over walks and grouping equal reduced words gives a computable expansion

$$D_{v,k}:=(A^k)_{vv}-(B^k)_{CC}/m
=\sum_w c_{k,w}\left(I_w(v)-1/m\right),$$

where $I_w(v)$ is one if the permutation word fixes the normalized root label of $v$, and zero otherwise. The term $-1/m$ subtracts the constant vector of the full $m$-dimensional seed. The coefficients $c_{k,w}$ are obtained by finite multiplication over the free group algebra with the known scalar weights; they do not require knowing the actions.

For this assertion, the orthogonal uniform-fiber decomposition is exactly that proved in the two preceding uniform-fiber and omission-tagged notes. It does not require the different permutations to commute: instead of simultaneous eigenvectors, the core-seeded block matrix retains their actual permutation operators on the contrast space, and multiplication is in the order of the traversed walk. All scalar tree and diagonal factors commute with them. The root position is in the core, so it is not rescaled by any unequal fiber factor.

## 2. A general arrival-time theorem for transposition monodromy

Choose a breadth-first spanning tree of $H$ from $C$, so the path length to a class $u$ is its graph distance $d(C,u)$ in the core. For a nontree edge $e=uw$ define its first possible based arrival length

$$L_e=d(C,u)+1+d(C,w).$$

Every walk from $C$ back to $C$ containing a traversal of $e$ has length at least $L_e$, even if it also uses stationary steps or excursions into attached trees. Indeed its segments before and after that traversal must have the indicated lengths at least; excursions into attached trees cannot shorten a core distance.

Suppose the shortest paths from $C$ to both endpoints of $e$ are unique. Then at length exactly $L_e$ the only walks containing $e$ are its two oriented fundamental loops: follow the shortest path to one endpoint, traverse $e$, return along the reverse shortest path of the other. These paths use only spanning-tree edges. There is no room for any stationary step or detour, and no other nontree edge occurs. Each of the two weights is the same known sign $S_e=\pm1$, the product of the signs on the loop (common tree prefix traversals cancel in pairs). Their words are $P_e,P_e^{-1}$, so their total contribution to the local diagonal is $2S_e(I_{P_e}(v)-1/m)$.

**Theorem.** Suppose:
1. all nontree endpoints have unique shortest paths to the chosen root;
2. the $L_e$ of distinct nontree edges are pairwise distinct;
3. every normalized $P_e$ is either identity or a transposition.

Then this entire mixed component is reconstructible from the ordinary deck and its known named quotient, for arbitrary $m$ and arbitrary core cycle rank. The third condition is recognized in the course of the proof, so it is not an additional assumption on a putative deck mate. No weighted motif budget, spectral width bound, or global graph girth bound is imposed.

Process nontree edges in increasing $L_e$. Give the actual hub card occurrences arbitrary distinct coordinate names $1,\dots,m$; this is a naming of omissions, not an alignment of survivors inside any card. At the current edge $e$, every occurrence of any later nontree edge is impossible at length $L_e$. Every walk that uses the current edge is one of its two pure oriented fundamental loops. All other walks involve only the previously decoded permutations.

Build a hypothetical normalized matching core using the decoded earlier permutations and identity on every remaining nontree edge. Extend it by any canonical uniform-fiber trees and retain the quotient's saturated and internal blocks. Its rooted diagonal on the core, denoted $(A_{\rm id}^{L_e})_{vv}$, is computable from these data (if other mixed components are not constructed, compute the known quotient and just this component's residual diagonal instead). Compare it with the actual omission diagonal. Their quotient contributions are identical; their tree-born modes at the core vanish. In the word expansion all terms agree except the two pure $e$-loops, whose hypothetical fixed bit equals one. Thus

$$(A^{L_e})_{vv}-(A_{\rm id}^{L_e})_{vv}
=2S_e\bigl(I_{P_e}(v)-1\bigr).$$

This recovers the bit for every actual omission in $C$. The set of labels with bit zero is exactly the support of $P_e$. If it is empty, the permutation is identity; if it has size two, the permutation swaps those two labels. Either is thereby fully reconstructed on the chosen root occurrence labels. If the size is different, this particular transposition algorithm stops and does not declare success.

Induction reconstructs every permutation in the stated regime. Each step uses only known earlier permutations, not information from later words or from an arbitrarily labeled survivor. Repeated isomorphic omission cards cause no problem: both occurrences have their own arbitrary labels and the diagonal test assigns the same bit whenever their actual moment data agree. Any mate can be aligned to the same list of omission occurrences, hence undergoes the same exact recurrence. At the end the tuple agrees on those labels, and core and tree assembly prove the theorem.

This includes bouquets whose cycles have arbitrary pairwise distinct lengths (when the endpoint shortest-path condition holds). In the simple unweighted base, uniqueness of shortest paths to both chord endpoints entails they lie at equal distance from the root, so this BFS criterion in particular covers odd fundamental cycles with appropriate distinct arrival lengths. See Section 3 for a bouquet version also allowing even petals. It is not a claim for all arbitrary bases; repeated equal arrivals or nonunique geodesics can introduce unknown word combinations.

## 3. Any distinct petal lengths on a bouquet, including even cycles

Suppose the connected mixed core consists of simple cycles meeting only at one common hub class $C$, with no other core edges, and possibly the usual external uniform-fiber trees. Write $L_i\ge3$ for the petal lengths and $S_i$ for their signed products. Remove one arbitrary edge per cycle to form the normalization tree.

Every based walk at $C$ reduces, after deletion of stationary steps and immediate inverse edge traversals, to a concatenation of full oriented petal laps. Indeed after leaving the hub, any reduced path inside a petal (its nonhub vertices have exactly two core neighbors) must continue around it to the hub; a tree excursion cannot survive reduction. The free generator letters reduce by inverse cancellation. A reduced word $w=g_{i_1}^{\pm1}\cdots g_{i_a}^{\pm1}$ therefore requires at least $\sum_{j=1}^a L_{i_j}$ steps in the original walk. Even though the normalization tree may not consist of shortest paths, this lower bound follows directly from the reduced geometric walk.

At length $L_i$, the only walks whose reduced word involves generator $i$ are the two oriented full laps of that petal, each with weight $S_i$. If the lengths are pairwise distinct, process them in increasing order. The same actual-versus-identity comparison of Section 2 holds exactly at $k=L_i$, since every other word is expressible in earlier generators. No shortest-path uniqueness is needed and even petal lengths are allowed.

**Bouquet transposition theorem.** Every such named equitable mixed component with pairwise distinct petal lengths and normalized identity/transposition monodromy is reconstructed without a marker budget. Neither the number of petals nor the ratio of largest to smallest length is bounded. Earlier transpositions may overlap arbitrarily; known earlier tuple actions, rather than just their individual cycle types, are subtracted at every step.

For comparison there is a useful simultaneous first-lap test that does not presume transpositions. Let $L_{\min}$ be the smallest petal length. At every $k<2L_{\min}$ all reduced words are either trivial or a single generator or inverse, regardless of the true permutations. Set $c_{k,i}$ to the sum of the two oriented word coefficients from Section 1 and $c_{k,0}$ to the trivial coefficient. Then

$$D_{v,k}=c_{k,0}(1-1/m)+\sum_i c_{k,i}(I_{P_i}(v)-1/m).$$

All these coefficients are known. If the resulting matrix on the generators has full column rank over the exact coefficient field, the individual fixed-bit vector of every hub vertex is reconstructed by linear algebra. Distinct $L_i\in[L_{\min},2L_{\min}-1]$ suffice since the rows $k=L_i$ are triangular with nonzero diagonal $2S_i$. Equal lengths might also separate by different attached scalar decorations if the exact rank test passes; no such rank is presumed. Even a rank-deficient matrix is sufficient if its restrictions to possible Boolean fixed-bit vectors are injective, which is a finite test. For transpositions, these simultaneous bit vectors already determine the tuple; otherwise additional data may be necessary.

## 4. A no-marker algorithm for pairwise-disjoint supports on a bouquet

Keep the bouquet setup, but allow arbitrary normalized permutations $P_i$ with pairwise disjoint supports. This property will be recognized from local diagonal moments. Assume distinct petal lengths and the additional nonresonance condition that no smaller petal length divides a larger one. Unlike pairwise distinctness alone, it avoids mixing a first occurrence of a new generator with a new pure power of an older one at the same time.

Use integer times $k$ in increasing order, and process a generator as soon as $k=L_i$. Maintain, on every hub omission, its active support label among processed generators, or none. Require supports of processed generators to be disjoint. On such a point $v$, any word consisting of processed generators acts only as a power of its active permutation, if any: other generators fix the entire orbit of that permutation because their supports are disjoint. For an inactive point all processed words fix it. Maintain also, for each active point, its fixing bits $I_{P_i^j}(v)$ whenever $jL_i$ has already been processed, with the zeroth bit one and negative powers having the same bit.

Before the first arrival of a new generator, every occurring word at time $k$ involves only processed generators. At a time $k=jL_i$ for the active generator $i$, the coefficient of net exponent $+j$ or $-j$ on that generator is exactly $S_i^j$, from the unique pure laps of that petal; its other possible word terms have exponent magnitude less than $j$. For this active point, replace all other generator variables by the identity in the formal word coefficients to get the summed Laurent polynomial $\sum_a c^{(i)}_{k,a}w^a$. Flow on that petal requires at least $|a|L_i$ steps, including when other cycles are shorter. Thus at $k=jL_i$ recover its next fixing bit by

$$I_{P_i^j}(v)=\frac1m+
\frac{D_{v,k}-\sum_{|a|<j} c^{(i)}_{k,a}(I_{P_i^a}(v)-1/m)}
{2S_i^j}.$$

If two earlier powers are due at the same time, there is still at most one active generator per point, so each point has only one such unknown. At times with no new power due, all needed bits are already known.

When a new generator arrives at $k=L_i$, all earlier powers that can occur have exponents $a$ with $|a|L_j\le L_i$. By the nondivisibility assumption, equality is impossible for any earlier length $L_j$, so these bits were already decoded. Every word containing the arriving generator is a unique pure oriented lap; all other contributions are computable from the previous fixed bits and the fact that previous supports are disjoint. The local equations therefore recover $I_{P_i}(v)$ for every vertex, as in Section 3. If a newly moved point was already active, reject the disjoint-support hypothesis and stop this algorithm. Otherwise mark all the newly active points with their generator. This step proves the new disjointness, rather than assuming it of a mate.

Continue until all generators arrive and each active point's period (first positive fixing power) has been found. Running through time $\max_i m L_i$ suffices by the permutation degree bound. At every vertex there is either no active generator or a known active generator and an identified cycle length. These data determine each generator's cycle type on its disjoint support by counting its points of each length and dividing by that length. Separate conjugacies glue across the disjoint supports and the remaining fixed points.

**Disjoint-support bouquet theorem.** Under the given named equitable quotient, bouquet and nondividing length hypotheses, pairwise-disjoint monodromy support is recognized and the full tuple is reconstructed from actual omission-local diagonals, without any weighted joint fixed-point count. Supports may be arbitrarily large and permutations of arbitrary cycle type. If the true supports overlap, the induction stops with a detected failure; it makes no claim about reconstruction in that case.

The nondivisibility condition is sufficient rather than necessary. At a resonant first arrival $L_i=jL_h$, it can still be processed if all earlier fixing bits needed at that time are already known from their identified periods or other exact information. Otherwise there may be two unknown bits in one equation, and no general separation is asserted. Cases with distinct short petal lengths from Section 3 can instead decode all supports simultaneously first, after which the per-active-point period recurrence above works for all times without any nondivisibility condition.

## 5. Last arbitrary disjoint permutation in a general core: rational phase inversion

There is one further useful extension of Section 2. Suppose the earlier nontree generators are identities or transpositions, while the last arriving generator $P$ may be arbitrary, and its newly recovered support is disjoint from every earlier support. This last property is checked directly from the decoded support masks. At each point of the last support, earlier generators fix its entire $P$-orbit. All previous actions are already known on their supports.

Use the scalar matrix $Z(w)$ on the full named mixed component with all other monodromies replaced by identity and phase $w,w^{-1}$ on the last exceptional edge. Here the core is arbitrary as in Section 2. For $q=w+w^{-1}$, its determinant and the principal minor omitting the root class $C$ have the form

$$\det(zI-Z(w))=F(z)-G(z)q,\qquad
\det((zI-Z(w))_{-C})=F_C(z)-G_C(z)q.$$

To prove the affine dependence, expand the determinant. A permutation term that uses both orientations of the exceptional edge has phase product one; if it uses neither, it is phase independent. A term using only one has phase $w$ or $w^{-1}$. Reversing its directed permutation cycle pairs terms with the same real coefficient and opposite phase, because all other scalar weights are symmetric. This proves the displayed form for both the full determinant and the root minor. If the minor deletes an endpoint of the exceptional edge it has $G_C=0$. Its diagonal resolvent is therefore

$$r(z,q)=\frac{F_C(z)-G_C(z)q}{F(z)-G(z)q}.$$

These polynomials are computed from the quotient and the signed scalar matrix, not from any unknown action. Assume $G\ne0$. The rational function $Y=F/G$ is nonconstant: $F$ is monic of full matrix size and every term depending on the phase uses a directed cycle of length at least three, so $\deg G<\deg F$. Also $F_C-G_CF/G$ is not identically zero: the root's first-arrival walk coefficient at the last chord, proved in Section 2, has a nonzero coefficient of $w+w^{-1}$ in its Laurent expansion. Thus the root diagonal depends nontrivially on $q$.

For a point $v$ in the last support, let its unknown $P$-cycle length be $a$. On that orbit earlier generators act trivially. The full core-seeded diagonal before subtracting constants is precisely

$$\frac1a\sum_{\lambda^a=1}r(z,\lambda+\lambda^{-1}).$$

Indeed restriction to the orbit gives a regular cyclic permutation on $a$ letters, whose spectral weights at any one vertex are equal $1/a$ on all $a$th roots. Equivalently this follows from the word expansion and the fact that the mean of $\lambda^j$ over these roots is the fixing bit on that orbit. The actual diagonal resolvent at the omitted root vertex, minus its quotient contribution and plus the one constant-seed term $r(z,2)/m$, gives this average directly. The sum-zero core restriction removes the latter constant only once, even if the permutation has several cycles.

Now rewrite

$$r(z,q)=\frac{G_C}{G}+
\frac{F_C-G_CF/G}{G}\frac1{Y(z)-q}.$$

The nonzero known coefficient and nonconstant $Y$ show that equality of two such averaged responses implies equality of the rational Stieltjes transforms of the corresponding finite multisets of $q$ values with uniform weights. Indeed composition of rational functions with a nonconstant rational function is injective (its range over complex numbers outside its poles is infinite). Equality of transforms implies equality of the atomic measures, for example by their poles and residues. The polynomials $C_j(q)=\lambda^j+\lambda^{-j}$ defined by $C_0=2,C_1=q,C_{j+1}=qC_j-C_{j-1}$ have average equal to twice the fixing bit for the orbit at power $j$. Their first positive return therefore determines $a$. Equivalently one can compare the finitely many possible rational averages for $1\le a\le m$ directly.

Thus in this extended last-generator case the exact local diagonals recover all periods of the final permutation, and its support-disjoint conjugacy can be glued to the reconstructed earlier transpositions. The additional $G\ne0$ check is recognizable; in a general core cancellations may make it fail, and no inverse is claimed in that case. The bouquet period method of Section 4 does not require this determinant condition.

## 6. Prior art and proof audit

- The classical permutation-voltage covering framework is Gross–Tucker, [1977](https://doi.org/10.1016/0012-365X(77)90131-5); see Dalfó–Fiol–Pavlíková–Širáň, [2021 lift spectra](https://link.springer.com/article/10.1007/s10801-021-01049-3), for the established spectral decomposition. The free-group walk expansion and phase-weighted matrices are standard covering methods, not claimed as new.
- Godsil–Smith [arXiv:1709.07975, Theorem 3.1](https://arxiv.org/pdf/1709.07975) gives the classical diagonal deleted-polynomial relation. Godsil–McKay and Rutz supply ordinary-deck omission walk class data and parent polynomial, credited in the preceding note. Class recognition is still a premise here.
- The earlier folded and sparse-support notes give cost-dependent arbitrary-rank and triple-generator tests. The new criteria here replace those costs in the stated first-arrival and disjoint-support settings by individual omission diagonal recurrences, without a budget on every marked base vertex. They neither require independent weighted counting nor imply that arbitrary covering monodromy is recoverable from diagonal spectra alone.
- Direct targeted primary searches for bouquet/cactus lift spectra, permutation voltage reconstruction, and diagonal local spectral geometry found the classical components but no verified identical ordinary-deck first-arrival inverse. No priority assertion, no independently reviewed universal solution.
- Audit: distances are in the core on contrasts, not in the original graph with saturated joins. Minimal arrival length excludes extra tree/stationary steps and nontree edges along the unique shortest paths. At a pure petal lap the two inverse words have identical fixing bits. In the transposition induction earlier supports uniquely determine the actual permutations on the arbitrary omission labels; there is no assumption of a survivor correspondence. In the disjoint-support algorithm, support separation is checked at each generator arrival before being used for later periods, and nondivisibility is precisely what rules out unknown resonant older powers. The phase determinant/minor has at most one factor of $w$ or its inverse after paired edge terms cancel, and the local inverse checks its nonzero denominator coefficient. The ordinary quotient and the constant-seed correction are preserved in all local comparisons. General Kelly–Ulam remains open.


### Exact arithmetic illustrations

Two direct integer matrix/walk checks were performed, separate from the general proofs.

1. **Noncactus core.** Take seven classes indexed $0,\ldots,6$, size $m=4$, root $0$, and core tree edges $01,02,13,24,35,46$. Nontree edges are $12,34,56$ (arrival lengths $3,5,7$); these create overlapping cycles. Use negative signs on $02,12,35$ and positive signs on all other listed edges; internal cliques on $1,4,6$, empty elsewhere, saturated complete joins $06,15$. The normalized permutations are zero-based transpositions $(0\ 1),(1\ 2),(2\ 3)$. From direct BigInt adjacency powers at the root and each hypothetical earlier-decoded/remaining-identity graph, the first-arrival differences recover the three supports exactly. This example has order 28 and overlapping supports; the signs of the three pure loops are $+,-,+$.
2. **Disjoint bouquet.** Use three petals of lengths $3,5,7$ on 13 classes with $m=8$, signs $-,+,-$ respectively (only the closing edges have the indicated signs), internal clique at class indices congruent to 1 modulo 3, and a saturated complete join between classes 1 and 7. The normalized permutations are $(0\ 1\ 2),(3\ 4),(5\ 6)$, with one remaining fixed point. Direct root-vertex walk propagation on the graph of order 104, quotient walk propagation, and scalar Laurent walk coefficients were compared with the chronological support and power recurrences. They returned exactly the support sets $\{0,1,2\},\{3,4\},\{5,6\}$ and period vector $(3,3,3,2,2,2,2,1)$, using 73 individual bit tests and exact integer divisions after scaling the residual moments by $m$.

These finite checks include signed blocks, saturated joins (which cancel through the quotient subtraction), overlapping transpositions and disjoint arbitrary cycles. They illustrate the formulas but neither establish the general proof by enumeration nor assert general Kelly–Ulam.
