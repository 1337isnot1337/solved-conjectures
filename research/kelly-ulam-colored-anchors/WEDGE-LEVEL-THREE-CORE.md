# Wedge-level three-core obstruction for global card completion

**27 December 2026 partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Combines the individual response extraction and actual-card squared probes of [PROJECTED-CARD-COMPLETION.md](PROJECTED-CARD-COMPLETION.md) across *all* omitted vertices. No assumption of color invariance of the invisible space, simple spectrum or walk rank. Self-audited only; no independent review, formalization, priority claim or general solution.

## 1. Data and the joint wedge partition

Let A be a vertex-colored graph with persistent colors, and use its complete colored deletion deck (or the recognized clean hidden subdeck of the ordinary decorated-graph model). As in the earlier notes, the full paired fingerprints in fixed observation order are

```math
b_i(x)=VE(x)e_i,\qquad a_i(x)=E_{ii}(x),\qquad
E(x)=(D(x)-A)^{-1}.
```

We require that the **complete** fingerprint (color,b_i,a_i) of every full vertex be distinct within its color. Unlike [HIGHER-RESIDUAL-RANK-ONE-EXCLUSION.md](HIGHER-RESIDUAL-RANK-ONE-EXCLUSION.md) this can permit repeated b_i if their diagonals differ. Each omitted card is then canonically identified by its paired extracted fingerprint. All observation rows, including the color indicators and ones, persist on the surviving sites. The hypothesis is checkable from the recovered inventory.

In the actual deletion card omitting v, each surviving vertex j has a computed paired local fingerprint (c_j,d_j) with its color, where c_j is its card response from the same observations and d_j is the card resolvent diagonal. If it corresponds to a full vertex i, the exact identities are

```math
t_{vi}=E_{vi}/a_v,
\qquad c_j=b_i-b_v t_{vi},
\qquad d_j=a_i-a_v t_{vi}^2.
```

These preserve the projection of b_i modulo the line of b_v. We group full vertices i!=v by persistent color and that projection, and assign the actual card fingerprints to the same groups by their projected response. This retains multiplicity, one whole pair per actual card site.

Let F be the rational function field of the potential variables. Every b_v is nonzero by its ones response. The useful simultaneous group label for an ordered pair of distinct full vertices is the exterior product

```math
w_{vi}=b_v\wedge b_i\in\bigwedge^2\mathbb F^k
```

where k is the number of observation rows. It is just the vector of the two-by-two minors of the two columns; it is not an additional unknown. For fixed v, equality w_vi=w_vh is equivalent to b_i-b_h in the line of b_v, exactly the row projection group. For fixed i, equality of the same wedge labels on two v is equivalent to the corresponding column projection group (the reversed wedge has sign minus). Thus all row and column groups can be coordinated using a single partition of ordered pairs.

For fixed ordered colors c,d and each wedge value w that occurs, let G_{cd,w} be the bipartite graph whose left part is a copy of the full vertices of color c, right part a copy of color d, and whose edges vi correspond to distinct full sites with w_vi=w. If c=d, use two copies of that class and omit every self-pair. A row-neighborhood in this graph is exactly a full projection group in one actual v-deleted card, and a column-neighborhood is exactly one in the corresponding i-deleted card.

The construction works with the earlier common-diagonal univariate response too, if that entire paired inventory is known. The multivariate data generally produce a finer exact partition. No assumption of generic numerical values is needed.

## 2. A local group with at most two unresolved entries is matched exactly

For a group P of full surviving sites attached to the actual v-card, the observed multiset of paired card fingerprints gives

```math
\sum_{i\in P} t_{vi}
=\frac{\sum_{i\in P} b_i-\sum_{j\in J_P} c_j}{b_v},
\qquad
\sum_{i\in P} t_{vi}^2
=\frac{\sum_{i\in P} a_i-\sum_{j\in J_P} d_j}{a_v}.
```

In the first identity take the unique scalar multiple using a nonzero component of b_v. Both identities hold without choosing any surviving-vertex correspondence. The same observation was used as group sums in the preceding note.

Now suppose E_vi is already known for some of these sites i. Since a_v is known and nonzero, compute their t values, their two contributions to the sums, and their predicted paired card fingerprints. Subtract these contributions and remove exactly one occurrence of the corresponding complete pair from the observed multiset for each such i. The actual realization ensures the multiplicity is available; duplicates don't pose an issue for this removal.

If only one full site remains unresolved in this group, its t is forced by the residual sum. If two sites i,h remain, the residual first and second power sums determine their unordered pair of t values over the function field: their sum and product are known, and they are the two rational roots of the corresponding quadratic (existence from the source graph). If both roots coincide then each value is known.

If the roots are distinct, write them alpha,beta. The two assignments produce paired-card multisets whose i-pair is respectively

```math
(b_i-b_v\alpha,\ a_i-a_v\alpha^2),
\quad
(b_i-b_v\beta,\ a_i-a_v\beta^2).
```

These two pairs cannot coincide for i, since b_v is nonzero and alpha!=beta. If both assignments produced the same observed two-element multiset, the i-pair for value alpha would instead equal the h-pair for value alpha. Equality of the response component gives b_i=b_h; equality of the diagonal component then gives a_i=a_h. The two full sites have the same persistent color, so this contradicts distinctness of the complete full fingerprint.

Therefore the unordered roots have a **unique assignment to the two full sites**, and both individual E entries are determined. This argument works even when the card fingerprints themselves coincide, and even when b_i=b_h but a_i!=a_h. No rank, sign or positivity hypothesis is needed beyond actual existence.

## 3. Peel the wedge graph at degree two, not degree one

Recover the entries of E simultaneously across each G_{cd,w}. Initially all off-diagonal full E entries are unresolved. If a vertex of the current unresolved-edge graph has degree at most two, its incident edges belong to a single full projection group for that omitted vertex's actual card. Apply section 2, after subtracting resolved entries, to determine all of these edges. At a right-side vertex use E_iv=E_vi and the known diagonal a_i; the scalar t convention automatically uses the appropriate omitted vertex. Remove the newly determined edges from the unresolved graph. If this is a same-color block, make the symmetric entry known as well in its reversed wedge level.

By iteration, every edge outside the 3-core of G_{cd,w} is determined, where the 3-core is the maximal subgraph with minimum degree at least three obtained by repeatedly pruning vertices of degree at most two. No arbitrary choice of surviving correspondence is performed: all removals are from multisets of known actual fingerprints.

Equivalently, compare two arbitrary same-deck realizations aligned by their unique full fingerprints. The support of their nonzero cross-resolvent difference in any wedge-level graph must have minimum degree at least three on both sides (after deleting isolated coordinates). If a group has one or two differences, cancel all already equal entries in its sums and observed-card multisets and section 2 forbids the remaining difference. This proves the structural obstruction even if no reconstruction algorithm is actually run.

**Three-core reconstruction criterion.** If every wedge-level graph for every ordered color pair has empty 3-core, all off-diagonal E entries are uniquely determined. The diagonal entries were already known. The adjacency follows from the common-diagonal coefficient z^(-2) of E. Together with persistent anchor incidences in the ordinary application, this reconstructs the decorated graph. This does not assume the common invisible space is color-invariant or has any bound on dimension; it uses only the complete clean hidden subdeck and the distinct complete fingerprints hypothesis. An existing nonempty 3-core is a necessary location for further ambiguity, not a sufficient condition for a second reconstruction.

In particular, an especially simple sufficient certificate is: in each color, the full response columns are pairwise distinct and no three of them are collinear over the function field. Then every deletion projection group has at most two sites, so all edges are directly determined. This condition permits arbitrarily many vertices and no walk rank assumption. It is sufficient, not claimed necessary.

## 4. Nonzero wedge levels and small obstructions

For this section impose the stronger condition that the b_i themselves be pairwise distinct within every color being considered. A nonzero wedge-level graph then has no four-cycle.

Indeed if v,h and i,j formed such a cycle, all four wedges would equal the same nonzero w. Subtracting gives

```math
(b_v-b_h)\wedge b_i=0,
\qquad
(b_v-b_h)\wedge b_j=0 .
```

The first factor is nonzero by response distinctness, so b_i,b_j are proportional over the function field. Their common nonzero wedge with b_v makes the proportionality scalar one, contrary to distinctness. This also works when the two parts are copies of the same persistent color, since self-pairs are excluded.

For two distinct colors every wedge value is nonzero: the color-indicator components of its common-diagonal leading term give a nonzero 2-by-2 determinant at order z^(-2). Within one color, nonzero wedge levels have the same four-cycle exclusion, but a zero wedge level is exactly projective proportionality. Its same-color graph on a projective class of size r is the complete bipartite graph on two copies of that class with its diagonal matching removed. If r<=3 it has maximum degree at most two and hence peels completely.

Every bipartite graph of minimum degree at least three with no four-cycle has at least seven vertices on each side. Choose any vertex on one side and three of its neighbors; each of the three has at least two further distinct neighbors on the first side. None of these six can coincide across different neighbors without creating a four-cycle. Including the original vertex gives at least seven. The reverse side is analogous. Thus a nonzero wedge difference-support must use at least seven vertices of each participating color-copy. This is an elementary obstruction bound, not a numerical search result or a standalone small-class conjecture.

One corollary, useful as a recognition test rather than a target in its own right, is that if full b columns are distinct and every persistent color contains at most six sites, with no projective response class containing more than three, then all wedge levels peel completely. This is a conditional consequence of the structural theorem, not an unconditional extension of Weinstein's small-color theorem. Much larger classes can still satisfy the actual three-core criterion.

### Geometry of an unpeeled nonzero wedge level

A fixed nonzero wedge w=b_v wedge b_i also determines a two-dimensional vector subspace over the function field: it consists exactly of the vectors b with b wedge w=0. Every vertex incident with this level graph has its response vector in that same plane. After choosing a basis of that plane, the edges require a fixed nonzero 2-by-2 determinant. Thus the graph is a point-line incidence graph in a two-dimensional space: fix a left response x, and the right responses y satisfying det(x,y)=w_0 lie on one affine line. The nonzero determinant prevents that line from passing through the origin. This description may assist further obstruction analysis, but finite incidence configurations can have nonempty 3-cores; no equality of ordinary deck or a general impossibility of such configurations is asserted.

## 5. Prior art and audit

Classical reconstruction from colored decks, including small color classes and peeling rigid classes, is established in [Weinstein 1975, Lemma 5 and Theorems 8–10](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf). The scalar walk/deletion identity is in [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/); [Wang–Wen–Guo 2025](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) addresses rooted generalized cospectrality. [Maciążek–Smilansky](https://arxiv.org/pdf/2106.01819) and [Lv–Wang–Wang–Zhang 2026](https://doi.org/10.1016/j.laa.2025.09.020) illustrate related inverse-spectral settings (latter publisher abstract available, full article not read). Elementary incidence geometry and 3-core peeling are classical tools. The precise step pursued here is the coordination of actual paired deletion-card response multisets across all omitted occurrences using a common wedge level, and the forced two-entry rule from both sums and squares. Bounded direct searches today did not find an exact earlier statement with this data, but no priority claim is made.

Audit: full occurrence uniqueness concerns the paired (b,a,color), not assumed labels of surviving vertices. All group sums and multisets come from one actual card. The exterior product is taken over the exact function field, with nonzero b_v. Omitted self-vertices are never included in groups, including the zero wedge level. Removing known entries subtracts complete predicted fingerprint occurrences with their multiplicities, not separately matched scalar components. The two-entry argument uses a genuine actual realization for existence and compares both assignments explicitly. Symmetry ensures both ends of a wedge edge use the same E entry with their respective denominators a_v or a_i. The no-four-cycle proof requires distinct b, which is only an extra hypothesis for section 4; the general three-core theorem needs only distinct full pairs. The planar incidence statement is purely algebraic and does not prove a geometric impossibility. Keep on research pending independent review and consolidation. General Kelly–Ulam remains open.
