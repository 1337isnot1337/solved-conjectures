# Kelly–Ulam: rooted motif probes stronger than all color-block spectral probes

**Status:** proved conditional colored reconstruction criterion and a strict separation between two kinds of test. Not a solution of Kelly–Ulam and not a claim of a same-deck pair. Direct written audit only; no independent review, formal certification, or priority claim.

## 1. Cross-color incidence from one rooted motif

Fix a card $H=G-v$ of an exact named-color vertex deck, write $r$ for the missing color, and let $a(w)$ be the unknown adjacency bit from $v$ to a card vertex $w$. Put $H_0=H[\lbrace w:c(w)\ne r\rbrace]$. For any finite colored motif $F$ using no color $r$, with one distinguished position $q$ and $|F|+1<|G|$, put
```math
 f_F(w)=\#\{\text{color-preserving induced embeddings }\phi:F\to H_0
                  \text{ with }\phi(q)=w\}.
```

The deck determines the linear probe $\sum_{w\in H_0}a(w)f_F(w)$. Indeed, add a new position of color $r$ to $F$, prescribe its edge to $q$, and leave its edges to the other positions unconstrained. A partially specified motif count is covered by the usual deck averaging: each injective embedding with $k$ positions lies in exactly $n-k$ cards; optional edges neither affect this multiplicity nor vertex injectivity. Subtract the count in the fixed card $H$ from the parent count. Every lost embedding uses $v$ and must use it at the new $r$ position, whether or not $r$ is a singleton in the parent. The rest of the embedding is exactly counted by the displayed probe. The proof also works with prescribed additional edges/nonedges to the new position, giving corresponding multilinear tests. In particular no global labeling of card vertices is needed.

If the cross-color probe vectors span the coordinates of $H_0$, these probes uniquely identify that part of the row. More generally they can be combined with the earlier linear spectral probe span or used as constraints on binary row candidates.

## 2. Recovering the same-color row after the cross-color row

Suppose the bits $a(w)$ for $w\in H_0$ are determined in the chosen card coordinates. Use any induced colored motif $F$ in $H_0$, now allowing the empty motif, with $|F|+2<|G|$. Add two distinct labelled positions of color $r$, require an edge between them, and prescribe respective binary adjacency patterns $p,q$ to the positions of $F$. For a card vertex $u$ of color $r$ define $W_{p,q}(u)$ to count induced color-preserving embeddings of $F$ into $H_0$ for which $v$ and $u$ have the prescribed profiles $(p,q)$, **plus** the count for $(q,p)$. The profiles for $v$ use only the already known cross-color row. If $p=q$, count both orders, as the two positions are labelled.

Subtract the card count from the parent count of this partly prescribed motif. The only lost embeddings are those with $v$ at one of the two positions of color $r$. Their count is exactly
```math
 \sum_{u\in H:\ c(u)=r} a(u) W_{p,q}(u).
```
For the empty motif this is twice the same-color degree, which verifies the normalization. Thus a full span on the same-color coordinates forces the rest of the row. If both stages are injective on the allowed binary candidates, the whole colored graph is reconstructible from the colored deck: every equal-deck competitor has the same chosen card and satisfies these same exact probes. The full-span conditions are sufficient, not necessary. Tests based on color-preserving card automorphisms can also certify cases where multiple candidate rows all give isomorphic extensions.

This is a proper-subgraph method. It does not assume that arbitrary rooted subgraph counts are ordinary-deck reconstructible: in stage one the root role is forced by its color, and in stage two the two possible roles are added rather than individually estimated.

## 3. A connected-card separation from all color-block spectral probes

Take a fixed card $H$ equal to the join of the $4\times4$ rook graph $L$ and the Shrikhande graph $Q$. Color all 32 card vertices with one color. Compare adding a unique vertex of a second color adjacent to just one vertex $u$ of $L$ or just one vertex $w$ of $Q$.

**All the color-block spectral probes from the previous note agree.** To see this, $L$ and $Q$ both have parameters $(16,6,2,2)$, and their adjacency matrices satisfy $A^2=4I+2J$. Each matrix therefore has the same diagonal entries in every power: reductions of powers to the span of $I,A,J$ use the same coefficients and the same values of the three diagonals. In the join, separate the two-dimensional space of vectors constant on each side from the two centered subspaces. The restriction on the constants is the symmetric matrix with diagonal $6$ and off-diagonal $16$ in the normalized side basis; its two diagonal moments agree. On the centered subspaces the join acts by the original side matrices. Their diagonal moments agree after subtracting the original constant parts, so the whole join is walk-regular (all vertices have the same diagonal in every power). It is also regular. Its complement is walk-regular and regular, because the complement matrix is obtained from adjacency, identity, and the commuting all-ones matrix, all of whose power products have constant diagonals.

With only one surviving color, every probe card adjacency is that of $H$, its complement, the empty graph, or the complete graph. These four are all regular and walk-regular, and the corresponding Seidel matrices have the same properties needed here: the all-ones vector is an eigenvector and all resolvent diagonal entries agree within each card. The transformed missing row is either constant or of the form $\alpha\mathbf1+\beta e_x$, with the same scalars for either choice $x=u,w$. Hence its linear resolvent pairing with the surviving color indicator and its quadratic resolvent pairing are independent of $x$. This includes probes that erase or complete the cross-color block, not merely switching probes.

**A five-position motif distinguishes the extensions.** Take $F=K_4$ with $q$ distinguished, and add the second-color root adjacent to $q$. A rook vertex belongs to two 4-cliques within its side, since its neighbors induce two disjoint triangles. A Shrikhande vertex belongs to none within its side: on the Cayley model on $\mathbb Z_4^2$ with generators $\pm(1,0),\pm(0,1),\pm(1,1)$ its six neighbors induce a 6-cycle. In the join the number of rooted 4-cliques with vertices on both sides is independent of the side of the root: the counts for 3+1, 2+2, and 1+3 measured from the root side use, respectively, the same number of triangles through the root times 16, the same degree times the opposite side edge count, and the same opposite side triangle count. Equality of these input counts follows from the common strongly regular parameters. Thus the number of rooted 4-cliques differs by two. The linear probe using labelled embeddings differs by $2\cdot3!=12$. By Section 1 their colored decks differ. The example isolates a genuine loss of information in the entire previous family of transfer equations; it is not a claim that ordinary decks of these graphs are equal.

This is an example of spectral indistinguishability for one specified probe family, not a finite-order claim for Kelly–Ulam. The proofs in the first two sections work at all orders under their stated restrictions.

## Attribution and audit

Kelly averaging is classical. [Gonçalves and Thatte](https://arxiv.org/abs/2312.17022) address the difficulty of rooting at the deleted vertex and show rooted counts are not generally recoverable without further conditions. The present pinned-color and two-role sums deliberately avoid that obstruction; they use a supplied or previously recovered colored deck. The strongly regular example uses the classical [Shrikhande comparison](https://doi.org/10.1214/aoms/1177706207), not a newly constructed cospectral pair. The comparison is with the exact [color-block transfer equations](COLOR-BLOCK-PROBE-SPAN.md). The written audit checked the proper-order divisor, both orientations of the two-root deficit including equal patterns, within-color versus cross-color unknowns, the join projector decomposition, and the motif count factors. Exact priority for the criterion and comparison is unverified.
