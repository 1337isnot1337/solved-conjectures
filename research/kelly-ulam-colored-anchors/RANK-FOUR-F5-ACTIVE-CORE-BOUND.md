# The residual maximal F5 ambiguity has at most sixteen active sites

28 December 2026. Partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The preceding [F5 decoupling theorem](RANK-FOUR-F5-DECOUPLING.md) leaves two orthogonal invariant two-plane switches with distinct quadratic denominators. We now bound the entire active support and give the exact remaining class-size patterns, including a possible repeated leaf response. Arbitrary full graph order and unchanged exterior remain allowed. This is a necessary reduction, not yet an F5 reconstruction theorem or a numerical graph-order claim. Self-audited only, no independent review, formal verification or priority claim.

## 1. Notation and exact result

Take the F5 signed row types g,k,h-k,h-g,h,h+g,h+k,f with independent coordinate columns f,h,k,g in the four-dimensional full invisible space K. Each type is nonempty, with actual signed incidences ±1 as in the earlier file. Write D=A'-A and T=E'-E. We have

    D=f odot h+k odot g,
    T=f odot h/p+k odot g/q,   p!=q,

where odot is uv^T+vu^T, p,q monic real quadratics with distinct roots within each, and the four columns are pairwise orthogonal. The planes span(f,h), span(k,g) are invariant for both A,A'. Every column is orthogonal to full ones, so its support size is even. The leaf support f is disjoint from all other columns, k and g have disjoint supports, and h meets each in its two mixed types. A K vector that is not a multiple of f is nonzero on at least three types, hence all responses outside the leaf are distinct and the only possible full-response duplication is the two opposite-sign leaf sites if |supp f|=2.

We prove the following necessary class sizes:

    pure f: 2 or 4;
    pure k and pure g: 2 each;
    h+k,h-k,h+g,h-g: 1 each;
    pure h: 2 or 4 if p and q have disjoint roots;
            2 if p and q share a root.

Thus the total number of active sites is at most sixteen in the four-simple-eigenvalue case and at most fourteen in the three-eigenvalue case. If the pure h class has four sites, both q-root card invisible eigenspaces at every omitted leaf have dimension two, both rotate nontrivially in an actual card commutant, and the sole changed compressed cycle has length eight. Its actual cycle also has length eight; any further non-involutory cycle must be a four-cycle consisting of the pure k and pure g classes. This last possible collar is not excluded.

## 2. Mixed deletions force four-site arms

For a vertex v in the h+k or h-k type, every simple invisible full eigenvalue has a nonzero evaluation at v. Indeed each p-only eigenline is a nonzero combination of f,h with both coefficients nonzero, and each q-only eigenline similarly of k,g. This follows from the rank-two projection-difference lemma in the preceding files; the invariant planes also explicitly split these two pairs. At v, the f,g evaluations vanish and the h,k evaluations do not. If there is a shared root, its full invisible multiplicity is two and the evaluation on it is nonzero: its projection difference has rank four on K, and equal matched diagonal spectral weights would force both old/new projections of P_K e_v to vanish if either were zero. This would contradict that rank. Thus, by the apex zero-extension test of the F5 decoupling proof, every invisible card eigenspace is simple. The same statement holds at an h±g site by exchanging k,g.

First assume |supp f|>=4. All full responses are distinct. An orthogonal conjugator from A to A' which fixes v negates span(f,g) and fixes span(h,k) and K^perp. Its rank of motion is two. For any actual card permutation U, the residual orthogonal commutant is symmetric because every card invisible eigenspace is simple. Thus rank(U-U^T)<=4 by the standard skew identity.

The changed paired local responses at v are exactly Y=supp f union supp g, because its T-row is a signed combination f/p±g/q and these supports are disjoint. Compressing actual cycles through unchanged sites, no compressed cycle has length one or two by the distinct full-response line argument. Consequently every changed site in Y is in an actual non-involutory cycle. With at most two nonreal eigenvalue pairs, the total length of those cycles is at most eight (a cycle of length ell contributes floor((ell-1)/2) pairs). So |supp f|+|supp g|<=8. Both sizes are even and at least four, giving both equal to four. At an h±g omission the same argument gives |supp k|=4. No separation of the two rational weighted-cycle sums was used.

Next suppose |supp f|=2. Its two signs are opposite, and transposing the leaf pair is exactly the orthogonal reflection P_f that negates f and fixes f^perp. Let A''=P_f A' P_f. This is an ordinary graph relabeling, so A'' is isomorphic to A'. It fixes the old matching of all non-leaf deleted occurrences, in the precise sense that for any such vertex v, P_f fixes v and restricts to an isomorphism from the v-deleted A' card to the v-deleted A'' card. No matching at either leaf is asserted after this relabeling.

The reflection P_f reverses the first invariant plane's switch; the full invisible space and common all-ones responses are unchanged, and the full resolvent difference from A to A'' is now k odot g/q. To check the diagonals also remain matched, on span(f,h) the original switch was precisely conjugation by the reflection negating f, and on the other invariant plane the unchanged diagonal differences are zero because k,g have disjoint supports. Equivalently the new resolvent difference just displayed has zero diagonal.

At a mixed h±k site v, reflection on g alone is a rank-one orthogonal conjugator from A to A'' fixing v, while the old card invisible spectrum is still simple as established above for this v. Hence every actual permutation of these matched cards has rank skew<=2. Its changed paired support is now exactly supp g. These sites have distinct full responses, even if the two unchanged leaf sites do not. As in the scalar case of the decoupling proof, the common coefficient 1/q gives a restriction of the signed g column in K on each compressed cycle. Any K vector supported in supp g is a multiple of g because evaluations at the pure f,h,k types force all other coefficients zero. Thus there is exactly one compressed even cycle with all g sites, of length at least four. The skew budget of one nonreal pair forces its actual cycle to have length four. This proves |supp g|=4, and symmetrically |supp k|=4. This argument does not use a global aligned rank-two theorem for A,A'' or assume its leaf cards can be matched by identity.

In both leaf cases orthogonality h^T k=h^T g=0 now gives equal sizes of the respective plus/minus mixed types, since h_u k_u is +1 on h+k, -1 on h-k and zero elsewhere (the actual row signs square to one). With total support of k equal to four and both mixed types nonempty, they must each have size one and the pure k class size two. The same holds for g.

## 3. Leaf deletions and an upper bound on the pure h class

Return to the original alignment A,A'. Fix any leaf site v. Its original changed paired support is exactly Y=supp h, with T-row ±h/p. All slopes there are distinct, regardless of repeated leaf profiles. Since K intersect R^Y=span(h) by the pure f,k,g coordinate tests, the one-coefficient compressed-cycle argument gives one even compressed cycle on all Y. Write H=|Y|; it is even and at least six. There is a single actual non-involutory cycle containing all Y. All four mixed h types are now singletons, so the pure h class has size H-4.

Choose the orthogonal involution Q negating span(h,g) and fixing span(f,k) and K^perp. Because the two invariant planes each switch by negation of either one of their orthogonal coordinate lines, this conjugates A to A'. It fixes e_v and has rank of motion two. On survivors any actual card permutation U is Q_0 B where B is an orthogonal commuting symmetry of the old card fixing its all-ones walk space. In contrast to the mixed-deletion case, B need not be symmetric: the q-only full invisible eigenvectors vanish at the leaf. The exact skew identity is

    U-U^T=(Q_0-I)B-B^T(Q_0-I)+(B-B^T).

We bound the third term. At each p-only pole the full invisible eigenline is nonzero at the leaf, so its invisible card dimension is zero by the apex extension equation. At a shared double pole the evaluation is nonzero as above, so its invisible card dimension is one. At a q-only pole the full invisible eigenline vanishes at the leaf and restricts to a nonzero invisible card eigenvector. The invisible card eigenspace can have dimension at most two: zero extension with gamma=0 has dimension at most one, and the apex scalar gamma is a single linear constraint. At any other eigenvalue the invisible card dimension is at most one, again by the apex equation. These arguments refer only to full invisible eigenvectors and remain valid when a full main eigenvalue equals a pole.

Hence each q-only pole contributes at most a two-dimensional skew range of B on its card invisible eigenspace. In the disjoint-root case there are two such poles, in the shared-root case only one. This gives

    rank(U-U^T)<=8   (disjoint roots),
    rank(U-U^T)<=6   (shared root).

The even compressed length H consequently satisfies H<=10 or H<=8 respectively (a single actual cycle of length at most 10 or 8 can supply the available nonreal pairs).

In the disjoint case H=10 is impossible. The actual cycle then has length exactly ten, exhausts rank skew eight, and all other cycles are fixed points/transpositions. Equality in the rank sum bound forces range(B-B^T) contained in range(U-U^T): the latter is contained in the sum of the three ranges in the displayed identity, whose dimension is at most eight. Also rank(B-B^T)=4 is necessary. Both q-only two-dimensional invisible card eigenspaces must therefore be present and carry nonzero skew maps, whose ranges equal those eigenspaces. They contain the restrictions of the two full q eigenvectors, spanning span(k,g), supported partly at the pure k,g sites outside Y. But the skew range of U is supported only on the ten-cycle Y, a contradiction.

In the shared-root case H=8 is excluded in exactly this way with rank six. At the unique q-only eigenvalue rank(B-B^T)=2, and its skew range contains its full invisible eigenvector (restricted to survivors). That eigenvector has nonzero k and g coefficients by the nonzero rank-two residue, hence nonzero coordinates at pure k,g sites outside Y; saturation into the skew range of the eight-cycle Y is impossible.

Thus H<=8 in the disjoint case, H<=6 in the shared case. Since H is even and at least six, this gives the claimed pure h class sizes and overall active-site bounds. The total active count is |supp f|+H+4, the last four being the two pure k and two pure g sites; h already includes the four mixed singletons.

## 4. Saturated cycle structure at the upper bound H=8

Only the disjoint-root case is relevant. Then every actual card permutation U at any leaf has an actual cycle containing the eight changed h sites, yielding at least three nonreal pairs. If rank(B-B^T)<=2, skew rank would be at most six, the cycle would be exactly eight on Y, and equality would saturate range(B-B^T) into skew range U. There must be a nonzero contribution of a q invisible eigenspace, including its full eigenline on k,g with nonzero pure k/g coordinates, contradiction as above. Consequently rank(B-B^T)=4 for every U and both q-root card invisible eigenspaces have dimension two and carry nonzero skew.

If the actual cycle is of length nine or ten, it consumes all four nonreal pairs and again equality saturates both full q eigenvectors into skew range U. Their combined support includes all four pure k/g sites outside Y. The cycle has at most two extra sites outside Y, contradiction. Thus the actual cycle has length exactly eight, with no migrations.

At most one more non-involutory cycle is possible. If there is one it has length three or four and skew rank reaches eight. Saturation into skew range U again forces the restrictions of both q eigenvectors, hence all four pure k/g sites, into the union of its nonreal cycles. Since the eight-cycle is exactly Y, the extra cycle must be a four-cycle on precisely those four pure sites. A triple cannot contain them all. If no additional non-involutory cycle exists, we do not infer saturation for rank six with a rank-four residual commutant. Both cases remain under investigation.

## 5. Attribution, audit and open boundary

The F5 signed projective core is from [Stanić's accepted manuscript](https://doi.org/10.26493/1855-3974.3666.43a), Theorem 4.3 and Figure 1. The [ProofAtlas research record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) already credits spectral-frame and multiplicity-excess routes; its full source is inaccessible, and priority on those methods is not claimed. Direct refreshed primary-source and registry queries on Dec 28 including the [Stanić manuscript](https://amc-journal.eu/index.php/amc/article/download/3666/2272) and open Problem P49 found no accepted resolution of the general conjecture or this exact F5 branch; a bounded search, not a priority guarantee.

Audit: the mixed-site projection test uses nonzero h,k or h,g evaluations and rank-four shared residue, not simple full adjacency spectrum. In the repeated-leaf branch the actual transposition applies to A' globally but card identity matching is used only at non-leaf sites, where the transposition fixes the deleted label. The new difference T=k odot g/q and its zero diagonal follow from genuine invariant-plane conjugation. The compressed sign-weighted lambda identity is used only for one rational coefficient; the two-plane mixed bound instead counts nonreal cycles, without invalid separation of two weighted rational terms. Gram orthogonality imposes mixed class size equality since row signs square to one. Leaf card residual skew is retained explicitly, with possible doubled invisible eigenspaces only at q-only roots; no assertion of simple invisible spectrum there. Saturation is used only when the actual rank meets the exact sum-of-ranks bound; the H=8 rank-six case with rank-four residual is left open. No restriction on exterior size or permutations of involutory collars. The F5 argument remains partial and general Kelly–Ulam remains open, with independent review absent.
