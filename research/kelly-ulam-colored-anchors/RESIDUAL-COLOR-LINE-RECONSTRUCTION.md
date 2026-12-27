# Reconstruction with at most one invariant invisible line per color

**27 December 2026 research theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** This closes the entire one-invisible-line-per-color switching case left in [RESIDUAL-COLOR-PENCIL-SWITCHING.md](RESIDUAL-COLOR-PENCIL-SWITCHING.md) and [RESIDUAL-CARD-SIGN-LOCKS.md](RESIDUAL-CARD-SIGN-LOCKS.md). There is no longer any extra binary-lock connectivity, support-size, matching, or direction-rank hypothesis within that case. General Kelly–Ulam remains open. The present argument is self-audited only; independent review and formal verification are absent. Priority is not established.

## 1. Statement and precise ordinary-deck application

Let A be the adjacency matrix of a finite vertex-colored simple graph on m>=3 vertices. The colors are fixed labels, retained on surviving vertices under deletion. Write P_c for the diagonal coordinate projection onto color c, V for the matrix of all color-indicator rows together with the ones row, and

```math
D(x)=\sum_c x_cP_c,\qquad
E(x)=(D(x)-A)^{-1},\qquad B(x)=VE(x).
```

All x_c are independent variables. Define the common invisible subspace of the full multivariate response to mean the **constant-coordinate** real vector space

```math
K=\{h\in\mathbb R^m:B(x)h=0\text{ identically in }x\}.
```

Equivalently it is the nullspace of the stack of all coefficient rows of det(D-A)B. This is not the nullspace of B over the rational-function field.

**Theorem.** Suppose K is invariant under every P_c and dim(P_c K)<=1 for every color c. Then the graph is determined up to color-preserving isomorphism by its complete vertex-colored vertex-deletion deck. There is no bound on its order, color-class sizes, total invisible dimension, or sizes of the supports of the invisible lines.

In the ordinary uncolored Kelly–Ulam campaign, the application is to the complete recognized clean hidden subdeck: the bare 2-core and exterior forest inventory are recognized; the nonempty rooted-forest anchor types give persistent distinct labels at the surviving anchors X; every hidden-site deletion in Y is clean (the raw 2-core loses exactly the omitted hidden vertex and the anchor forest inventory is unchanged). In that model the color of a hidden vertex is its incidence pattern to X, visible in each selected ordinary card, and the selected cards give exactly the full colored deck of the hidden induced graph. The theorem reconstructs that hidden graph preserving its incidence to X and hence the complete decorated graph. It makes no claim that these ordinary-deck recognition hypotheses hold universally. The A in the theorem is the hidden adjacency, not a presumed full graph adjacency.

## 2. The known multivariate data and the only putative ambiguity

We recall the extraction here to specify exactly what a common colored deck implies. The color multiplicities in the full graph are recoverable by summing the card color counts and dividing by m-1; each card has a known omitted color. The corresponding card determinant and aggregate response are

```math
p_v(x)=\det(D_{-v}(x)-A_{-v}),\qquad
F_v(x)=V_{-v}(D_{-v}(x)-A_{-v})^{-1}V_{-v}^T.
```

They are actual paired card data. Put p=det(D-A), F=VEV^T, H=pF. The unweighted specialization x_c=z gives the full hidden graph's characteristic and complement characteristic polynomials by [Hagos 2000, Theorem 3.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/) (or classical Tutte reconstructibility from the ordinary subdeck). Thus the ones-row diagonal of F on that specialization is known by the determinant lemma. The matrix card derivative

```math
(pF)'=\sum_v p_v F_v
```

on that specialization determines H up to a constant matrix. As proved in [CARD-TRANSFER-DERIVATIVE.md](CARD-TRANSFER-DERIVATIVE.md), all constants are recovered: H-pF_v is rank one, has leading term z^(m-1)(Ve_v)(Ve_v)^T, and its ones diagonal is known. Comparing the coefficient of z^(m-1) in its diagonal rank-one equations for two cards whose omitted sites differ in a given binary row determines that row's unknown mixed constant. A constant binary row is a known multiple of the ones row. The full last column then determines H by rank one.

The multivariate identities from [COLOR-PENCIL-TRANSFER.md](COLOR-PENCIL-TRANSFER.md) are

```math
\partial_{x_c}p=\sum_{v\in c}p_v,
\qquad\partial_{x_c}H=\sum_{v\in c}p_vF_v .
```

They follow from the determinant derivative, the inverse derivative, and the principal-deletion resolvent formula. Integrate these polynomial derivatives with p(0),H(0) known from the common-diagonal specialization. Hence the full multivariate p,F are known. For each card occurrence the data determine

```math
a_v=E_{vv}=p_v/p,\qquad
b_vb_v^T=a_v(F-F_v),\quad b_v=VEe_v .
```

The rational square root of the last diagonal has the unique sign with leading +1/z on x_c=z at infinity. This extracts the entire vector b_v from its last column. Consequently the whole paired fingerprint inventory (color,b_v,a_v) is known, one indexed occurrence per actual card. Label all full coordinates by these occurrences, in an arbitrary fixed order within duplicate classes. Every graph realizing the same deck has a corresponding assignment of its coordinates and shares p, the exact b_v columns of B, the a_v diagonals, and the color projections in that assignment. The original color-matrix V is therefore known.

As in [RESIDUAL-COLOR-PENCIL-SWITCHING.md](RESIDUAL-COLOR-PENCIL-SWITCHING.md), the coefficient equation

```math
(pB)A=(pB)D-pV
```

determines the action of A on L=K-perp. Since every P_c preserves K, D preserves K; V kills K by the common-diagonal leading term. For h in K the row equation BA=BD-V gives BAh=0, hence A preserves K, and by symmetry A and D both preserve L. The known determinant on L divides p, giving the determinant of D-A on K.

The nonzero K_c=P_c K are orthogonal one-dimensional spaces. Choose an oriented unit basis u_c for each of them, supported in its own color and of zero coordinate sum. Let S denote A restricted to K in that basis, and T the graph on these residual colors whose edges are the nonzero off-diagonal entries of S. The residual determinant is

```math
p_K(x)=\det(\operatorname{diag}(x_c)-S).
```

Its coefficients give all corresponding principal minors of S. The symmetric principal-minor theorem of [Engel–Schneider 1980, Theorem 3.5](https://people.math.wisc.edu/hans/paper_archive/scanned_papers/hs062.pdf) gives S'=QSQ for any other compatible realization, where Q is diagonal with signs q_c=+/-1. One may also prove the symmetric special case by recovering absolute entries from two-site minors and cycle sign products from chordless-cycle minors. Lift Q to the full orthogonal map U_Q equal to identity on L and multiplication by q_c on each line u_c. Every possible ordinary deck mate A' is therefore U_Q A U_Q. This is the only ambiguity requiring elimination; it is not yet a permutation in general.

## 3. Opposite large-support signs would give mutual zero line sums

Let c,d be distinct residual colors in the same connected component of T. Suppose both u_c and u_d have support size greater than two. We show a same-deck candidate cannot have q_c q_d=-1.

First, in either such color, every full response b_v is individually distinct: if b_v=b_w, then e_v-e_w belongs to K, and the leading color-indicator entries force the same color. For distinct v,w their difference is a two-site vector, so it cannot lie in that color's one-dimensional line of support size greater than two. In particular, the ordinary card omitting any vertex v in c (or d) must be matched to the same omitted full-coordinate occurrence in every deck mate. This does not require any individual surviving vertex labels in that card.

Write E_L for the resolvent on L extended by zero on K, and R=(diag(x_c)-S)^(-1) for the residual resolvent. For v in the support of u_c and i in color d, in the two full candidates we respectively have

```math
E_{vi}=(E_L)_{vi}+(u_c)_v(u_d)_i R_{cd},
\qquad E'_{vi}=(E_L)_{vi}-(u_c)_v(u_d)_i R_{cd}.
```

Their ordinary clean cards omitting this v are color-isomorphic, so the multisets of surviving individual response columns in color d agree. By the principal-deletion formula the respective columns in card-coordinate order may be represented using the full coordinates as

```math
c_i=b_i-b_v E_{vi}/a_v,
\qquad c'_i=b_i-b_v E'_{vi}/a_v.
```

Project these response vectors to the quotient by the one-dimensional function-field span of b_v. Each map takes the same full occurrence i to the projection of b_i. Thus the actual card isomorphism preserves the projection groups. Summing the two multisets of columns within any group P in color d yields

```math
0=\frac{2b_v}{a_v}(u_c)_v R_{cd}\sum_{i\in P}(u_d)_i .
```

Here b_v is nonzero (its ones response starts +1/z), a_v is nonzero, and (u_c)_v is nonzero by choice. Also R_cd is nonzero as a rational function: choose a shortest chordless path from c to d in T and expand R in independent variables y_c=1/x_c. The monomial which is the product of y over the path vertices has a single contribution to the cd entry, the product of the nonzero path edge weights, since the induced path has exactly one walk from c to d visiting those vertices once. The distinct variables avoid cancellation from other paths.

Therefore every such projection group has zero sum of the u_d weights. Discarding the zero weights gives a signed finite point measure on the distinct support points b_i (i in supp u_d), with zero sums on all affine lines parallel to b_v. This holds for **every** v in supp u_c. Reversing c,d gives the corresponding condition on the support points of u_c, along every direction from the support of u_d.

This is stronger than the earlier one-sided direction-packing constraints. The two directions of ordinary-card comparison are both essential in the next step.

## 4. A planar geometric impossibility lemma

Here is the elementary geometric obstruction.

**Lemma (mutual separated-cone line sums).** Let X,Y be finite nonempty sets of distinct nonzero points in the real plane, each with a nonzero real weight at every point. Fix 0<eta<1 and suppose

```math
X\subset\{(a,b):a>0,\ |b|<\eta a\},
\quad
Y\subset\{(a,b):b>0,\ |a|<\eta b\}.
```

Then the following two properties cannot both hold:

1. The signed weights on Y sum to zero on every affine line parallel to any point of X (viewed as a direction vector).
2. The signed weights on X sum to zero on every affine line parallel to any point of Y.

**Proof.** Write k_X,k_Y for the counts of distinct radial directions from the origin among X,Y respectively. Because each lies in a pointed cone, a radial direction is unambiguously oriented in that cone.

We first show property 1 implies k_Y>=k_X+1. If conv(Y) is a point the property is already impossible, since its weight is nonzero. If conv(Y) is a segment, every permissible line direction must be parallel to the segment (a line in any other direction through a support point meets the support only once), so k_X=1. The segment direction is in the horizontal cone, whereas its endpoints lie in the vertical cone. Their radial directions are different: two distinct collinear-through-origin endpoints in that vertical cone would have difference parallel to the vertical cone, not to a horizontal-cone line. Thus k_Y>=2.

If conv(Y) is a polygon with nonempty interior, every distinct direction from X supplies two parallel supporting lines to this polygon. Both supporting faces contain at least two points of Y, since a supporting line through a single nonzero-weight point cannot have zero line sum. Thus each has a nondegenerate edge of the polygon. In counterclockwise boundary orientation, one of these parallel edges has positive horizontal component, and its direction lies in the horizontal cone. Consequently there are at least k_X edges in that cone.

The oriented edge angles of a convex polygon in counterclockwise order are cyclically increasing (take its extreme vertices, omitting collinear intermediate points). Edges with directions in the horizontal cone, an angular interval of width less than pi, therefore occur in one contiguous boundary chain. This chain contains at least k_X edges and at least k_X+1 successive extreme vertices of conv(Y), all in Y.

Along an edge p to p+t of this chain, p is in the vertical cone and the edge vector t is in the horizontal cone. The determinant

```math
\det(p,p+t)=p_a t_b-p_b t_a
< (\eta^2-1)p_b t_a<0 .
```

Both endpoints have positive vertical coordinate. The ratio a/b at the next endpoint is strictly greater than that at the preceding one. Thus all chain vertices have distinct radial directions, proving k_Y>=k_X+1. (This also shows directly that the chain cannot wrap around to its starting vertex.)

By reversing the roles and interchanging the two axes, property 2 gives k_X>=k_Y+1, a contradiction. QED.

This lemma only uses finite sets and real signed weights, not lattice convexity of the support or generic directions. The supporting-edge observation is standard in geometric/discrete tomography; the mutual cone comparison is the ingredient needed here.

## 5. Apply the lemma to the exact rational response points

Return to the two putative opposite-sign supports from section 3. Their full response vectors lie in a real rational function space with labeled components, including the c and d color-indicator rows. On the unweighted common diagonal x_e=z at positive infinity, each response satisfies

```math
b_v(z,\ldots,z)=Ve_v/z+O(z^{-2}).
```

For v in color c, the two components corresponding to the c,d indicator rows have leading terms (1/z,0); for v in color d they have leading terms (0,1/z). Thus for sufficiently large positive z these two-coordinate projections lie respectively in two strict separated cones as in section 4, for example eta=1/3.

There is a technical distinction between equality over the function field and actual numerical projection. Handle it as an exact existence argument, not a numerical evaluation test:

- The full vector functions are rational and distinct on each larger support. Choose a point of the real x variables in a sufficiently small open neighborhood of this common-diagonal value at which the full vectors in each support remain distinct. This is possible because finitely many nonzero numerator polynomials cannot vanish throughout an open neighborhood, and the full resolvent denominators there can be kept nonzero. Both strict cone conditions in the two chosen components remain true by continuity.
- If the two-coordinate extraction happens to merge distinct full vectors, perturb that linear map to a map into R^2 by an arbitrarily small amount. Finitely many nonzero differences must remain nonzero under it; each forbidden condition defines a proper linear subspace of the space of linear maps. Their finite union has empty interior. Choose the map outside this union while maintaining the strict cone conditions on the finitely many points. This yields distinct nonzero projected points within each support, with their original nonzero real weights.
- Every original function-field line group from section 3 still maps into a real affine line in the projected direction: collinearity identities specialize because all vectors are defined, and their direction vector has a nonzero image. Individual line groups retain their zero weight sums. Distinct groups may merge onto a single projected line, but the sum of finitely many zero sums is zero. Therefore *every* resulting parallel line in the projected finite point sets has zero signed weight whenever required by section 3.

The resulting X,Y obey precisely the mutually contradictory conditions of section 4. This excludes q_c q_d=-1 for any two residual colors of support greater than two in the same residual support component. It does not require a comparison between the coefficient-space rank and function-field rank, an injective coordinate projection fixed in advance, or a large number of distinct source directions.

## 6. Finish the theorem

For each connected component of T, all the signs on its larger-than-two-support colors are now equal. Multiplying all signs on an entire component by -1 leaves S'=QSQ unchanged. Choose this harmless common reversal so that every larger-support color has sign +1. Components with no such colors may be left unchanged.

Any remaining sign -1 acts on a line with exactly two nonzero coordinates: the unit vector on a zero-sum two-coordinate line is (e_i-e_j)/sqrt(2) up to its orientation, and the orthogonal reflection reversing this line and fixing its complement is exactly the transposition of i,j. The sites belong to the same color. These transpositions on distinct residual colors act on disjoint coordinate sets and preserve every original boundary incidence row. Hence U_Q with the adjusted signs is an actual color-preserving permutation matrix taking A to A'. Every ordinary deck realization is therefore isomorphic. This proves the theorem.

In particular the former binary-lock and individual-card direction-packing hypotheses of [RESIDUAL-CARD-SIGN-LOCKS.md](RESIDUAL-CARD-SIGN-LOCKS.md) are no longer required when the common invisible subspace is color-invariant and has at most one line per color. Higher-dimensional color residuals and non-color-invariant common kernels remain genuine gaps. The ordinary-card extraction and persistent-label assumptions also remain. No universal reconstruction or universal Godsil–McKay-deck separation assertion follows.

## 7. Prior art, current status and audit

Earlier essential ingredients are explicitly credited: [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/) for the unweighted generalized polynomial reconstruction; [Engel–Schneider 1980](https://people.math.wisc.edu/hans/paper_archive/scanned_papers/hs062.pdf) for principal-minor diagonal sign similarity; [Weinstein 1975, Lemma 5 and Theorems 8–10](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf) for earlier colored-graph reconstruction, including small color classes and rigid class reductions; [Lu 2026, arXiv:2611.01838v1](https://arxiv.org/html/2611.01838v1) for adjacency–degree lattices and index-two switching; [Stolk–Batenburg 2010, Section 2](https://homepages.cwi.nl/~kbatenbu/papers/stolkba_sidma_2010.pdf) for classical zero-line-sum switching components, and Gardner–Gritzmann 1997 [DOI](https://doi.org/10.1090/S0002-9947-97-01741-8) for geometric X-ray reconstruction. [Mudassir Shabbir, August 2026 working note](https://amessbee.github.io/reconstruct/) studies ordinary-deck separation of Godsil–McKay switches but describes only partial criteria. The present theorem is a particular color-pencil residual family, not that general assertion. Bounded direct searches on 27 December for mutual switching-component constraints, multivariate colored deck reconstruction and related formal repositories did not locate the precise theorem. Priority remains uncertain.

The exact target remains open as far as verified sources establish. [Zinchenko, arXiv:2611.13728v1, Theorem 1.1](https://arxiv.org/html/2611.13728v1) covers only graphs with two distinct ordinary card types. The [Schlesinger Lean project](https://github.com/SamuelSchlesinger/reconstruction-conjecture/blob/main/README.md) still describes the general conjecture as open and proves restricted results. Earlier purported resolutions are not treated as verified merely by their titles. In particular the directly read [Tadayyonfar–Ashrafi 2017, arXiv:1712.10322v1](https://arxiv.org/pdf/1712.10322), Theorem 2.4, begins by equating numbers of paths through specified surviving vertex labels between isomorphic unlabelled cards. This does not follow from card isomorphism. Concrete failure of that step: take two copies of C4, pair omitted vertices by a permutation swapping adjacent vertices 1,2 and fixing 3,4. Every deletion gives P3, yet for i=1,j=3 the surviving vertex 3 has degree two after deleting vertex 1 in the first graph and degree one after deleting its paired vertex 2 in the second. Thus the claimed equality for l=1 at their proof's first step fails for a permitted deck pairing. This identifies a gap in that preprint, not a counterexample to Kelly–Ulam. A separate April 2026 Wang ordered-feature-sequence preprint (DOI 10.5281/zenodo.19642359) surfaced; its Zenodo record and API were inaccessible in this pass, and the abstract alone cannot validate its general claim. No claim to exhaustive review of that manuscript or all repository history is made.

Self-audit of the new closure:
- The actual full column labels are paired by deletion occurrence. Full fingerprints can be repeated in support-two colors, but neither direction of the mutual argument uses such a deletion; larger supports have provably unique columns.
- Residual sign similarity acts only on K, and K's color-invariance is an explicit hypothesis and a computable test. Independent color variables are used both for principal minors and nonzero R_cd along any residual connected pair; the nonzero claim is not made for a fixed spectral value.
- The line-sum equality is a consequence of an actual color-isomorphism of the corresponding ordinary cards, not merely of equal aggregate spectral data. Projection groups and their multiplicities are preserved. Discard only zero weights in the finite signed measures.
- Numerical specialization is only an existence step using open conditions and finitely many nonzero polynomial differences. All zero-line identities survive every defined specialization and linear projection; groups can merge harmlessly. The planar point sets are chosen injective within their supports, so no resulting nonzero measure is lost.
- The convex-hull proof includes degenerate hulls. Every prescribed direction supplies both supporting edges in the nondegenerate case; the monotone chain of positively oriented edges lies in one cone. Its radial directions are strictly distinct, yielding the incompatible additive-one inequalities, not just a weak counting bound.
- Final simultaneous sign reversal on one connected residual component changes no S entry, including the diagonal. A two-site zero-sum reflection is exactly a same-color transposition. No larger-support reflection is claimed to be a permutation; their signs have been eliminated instead.

Result: a precise sufficient reconstruction theorem for a whole residual pencil class with unbounded invisible dimension and color sizes. Keep on research pending independent mathematical review, consolidation, and the required publication checks. It is not a general conjecture resolution.
