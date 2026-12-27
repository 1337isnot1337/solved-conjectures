# Rank-two ambiguities localize to a single projective response class

**27 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Strengthens the preceding [RANK-TWO-RESOLVENT-DIRECTION-BOUNDS.md](RANK-TWO-RESOLVENT-DIRECTION-BOUNDS.md). The new ingredient is the positive-half-plane boundary count below, which actually excludes the noncollinear case of that note. Self-audited; no independent review or formal verification; general conjecture unresolved.

## 1. A mutual three-point-line lemma

Let X,Y be nonempty finite sets of distinct points of the real plane, all strictly on one side of a line through the origin. View that side as the positive-first-coordinate half-plane after a linear coordinate change. Suppose:

- For every x in X, every line parallel to x which meets Y contains at least three points of Y.
- For every y in Y, every line parallel to y which meets X contains at least three points of X.

Then **both X and Y lie on one and the same line through the origin**.

Proof. If either support is collinear, then every vector-direction from the other support has to parallel that support's affine line: any line of another direction through a support point would meet it only once. The other support hence lies on a line through the origin parallel to the given affine line. Apply the same argument in reverse to the other (now collinear) support. This forces the original support onto that very line through the origin. A one- or two-point support cannot satisfy the hypotheses, so the lines used here are well-defined.

Assume instead both hulls are nondegenerate polygons. Let k_X,k_Y be the respective numbers of distinct projective directions of the support points. Both are at least two; points of only one projective direction are necessarily collinear.

We make a sharper count than simply counting all boundary sites. Write P=conv(Y). Because all Y have positive first coordinate, P is contained strictly in that open half-plane and the origin lies outside P. There are exactly two extreme slopes among Y, a smallest and a largest (they are different). The two rays of these slopes intersect P in either a vertex or an entire edge. Consequently there are at most four polygon vertices on these two rays and at most two polygon edges parallel to a ray containing that edge, i.e. lying on a line through the origin. Call the latter edges radial.

For every direction supplied by X, the two supporting lines of P parallel to that direction contain at least three Y-points each. Each is a nontrivial polygon edge. Different projective directions yield distinct pairs of edges. Hence there are 2 k_X such edges, at least

```math
m=2 k_X-2
```

of them nonradial (use all nonradial edges of this selected collection if there are more). Each nonradial edge has at least one support point in its relative interior which is not on an extreme ray. Relative interiors of distinct edges are disjoint. The union of the endpoints of m distinct polygon edges has at least m polygon vertices, even if the edges are consecutive or exhaust the polygon. Of these, at most four are on extreme rays. In total there are at least 2m-4 distinct boundary support points not on the extreme rays.

Every nonextreme ray from the origin contains **at most two boundary points of P**. Indeed its intersection with the convex polygon is an interval, and if that interval lay in the boundary along a segment then its line through the origin would support P and hence be an extreme slope. Otherwise only the two endpoints can be boundary points. The number of nonextreme support directions is k_Y-2. Therefore

```math
2(k_Y-2)\ge 2m-4\ge4k_X-8,
\qquad k_Y\ge2k_X-2 .
```

Reverse X and Y to get k_X>=2k_Y-2. Combining these yields k_X<=2 and k_Y<=2, so both must equal two.

But a support Y on two distinct lines through the origin cannot have the stated three-point-line property in **any** nonzero direction. If the direction is different from both lines, each parallel line meets Y in at most two points. If it agrees with one line, take a Y-point on the other line; the parallel line through it misses the first line and meets the second line only at that point. Both cases contradict the hypothesis. This proves the lemma.

No lattice assumption, convex-position assumption, sign constraint or equal-weight assumption was used. The open-half-plane hypothesis is essential to this particular boundary argument; it ensures positive slopes are consistently ordered, and only the two tangent ray directions can hold radial boundary segments.

## 2. Passage from rational functions to the lemma

In the persistent colored response setting, each full b_i has a positive all-ones component at sufficiently large common-diagonal positive evaluation, since E=(zI-A)^{-1}=z^{-1}I+O(z^{-2}). For any finite support sets choose a generic nearby real evaluation of the independent color potentials retaining positivity, avoiding poles and zeros of relevant nonzero rational weights, preserving distinct points within each color and all distinctions between projective directions. Such an evaluation exists: each failure excluded is the zero locus of a nonzero polynomial after clearing denominators, and a finite union has empty interior.

Choose a generic real linear projection into the plane close to a map with first coordinate the ones observation. It can preserve positivity, distinguish the finite distinct points, and keep every pair of distinct projective directions distinct. These are finitely many nonvanishing conditions on the projection and are possible even if the original vector dimension is one (then there are no nonzero wedges to preserve, and an injective map on the line suffices). In larger dimension the failure sets are proper algebraic subsets; the open positivity requirement is compatible by proximity.

For exact zero line sums and zero vector first moments of nonzero weights on a support, the corresponding relations survive projection, including any mergers of groups. Every projected line that meets the support must therefore carry at least three support points: if there is one point then its weight cannot sum to zero, and if there are two distinct points then zero sum and zero first moment force both weights zero. This is the hypothesis of section 1. The lemma then forces all points of both supports to have the same projective direction after projection. By preservation of all nonzero wedges it forces the same conclusion over the original rational function field.

This use of a sufficiently large real evaluation is not a generic numerical guess about the graph; the exclusions and identities are exact algebraic ones.

## 3. Rank-two localization and an improved reconstruction criterion

Use the setup of RANK-TWO-RESOLVENT-DIRECTION-BOUNDS. Assume all full b distinct within colors and let T=E'-E be the rank-two full resolvent difference coming from a nonzero rank-two adjacency ambiguity. It has the field-valued disjoint factorization T=fg^T+gf^T, with supports X,Y, and the deck provides

```math
\sum_{i\in P}T_{vi}=0,\qquad \sum_{i\in P}b_i T_{vi}=0
```

for every identified omitted vertex and its survivor projection group P. For each color pair c,d such that X_c and Y_d are nonempty, divide the row equations by f_v on X_c and by g_v on Y_d. They are mutual zero line sums and first moments of the respective opposite support portions. Applying sections 1–2 to that pair of portions forces all their b columns to have a common projective direction. This also rules out c!=d, since different persistent colors have nonproportional b by their leading distinct color-indicator coordinates on the common diagonal. Thus both supports are in one color, and now applying the same lemma to the entire supports proves that all X union Y is contained in one **projective response class C** (within that color). Neither separated-support hulls nor bounded direction multiplicities are assumed.

Consequently T has identically zero rows and columns outside C. The reachable-space argument of RANK-TWO-RESOLVENT-DIRECTION-BOUNDS localizes to C, not merely to a color: for U=range(Delta), T(z)=E'(z) Delta E(z) gives P_notC E'(z) Delta=0 for every nonsingular common-diagonal z. Its coefficients give (A')^k U supported on C for all k. The resulting invariant cyclic space W is also A-invariant, equals the A-generated cyclic space of U, and is contained in K because its support is in the same color and BA=BD-V. Thus any rank-two switch requires an invisible invariant subspace of dimension at least two **supported within one projective class**.

Moreover each factor support has at least three sites from its mutually vanishing moments, so C contains at least six vertices. If U is invariant under A (automatic whenever dim(K intersect coordinate-C)<=2), then U is spanned by the two constant signed disjoint factors of Delta, and T is a nonzero rational scalar times their symmetric cross-product, by its zero diagonal. Thus the moment weights on either support are +/-1 up to a common scalar, and zero sum makes each support size even; each has at least four vertices. In this case C must contain at least eight vertices.

The following sufficient tests follow immediately:

1. If dim K<=2 and no projective response class has six or more vertices, every graph with the same complete colored deck must coincide under the recovered fingerprint labeling. In fact the next stronger criterion applies in the whole dim K<=2 setting.
2. If dim K<=2 and every projective response class has at most seven vertices, reconstruct: a rank-two difference would have U=K and localize W to a single class, so U is invariant and the class would have to contain at least eight vertices.
3. Independently of total residual dimension, a nonzero rank-two difference is impossible if each projective class has dim(K intersect coordinate-C)<2, or if each has dim(K intersect coordinate-C)<=2 and cardinality at most seven.

These are structural rank-two exclusions, not an assertion that the actual difference has rank at most two in general. In particular the ordinary-deck case still depends on the persistent coloring and distinct full responses; the monochromatic observation is scalar, so every response can have one projective direction and this argument need not reduce that case. A common-direction ambiguity in a large enough projective class is not excluded.

## 4. Prior art and self-audit

Classical finite point-set tomography and signed line-sum switching components have an extensive literature, e.g. [Stolk–Batenburg 2010](https://homepages.cwi.nl/~kbatenbu/papers/stolkba_sidma_2010.pdf). [Dufresne et al. 2026](https://arxiv.org/pdf/2604.16567) and [Aravind–Monikandan 2026](https://arxiv.org/pdf/2601.00620) address other reconstruction approaches and leave the general conjecture open. The distinctive combined step here is the mutual *three*-point directional-line condition, the count of nonextreme radial directions using polygon boundary multiplicity at most two, and application to full resolvent differences via the actual-deck-derived first moments. Targeted searches of graph reconstruction and tomography support conditions found related techniques but no exact prior statement of this result; priority remains uncertain.

Audit: count only selected polygon edges whose supporting lines have at least three actual support points; two parallel extreme lines are distinct because the polygon is nondegenerate. At most two selected edges can be radial, for a supporting line through the origin must be extremal in the positive half-plane. Nonradial relative interior points cannot be on an extreme ray; the endpoint count subtracts at most four extreme-ray vertices, not all points on those rays. Nonextreme rays meet the polygon boundary in at most two points. If the lower bound 2m-4 is negative the resulting inequality still holds. The mutual inequalities force k_X=k_Y=2 in the noncollinear case, which is contradicted separately, not by a presumed strict inequality. Field specialization preserves membership identities on exact lines and all finitely many nonproportional direction pairs; merged groups carry zero total weight and zero first moment. All set distinctness assumptions follow within each fixed color, and after color localization within the common color. At the invariant-space step C need not itself be an A-invariant coordinate space; only the particular cyclic space W is proved invariant. The cardinality-eight conclusion uses invariant U, not merely rank two. Higher-rank ambiguities, repeated full b and large projective classes remain open. Keep this proof on research pending independent review and a consolidated publication decision.
