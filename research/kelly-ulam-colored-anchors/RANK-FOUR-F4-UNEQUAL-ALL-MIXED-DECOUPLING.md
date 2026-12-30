# All mixed omissions decouple the unequal-leaf F4 reflection

30 December 2026. Structural ordinary-deck result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In **every** remaining unequal-leaf 6e/5f branch, both mixed row types have at most one unseen simple invisible root. The actual card permutations at all their omissions, after the literal tiny-leaf realignment, are four-cycles on the four-site leaf and involutions elsewhere. Their two signed exterior correspondences force the rank-two discrepancy vector s to be an eigenvector of the exterior adjacency. Equivalently the original full invisible space splits into the active plane span(x,s) and its invariant two-dimensional complement; the full realigned resolvent discrepancy is scalar on the original rank-two dyad. In particular an odd mixed Gram overlap is impossible, and when the leaf-midpoint coupling vanishes the original two planes fully decouple. This holds for both unequal orientations, including 5f with no pure r type, without an exterior or graph-order bound. Self-audited, no independent review; not a resolution of either core or Kelly–Ulam.

## 1. Setup and the support of a high mixed unseen eigenvector

Use [the unequal-leaf quarter-turn theorem](RANK-FOUR-F4-TINY-LEAF-QUARTER-TURN.md) and its preceding support reduction. In the original invisible space K, the disjoint shores are L=span(x,y) and R=span(r,r'), where ||x||²=4, ||y||²=2, x,y are the large and tiny pure leaves, and r,r' are respectively the original opposite-shore directions coupled to them. The original discrepancy is x odot r+y odot r'. The literal swap of y realigns the second parent A_2=Q_x A Q_x with

    A_2-A=x odot s, s=r+epsilon y, epsilon in {-1,0,1}.

Write b(v) for the count of unseen simple invisible roots of A at an active omitted site v. The original cross block between L,R is invertible, so both shore projections of every invisible eigenspace are injective. A mixed omitted projection u in R sees at least two distinct invisible roots, and b(v)<=2. When b(v)=2, all four invisible roots are simple, with the cyclic subspace of u exactly two-dimensional. Call such a mixed omission high.

At a high mixed omission, normalize the harmless site sign to have r^T u=1, (r')^T u=sigma in {1,-1}. The visible plane is spanned by u and x+sigma y: its L component of A u is -(x+sigma y)/2, and it is independent of u. More explicitly the cyclic subspace span(u,A u) is invariant and has nonzero L projection. Its R projection of A u is parallel to u: the two-dimensional invariant subspace is spectral, and the high quadratic relation, comparing its L return, is not needed for this assertion if one first establishes the pure-shore property as follows.

At a high omission, let the two visible eigenvectors have R projections u_1,u_2 and L projections a_1,a_2. Their spectral components of u sum to u, so their L components cancel and lie on the same nonzero line. Since A u has L component -(x+sigma y)/2, the visible plane has L projections on span(x+sigma y). Likewise the two unseen eigenvectors each have R projection perpendicular to u, so their R projections lie on span(r-sigma r'). Orthogonality to the visible plane gives the unseen L projections on the orthogonal line to x+sigma y if the visible plane contains that pure L direction. To establish this last point without assuming shore invariance, note the unseen plane is spanned by two eigenvectors whose R projections lie along a single line. Thus a nonzero linear combination is pure L; its L direction is perpendicular to A u's L component, because it is perpendicular to A u. It is therefore a multiple of x-2sigma y. Similarly the visible plane has a nonzero pure R vector u. The R projections of all unseen eigenvectors lie on span(r-sigma r'), while their L projections may a priori have an additional component along x+sigma y. We rule that out directly using the invertible cross block and the midpoint below.

A simpler exact way to see that both planes split into pure shores is to use the invisible block's off-diagonal map. Let T=-D/2 restricted between R and L. Then T u=-(x+sigma y)/2. The pure L vector t=x-2sigma y in the unseen plane satisfies t perpendicular to T u, hence T^T t lies in the R line w=span(r-sigma r'). Both projected maps are nonzero. The cyclic span of t in the unseen plane is two-dimensional, because T^T t is nonzero. This alone need not imply its L component of A t is parallel to t; so for the support argument we instead retain the precise possible L projections and establish the required support using the actual f,g signs and the two unseen roots separately.

The pure L vector t=x-2sigma y belongs to the unseen plane, and pure R vector w=r-sigma r' is in its R projection. These two facts suffice for the rank-six saturation below, with one further check: the entire unseen plane together with x spans y and w. Indeed it contains t, so together with x it contains all L. Subtract the L projection from any unseen eigenvector with nonzero R projection to obtain w. For a lower bound on the support of an individual unseen eigenvector, it is enough that its R projection is a nonzero multiple of w, and its L projection is nonzero. We will use the combined support when both roots rotate, and a separate rank-four argument when only one root rotates.

The vector w is nonzero at every pure R type present and every mixed site of the opposite type, and zero at the high mixed type. It has at least three sites: in 6e both pure types and the other mixed type are present; in 5f the pure k type has even positive size and the other mixed type is nonempty. All these sites survive v.

## 2. Every high mixed omission has the same quarter-turn geometry

For the following argument it is useful to use the actual block-preserving residual instead of attempting to identify the individual unseen L projections more closely.

The exact scalar resolvent row at mixed v after realignment forces all four x sites into one actual permutation cycle C. Write U=q_x B for the actual survivor permutation, where q_x=Q_x on the card. Then

    rank(skew U)<=2+rank(skew B)<=6.

Every actual cycle of U is preserved by q_x: it is the identity off C and acts only on the x sites in C. Hence B=q_x U is block diagonal with respect to these same cycles, and its skew range is contained in the union of the non-involutory cycles of U. Any nonzero residual skew range contains at least one original unseen eigenvector, whose R projection is nonzero on all w sites.

First suppose rank(skew U)=6. Both rank bounds saturate, so rank(skew B)=4 and both unseen original eigenvectors lie in the skew range of U, denoted N. Saturation also puts x in N. By section 1 this implies y,w in N. Thus the full supports of x,y,w, at least nine sites, lie in the union of non-involutory cycles. Every vector of N sums to zero on every actual cycle, and on an even cycle sums to zero separately on its two parity classes.

If C has seven or eight sites, it accounts for all six skew dimensions, too few sites to include x,y,w. If C has length six, its four nonzero x entries must occur two per parity class, leaving one extra site in each parity. Neither extra may have a nonzero y or w coordinate, by the separate parity-zero constraints and disjoint supports of x,y,w. Thus all y,w sites, at least five, must fit into the only remaining three/four-cycle, impossible. If C has length five, its single extra site cannot have a nonzero y or w coordinate by the cycle-sum constraints, with the same contradiction on the other cycle.

Finally suppose C is an exact four-cycle on x. Saturation puts x in its quarter-turn plane and the reflection q_x makes B symmetric on that cycle. Hence the skew range of B has no x entries there. Since rank(skew B)=4 contains the entire unseen plane, which contains the pure L vector x-2sigma y, this is impossible. Thus rank six is excluded.

It remains to exclude rank four. If rank(skew B)=2, its rank bound with q_x saturates, so N contains x and the original unseen eigenvector phi at the unique rotating root. The R support of phi has at least three sites. If C has length five/six, no other non-involutory cycles are possible; its four x sites plus those three R sites cannot fit. Hence C is an exact four-cycle, and x in N forces B symmetric there. Thus phi has no x component. Its L projection is nonzero (cross-block injectivity), so both y sites and at least three R sites must lie in the remaining three/four-cycle, impossible. If rank(skew B)=0, the upper bound is already two.

If rank(skew B)=4, then its skew range contains the entire unseen plane, including the pure L vector x-2sigma y and a vector with R projection w. Since the skew range of B is supported on the union of U's non-involutory cycles, this requires all four x sites, both y sites and every w site to be in that union, at least nine sites. But rank four has union size at most eight. This also is impossible.

The even skew rank of U is therefore exactly two. The cycle C is exactly a four-cycle on x, with involutions elsewhere. If x is alternating around C, B has skew rank two supported on x, because q_x preserves its real eigenspace and is identity on its quarter-turn plane. This contradicts the nonzero R projection of an original unseen eigenvector in that residual skew range. Thus x is nonalternating and B is symmetric. The same full-degree equation as in the earlier low-omission proof applies. In particular C x=s_v z, C z=-s_v x with the single fixed full degree contrast z, and the exterior involution P_v has the same signed transfer relations as at low omissions.

This proves that **all mixed omissions**, both high and low a priori, have the established quarter-turn and signed correspondence. No assumption that every unseen eigenvector has a nonzero x component was used; the rank-four one-root and two-root cases were separated.

## 3. Opposite mixed signs force the exterior eigenvector

Use the notation of [the exterior moment proof](RANK-FOUR-F4-TINY-LEAF-EXTERIOR-MOMENTS.md). Let H be adjacency on the complement of X=supp x, K_ext=span(y,r,r'), and p=(A z)_ext/2, where z is the fixed degree contrast. The full vectors s,p have disjoint supports, ||p||²=||s||²-1, p^T ones=1. H preserves K_ext and its perpendicular complement, s belongs to K_ext and p belongs to its complement. For every mixed v,

    P_v s_-v=-s_v p_-v, P_v p_-v=-s_v s_-v,

with P_v an involutory automorphism of H-v. All statements of the previous moment proof therefore hold at both independent mixed types, even if one was classified as high before section 2. In particular

    Hs=alpha s+delta y,

where alpha is the integer first-moment ratio. The coefficient delta is also an integer, since Hs-alpha s is integral and y has entries ±1 on its two sites.

We show delta=0. Put F=(H-alpha I)p and let a_v=H e_v (zero at v). Deleting v gives

    (H-v)s_-v=alpha s_-v+delta y-s_v (a_v)_-v.

Apply P_v and use the signed correspondence. Since p_v=0, the exact survivor equality is

    F_-v=P_v (a_v)_-v+delta u_v,  u_v=-s_v P_v y.

Here u_v is a signed vector with one +1 and one -1 at two distinct survivor sites. The first summand is binary. At the two y sites before permutation, the omitted mixed column in H has entries (1-r'_v y_i)/2 because the original Hy action is b y-r' on the exterior. Therefore on the two u_v sites the first summand has values (1+tau_v u_v)/2, where tau_v=r'_v/s_v=±1. The F entries at these two sites are exactly

    1/2 + (delta+tau_v/2) u_v.

All other survivor F entries lie in {0,1}. Call an entry bad if it lies outside {0,1}. The full F vector is fixed for all mixed omissions.

If |delta|=1, the mixed type with tau_v of the same sign as delta has two bad survivor entries (values -1,2), while the opposite type has none (values 0,1). This is impossible because deleting one coordinate can remove at most one bad entry of the same full vector.

If |delta|>=2, both types have exactly two bad survivor entries, with sum one and absolute difference |2delta+tau_v|. The total number of bad entries of the full F vector is therefore either two (each mixed omission has a good F coordinate) or three (each mixed omission has a bad F coordinate). In the first case the same two bad values survive every mixed omission, so their absolute difference cannot vary. In the second choose one omitted site of either mixed type. The two remaining bad entries have sum one at each omission, so the F values of the two omitted sites are equal (subtract the two sum equations). Again the surviving two bad values have the same absolute difference. But |2delta+1| and |2delta-1| are different for nonzero integer delta. Contradiction.

This exhausts all nonzero integer delta. Thus

    Hs=alpha s, (H-alpha I)p=F in {0,1}^ext.

For the binary assertion, each coordinate of F survives some mixed omission (there are at least two), on which it is binary. Also F is perpendicular to K_ext. Every mixed full degree is d_H(v)+2=||F||²-F_v+2; all mixed sites, across both types, have at most two adjacent full degrees shared between the types.

## 4. Active plane and Gram parity

The active two-dimensional plane span(x,s) is invariant under A: the full action is

    A x=a x-2s, A s=alpha s-(||s||²/2)x,

from the circulant leaf and exterior eigenvector. Its orthogonal complement inside K is invariant as well. The realigned difference is x odot s, and Q_x negates the x line in this plane and fixes its complement, so its full resolvent difference is

    (Z I-A_2)^(-1)-(Z I-A)^(-1)
        = (x odot s)/[(Z-a)(Z-alpha)-||s||²].

The denominator follows by inversion of the two-by-two block with cross product ||s||²; no scalar assumption on the original rank-four discrepancy is made.

Put h=r^T r'. Since Hy=b y-r' on the exterior and ||y||²=2, symmetry and Hs=alpha s give

    2alpha epsilon = y^T Hs = (Hy)^T s
                         = 2b epsilon - h,
    h=2(b-alpha)epsilon.

Thus h is even, and if epsilon=0, then h=0. In that case r,r' are orthogonal, F_L has no off-diagonal coupling, and the exterior R projection of Hs=alpha r gives F_R r=alpha r. Symmetry in R gives F_R r' a multiple of r', so the original two planes span(x,r), span(y,r') are fully decoupled. Both orientations and the no-pure-r case are covered.

Finally a high mixed omission in fact cannot exist. If it did, its projected u in R has nonzero projection onto s (s^T u=1 after harmless sign normalization) and zero pairing with x, so it sees both distinct roots of the active invariant plane. It also has nonzero projection onto the other invariant plane: if epsilon is nonzero, u cannot be a multiple of s since u is supported on R but s has a nonzero tiny-leaf component; if epsilon=0, r^T r'=0 and (r')^T u=sigma is nonzero. In either case it cannot lie in span(x,s). At a high omission all four invisible roots are distinct, so this second plane contributes at least one additional visible root. That contradicts the high two-visible-root hypothesis.

Accordingly every mixed omission has b(v)<=1 (including the types for which the original low-omission theorem alone did not give this). All the alternating-line and exterior transfer constraints from the previous work now apply to both mixed types simultaneously.

## 5. Audit and scope

The support proof for a high unseen plane uses the pure-L direction obtained by canceling the R components of its two eigenvectors, not an unjustified assertion that both individual L projections lie on that direction. For rank six both original unseen eigenvectors are retained by saturation, so together with x they span the pure y and w directions. At rank four the single-rotation case uses only the earlier one-root saturation argument, and the two-rotation case uses the combined support. The residual is block diagonal across actual cycles since x is entirely on one of them, including any unchanged participants. The parity tests on six-cycles use that x has four signed nonzero coordinates while y,w are disjoint from it. The final contradiction uses only both actual mixed signed correspondences and integrality of a fixed exterior residual, not fictitious full exterior automorphisms. The active plane conclusion does not assume that the other invisible roots are simple unless analyzing a high omission.

Underlying [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas earlier low-corank work](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof inaccessible), [Dufresne et al. invariant-theoretic review](https://arxiv.org/abs/2604.16567) and [Shabbir GM-switching note](https://amessbee.github.io/reconstruct/) (author summary accessible, full linked source unavailable) credited. [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed abstract remains accessible but full preprint unavailable; this branch has a repeated walk-response pair, outside that advertised scope. No exact earlier all-mixed decoupling proof located in bounded review. Self-audited only, no priority claim. Both unequal-leaf cores and unrestricted reconstruction remain open; retain on research.
