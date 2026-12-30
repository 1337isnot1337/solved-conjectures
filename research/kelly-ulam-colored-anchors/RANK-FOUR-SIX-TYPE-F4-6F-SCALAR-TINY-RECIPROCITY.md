# Three matched labels suffice for scalar 6f reciprocity

30 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The last scalar configurations of the proper six-type discrepancy 6f (one signed support of size two and the other of size four) reconstruct. The small-support transposition reduces them to a scalar rank-two dyad switch with two four-site supports, but only three omissions from one of these supports are guaranteed to remain aligned. A two-sided interpolation refinement of the paired-fingerprint reciprocity argument proves that three matched labels suffice. With the earlier both-four exclusion, **the entire scalar 6f branch is closed**. The exceptional nonscalar three-root 6f case remains open. Full graph order and exterior arbitrary. Self-audited, no independent review or priority claim.

## 1. Tiny-support realignment with overlapping orthogonal planes

Use [the scalar 6f pencil dichotomy](RANK-FOUR-SIX-TYPE-F4-6F-PENCIL-DICHOTOMY.md), [signed support bound](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-SUPPORT.md), and [both-four exclusion](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-BOTH-FOUR-CLOSURE.md). Assume the common scalar pencil T=D/p. In the original six types g,k,h-k,h+g,f,f+k with respective positive unsigned sizes a,b,m,n,e,j, the scalar condition gives a e=n j. Let x be the large signed vector (f or g, squared norm four) and y the other, of squared norm two. They have disjoint supports and each annihilates ones.

If x=f, the tiny g-support has a=n=1 and the f-support has e=j=2. The scalar orthogonal R basis is h_0=h-g/2 and k_0=k-f/2. If x=g instead, e=j=1 and a=n=2, with the same halves in those definitions. In either orientation write r_0 for h_0 when x=f, or k_0 when x=g. The midpoint satisfies F x=a_x x+xi y since F preserves L=span(f,g), and

    A x=a_x x+xi y-2 r_0.

The transposition of the two opposite-signed y sites is the literal reflection Q_y. Realign only the second parent by this transposition. Then

    A''=Q_y A' Q_y=Q_x A Q_x,
    D''=A''-A=x odot l,       l=r_0-(xi/2)y.

The last formula follows from reversing the orthogonal component of A x under Q_x; it uses ||x||²=4. In particular l is perpendicular to x and supported outside supp(x). If x=f, then l=h-t g for t=(1+xi)/2; its two entries on the tiny pure g and h+g labels are respectively -t and 1-t times their signs. If x=g, l=k-t f; the tiny pure f and f+k labels give the analogous entries -t and 1-t. The discrepancy between the relabeled simple parents is binary signed, so both t and 1-t are integers of absolute value at most one. Thus t is either zero or one.

Consequently l is a signed vector with exactly one tiny-support label in its support. For x=f it is h or h-g, supported on all h-k sites and one tiny label. For x=g it is k or k-f, supported on all pure k and h-k sites and one tiny label. Every nonzero entry is ±1, and l annihilates ones. It follows that its support size is positive even.

The realignment preserves every originally matched omission except possibly the two tiny y labels; we never use matching at those two labels. K and its perpendicular are unchanged, and both restrictions on K satisfy the same quadratic p; the scalar inverse identity therefore gives

    (Z I-A'')^(-1)-(Z I-A)^(-1) = (x odot l)/p.

In particular aligned full diagonal resolvents a_i and walk responses lambda_i continue to agree for every full label, not just the preserved card labels.

## 2. Every needed changed cycle is an exact four-cycle

The plane span(x,l) is invariant for A. Indeed the formula for A x becomes A x=a_x x-2 l, and the common quadratic for A|K implies A l belongs to the same plane. Its orthogonal complement is invariant by symmetry. On this plane negating l instead of x gives the identical cross switch, while off it both reflections act trivially. Thus Q_l also conjugates A to A''. It fixes each omitted site on supp(x); Q_x fixes each omitted site on supp(l).

At any matched omission from either support, the projection of its coordinate vector to K sees both original doubled roots. To justify this despite overlapping original L/R coordinate supports, use the corresponding regular conjugator q=Q_x or Q_l which fixes that omitted coordinate and preserves K. If only one original root were visible, the K part of the full resolvent column would be a rational scalar times the projected coordinate vector, which q fixes. The K-perpendicular part is unchanged. Then the full resolvent discrepancy column would be zero, contrary to the nonzero scalar dyad row at this support site. Hence both doubled roots are visible at every such matched omission. The previous apex zero-extension argument implies all invisible eigenspaces of the old card have dimension at most one. The residual of an actual card permutation with this rank-one regular conjugator is symmetric, so the actual skew rank is at most two.

At an x omission the changed line is l, and a signed restriction of l to any actual matching cycle belongs to K by the scalar signed-cycle sum. The only vectors of K supported on supp(l) are multiples of l: for x=f the pure f and k types outside supp(l) force those coefficients zero, and the zero tiny type imposes the ratio h or h-g on the remaining two coefficients. For x=g the pure g type is outside, and the zero tiny type together with its companion's row pattern and pure k/h-k outside equations gives the corresponding ratio k or k-f: more explicitly, since h+g is outside and pure g is outside, both h and g coefficients vanish, and the zero tiny type then imposes the ratio between f and k. In either case the coefficient calculation uses only nonempty row types. Thus any nonempty restriction is the whole l. It follows that all its changed sites belong to one actual cycle. At skew rank at most two this allows at most four sites if the size is at least four. If |supp(l)|=2, the balanced reflection Q_l is itself a literal transposition and reconstructs, finishing that case. Otherwise supp(l) has exactly four sites.

Similarly at any preserved l omission, all changed sites on supp(x) belong to a single cycle. The only vectors supported on supp(x) in K are multiples of x: the independent zero row evaluations on the other types force the other three column coefficients zero (for f support, pure g,k and h-k; for g support, pure f,k and h-k). With four changed sites and actual skew rank at most two, the actual cycle is exactly four on supp(x). In both directions equality in the rank-one skew expansion puts the reflected signed line into the quarter-turn plane of the actual cycle, so opposite positions on that cycle have opposite signs.

Put X=supp(l), Y=supp(x). All four Y omissions remain matched. In X exactly one label belongs to the tiny transposition and may have lost its original matched card; the other three are preserved. Let X_0 be these three labels. Thus every needed actual motion is established for omissions in X_0 union Y. The four full walk responses within either support are pairwise distinct: equality of two would put a literal two-coordinate difference in K supported on that support, and it cannot be a multiple of the respective signed four-site vector. Repeated responses to an exterior label do not affect this within-support distinction or the signed-cycle argument.

## 3. Common cycles from ordinary-card degrees

Write s_v=l_v for v in X and t_i=x_i for i in Y, signs ±1. Every matched deletion on one support has the entire opposite support as an actual four-cycle. The matched full degrees d_i are equal in the two parents because their walk responses agree. An old vertex i maps to new vertex j in the actual changed cycle of a matched v omission only if

    d_i-(1-s_v t_i)/2 = d_j-(1+s_v t_j)/2.

Thus for the positive omitted sign the transition is d_i-d_j=-(t_i+t_j)/2. With opposite signs at opposite positions and two positive/two negative signs, around a four-cycle the two like-sign edges give opposite unit shifts, and the other two give zero shifts. Hence the four sites have exactly two adjacent full degree levels, with one positive and one negative signed site at each. This holds on Y by any of the X_0 omissions, and on X by any of the Y omissions.

Label these two degree levels L,H=L+1. For a positive omitted sign the only compatible four-cycle is (L-,L+,H+,H-): L- must map to L+, H+ to H-, then the avoidance of two-cycles forces the remaining edges. For negative omitted sign the normalized cycle is its inverse. Consequently there is one common normalized cycle rho on Y for every omission v in X_0, and one common normalized cycle sigma on X for every omission i in Y. Opposite signs at opposite positions and the signed full walk sums hold for both; these were not inferred from an unproved matching at the fourth X label.

## 4. A partial-matching reciprocity lemma

We adapt the [four-site sparse-leaf reciprocity formulas](RANK-FOUR-F5-SPARSE-LEAF-EXCLUSION.md), sections 3–4, to three rather than four matched omissions in one direction. Let kappa=1/p. Work over the field of real rational functions in the resolvent variable Z. For every v in X_0 and i in Y the local paired coordinates from the old/new card are as in that proof: putting theta_v=a_v/lambda_v² and D_ij=(a_i-a_j)/(lambda_i-lambda_j), normalized fixed-line successive intersections give

    theta_v L_i-M_i=2 kappa t_i/lambda_v,
    L_i=lambda_(rho i)-lambda_(rho^-1 i),
    M_i=D_(i,rho i)-D_(i,rho^-1 i).

For completeness the underlying line equation is w=2(lambda_i/lambda_v) r+a_i/a_v-(lambda_i/lambda_v)^2; its intersection for two different response slopes i,j has abscissa a_v r_ij=(lambda_v/2)[theta_v(lambda_i+lambda_j)-D_ij]. The two intersections for neighboring successors/predecessors give the displayed difference identity, with the omitted sign normalized by inversion. Actual matching is available for precisely the rows claimed. Within-support lambda functions are all distinct, and denominators lambda_v are nonzero (leading term 1/Z).

Take two different v,v' in X_0. Their theta values cannot agree, since the row equation would then force lambda_v=lambda_v'. Subtracting gives L_i=b_0 t_i with nonzero b_0, and then M_i=c_0 t_i for a rational c_0. Define C=c_0/b_0, B_X=2 kappa/b_0!=0. The adjusted secants D_ij-C(lambda_i+lambda_j) are constant along all edges of rho; call the common value B_Y. Therefore

    a_i=A_Y+B_Y lambda_i+C lambda_i²     (all i in Y),
    a_v=B_X lambda_v+C lambda_v²         (v in X_0).

Crucially, one can run the same difference and secant integration in the reverse direction, because all four Y omissions are matched and their normalized target cycle is sigma. It yields constants C', B'_Y!=0, A_X and B'_X with

    a_v=A_X+B'_X lambda_v+C' lambda_v²    (all v in X),
    a_i=B'_Y lambda_i+C' lambda_i²         (all i in Y).

Compare these formulas on the four distinct rational functions lambda_i in Y. A polynomial of degree at most two over the rational function field cannot have four distinct roots unless zero. Therefore C'=C, B'_Y=B_Y, A_Y=0. Likewise compare on the three distinct lambda_v in X_0. Three roots already suffice for degree at most two, giving A_X=0 and B'_X=B_X. Both supports now satisfy their full quadratic diagonal relations

    a_v=B_X lambda_v+C lambda_v²   (all X),
    a_i=B_Y lambda_i+C lambda_i²   (all Y),

with B_X and B_Y both nonzero. In particular the missing fourth X formula has been recovered algebraically, not by assuming its card matched.

## 5. Symmetric mean entries give the contradiction

Write N_X(v)=lambda_(sigma v)+lambda_(sigma^-1 v), N_Y(i)=lambda_(rho i)+lambda_(rho^-1 i). The same mean-resolvent intersection calculation from the sparse-leaf proof gives, for v in X_0 and i in Y, the old/new mean entry in the forward direction

    F_vi=C lambda_v lambda_i+B_Y lambda_v/2
                      +B_X (2lambda_i-N_Y(i))/4.

Here F in this section denotes the mean of the two full resolvents, not the adjacency midpoint. Explicitly this is obtained by averaging the two neighboring fixed-line abscissae, using the adjusted secant formula, and substituting F_vi=a_v(lambda_i/lambda_v-(r_i+r'_i)/2). In the reverse direction, available for all i in Y and every surviving v on X, the same formula with the recovered X quadratic and reversed constants gives

    F_iv=C lambda_i lambda_v+B_X lambda_i/2
                      +B_Y (2lambda_v-N_X(v))/4.

Both mean entries are symmetric because each full resolvent is symmetric. Comparing for exactly the matched forward labels v in X_0 yields

    B_Y N_X(v)=B_X N_Y(i).

Fix i; since B_Y!=0, N_X(v) is constant on the three distinct X_0 vertices. On a four-cycle the neighbor sums are equal within each opposite pair; any three vertices meet both pairs. Hence they are constant on all X, so the two opposite-pair sums of lambda on sigma coincide. The independent signed l sum on X also vanishes because l belongs to K, with opposite signs on opposite positions. Consequently two full response functions on X must coincide: for signs ++-- in cyclic order, the equalities are lambda_1+lambda_3=lambda_2+lambda_4 and lambda_1+lambda_2=lambda_3+lambda_4, forcing lambda_2=lambda_3. All other admissible sign orientations are cyclic rotations or reversals of this pattern. This contradicts pairwise distinctness within X.

Thus the rank-two realignment cannot have the preserved three-by-four card matches. The last scalar 6f case reconstructs (or is contradicted), and the entire scalar 6f branch is closed.

## 6. Scope, audit and attribution

The key modification of the earlier full reciprocity lemma is the independent reverse interpolation: three distinct response labels suffice to compare degree-two polynomials, and three vertex labels suffice to identify both opposite-pair neighbor sums. It recovers the missing diagonal formula without inventing a card isomorphism for the one label moved by the tiny transposition. The support proof handles the orthogonal-plane coordinate overlap explicitly by using a regular conjugator that fixes the actual omitted label to establish both-root visibility. The four-cycles are actual ordinary-card permutations, not just compressed bijections; their exact normalized degree orientations follow before using the rational secants. No assumption of global response distinctness or any bound on the exterior is used.

This closes the scalar 6f branch, not the remaining nonscalar exceptional three-root branch, other open signed types, full corank four or general Kelly–Ulam. Credit [Stanić's rank-four signed classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [Shabbir switching note](https://amessbee.github.io/reconstruct/), and [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) claims the distinct-response case; the tiny signed pair here has repeated full responses (its two-site difference lies in K), so this branch is not wholly within that advertised scope. Full source remains unavailable and no validity or priority determination is made. No exact prior three-label reciprocity result located in bounded review. Self-audited only, no independent review or formal verification; retain on research.
