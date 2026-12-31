# Two rectangles with decoupled midpoint and all-four types are impossible

31 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At walk corank four and rank-four aligned discrepancy consisting of two rectangles, the decoupled midpoint case either admits a literal rank-two realignment (or isomorphism) or is impossible. In fact the all-four decoupled profile is excluded here; any tiny type was reduced to rank two in [the size-bound theorem](RANK-FOUR-TWO-RECTANGLES-SHORE-BOUND.md). This is not reconstruction of the remaining rank-two case. The coupled midpoint full-rank branch remains. Arbitrary graph order and exterior.

## 1. Setup and skew bounds

Use the uniform type-size bound and notation therein. The signed discrepancy is D=x odot z+y odot w, all four types have size four, and V=span(x,z), W=span(y,w) are orthogonal invariant planes of A|K because both within-shore midpoint couplings vanish. Each plane's off-diagonal coupling is nonzero; each of its two distinct eigenroots has nonzero projection on both of its signed lines. At any x omission v, the exact changed rational row in the original parents is a nonzero scalar times z, and all four changed sites have globally distinct full ones responses. They therefore occur in one actual non-involutory cycle, by the paired-line cycle restriction (or signed restriction on each cycle and the fact that the smallest changed compressed cycle is four).

The two card conjugators are

    q_1=Q_z Q_w,   q_2=Q_z Q_y.

Both are rank-two reflections fixing v and ones, with relative product negating the unseen invariant plane W. For an actual old-to-new survivor permutation P put B_i=q_i P. As justified in the size-bound theorem, the residuals commute with the old card, fix its walk space, and rotate only at unseen simple W roots. Each nonzero skew block contains the original unseen W eigenvector with nonzero components on both y and w. At any such root the two residual determinants on a possible invisible card eigenspace of dimension two have opposite signs. Hence

    rank(skew B_1)+rank(skew B_2)<=4,
    rank(skew P)<=4+min(rank(skew B_1),rank(skew B_2))<=6.

This includes both irreducible and reducible root spectra, and visible coincidences of roots between V,W.

## 2. Every actual omission has a pure four-cycle on z

At rank six both residual skew ranks must be two and both expansions saturate, placing all three signed lines z,y,w in N=range(skew P). Their total support is twelve. The rank-six union of non-involutory cycles then consists of exactly three four-cycles, and z's four sites are on one of them. Thus z is a pure four-cycle and its signed line lies in its skew plane.

At rank four with a symmetric residual, the corresponding expansion saturates, putting z and either y or w into N. Eight support sites force exactly two four-cycles, one of them z, with z in its skew plane.

It remains at rank four to treat two nonsymmetric residuals. Both skew ranks are necessarily two. Assume z is not a pure four-cycle. The actual cycle C containing all four z sites then has length five or six and accounts for all skew(P). All other sites O are acted on by an involution; write P_C,P_O for the two permutation blocks.

Define S_i=B_i-B_i^T. We use subscripts C,O for restrictions of the full signed vectors. If w_C=0, the first residual preserves the C coordinate block and its restriction there is Q_z P_C. This cannot be symmetric, because P_C has skew rank four whereas a rank-one reflection times a symmetric orthogonal matrix has skew rank at most two by the skew expansion. Thus S_1 has a nonzero skew block solely on C consuming its entire rank-two budget, contrary to containing an unseen W eigenvector with nonzero w projection outside C. Therefore w_C is nonzero. Likewise y_C is nonzero by using the second residual. Since C contains all four z sites and has at most six sites, it must be an exact six-cycle with one y site and one w site, the other three y and three w sites outside it.

The first residual skew has the off-diagonal C-by-O block

    (S_1)_(C,O) = (P_C^T w_C w_O^T - w_C w_O^T P_O)/2,

because q_1=I-(z z^T+w w^T)/2 and P is block diagonal. Its entire O row range (projection of its range onto O) is contained in span(w_O,P_O^T w_O): the ordinary P_O skew is zero and z is absent from O. It contains the O projection of a nonzero original unseen W eigenvector, which has nonzero y_O coefficients. Thus w_O and P_O^T w_O must be linearly independent, since otherwise this span is just the w_O line with support disjoint from y_O.

On C, w_C is a signed singleton and P_C^T w_C is a signed singleton at a different site. They are independent. The displayed C-by-O block is therefore rank two with C column range exactly span(w_C,P_C^T w_C). Since the global skew rank is two, the projection onto C of the entire S_1 range is precisely this same span. The C projection of its original unseen W eigenvector contains both the y singleton and the w singleton. Hence the y site on C must be the predecessor of the w site in its directed permutation cycle (P_C e_j=e_(p(j))). In the second residual the same argument with y,w exchanged forces the w site to be the predecessor of the y site. A six-cycle cannot have two distinct sites be each other's predecessor. Contradiction. Thus even with two nonsymmetric residuals, rank four forces the exact pure z four-cycle.

Rank two also forces a pure z four-cycle since all four z sites are in a single non-involutory actual cycle. Rank zero is impossible.

## 3. The z line is always in its quarter-turn plane

In the two saturated cases above this is already known. In any other case, the balanced four-site sign vector z on the actual pure z four-cycle is either in its two-dimensional skew plane (opposite signs at opposite positions) or is the alternating eigenvector of eigenvalue -1 (same signs at opposite positions). If alternating, for either q_i the residual preserves the z block and on it Q_z P_z has nonzero rank-two skew whose range is inside z. At least one of the residuals has global skew rank at most two by their sum bound. This nonzero z-block skew would consume that entire budget, but a nonzero residual skew must contain an original unseen W eigenvector supported on y,w. Contradiction. Therefore z always belongs to the quarter-turn skew plane.

We have proved that for every omitted x site, the actual permutation on its four changed opposite sites is an exact pure z four-cycle, z in the cyclic skew plane. Exchange x and z, and take the conjugators reflecting the other line of V together with one of W, to prove the identical assertion for every omitted z site. No condition on the other actual cycles is needed for the next step.

## 4. Degree-normalized four-site reciprocity

The leading discrepancy across x,z is nonzero with signed product x_v z_i. Their four-site degree bands are signed-balanced by the matched card histogram. As in [the mixed four-cycle theorem](RANK-FOUR-UNBALANCED-C4-BOTH-MIXED-CLOSURE.md), section 2, a single degree band would force alternating signs around the actual four-cycle, contrary to its signed direction belonging to its skew plane. There are therefore two adjacent degree bands of two sites each, with one positive and one negative site in each, and the normalized actual four-cycle order is uniquely L-,L+,H+,H- (or inverse for the opposite omitted sign). This holds for all x omissions on z, and all z omissions on x.

Apply the two-direction paired-resolvent reciprocity from that same theorem, section 4. Its hypotheses here are exact: the four x sites and four z sites have distinct full ones-response functions, the cross resolvent difference is a common nonzero rational function times x_v z_i, at any x omission only z changes and at any z omission only x changes, at least one direction has one common actual normalized four-cycle (indeed both do), and both directions compare the same symmetric old/new average on the x,z block. The other rectangle cannot affect these conditions because its plane is invariant and disjoint from V, although its adjacency to arbitrary exterior remains unrestricted. The reciprocity proof forces two distinct full responses to coincide, a contradiction.

This excludes every decoupled all-four tuple, without enumerating midpoint diagonal coefficients or graph order. In a decoupled case with a tiny type the earlier literal transposition reduces to the rank-two discrepancy branch or graph isomorphism, so no independent full-rank decoupled case remains to consider for the eventual general corank-four theorem.

## 5. Audit and scope

The key two-nonsymmetric-residual rank-four argument uses the actual skew range rather than assuming movement-plane saturation at rank four. The C-by-O block is computed with the permutation orientation and full signed columns; rank two of that block follows from the unseen W eigenvector's nonzero coefficients on the disjoint other type outside the long cycle. The original unseen eigenvectors have both W components because of the nonzero rectangle coupling. At rank six and in the symmetric rank-four cases movement-plane membership is used only at equality. The alternating-sign alternative is excluded even when one residual has nonzero skew rank four, by selecting the other of rank at most two. The final reciprocity is applied only after both common normalized pure cycles and nonzero cross rational factor have been proved. No finite exterior assumptions or spectral simplicity of the whole graph or card are made.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), the preceding signed-cycle, complementary residual and paired-response reciprocity methods, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) earlier low-corank framework (retained proof inaccessible). [Rutz](https://aixiv.online/abs/2612.12018) advertises a distinct-response theorem, potentially overlapping the all-four profile; abstract only available in bounded direct review, no priority or correctness conclusion. Written self-audit only, no independent mathematical review. Coupled full-rank rectangles and rank-two discrepancy remain; general Kelly–Ulam open. Retain on research.
