# Entire all-four path excluded by conjugate-root card rotation rigidity

31 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the four-type connected signed path at walk corank four and rank-four aligned discrepancy, the profile in which all four signed types have four sites is impossible. The two coefficient candidates from the exact [qualified eight-site filter](RANK-FOUR-PATH-ALLFOUR-PROFILE-FILTER.md) are excluded using high endpoint omissions, with arbitrary graph order and exterior. The mixed-versus-eight and mixed-endpoint path profiles remain; so do the disconnected rectangles and rank-two discrepancy. No general conjecture resolution.

## 1. The two invariant pencils

The filter leaves only the pair and its shore exchange

    L=(-2,1,1,0), R=(1,-1,-1,-1).

Name the four signed directions y,x,z,w in that order, where y and z are internal types, x and w endpoints, with disjoint balanced four-site supports. Exchange shores if necessary to take the displayed order. The discrepancy is D=y odot (z+w)+x odot z. On the full invisible space K, the old adjacency has action in this unnormalized basis

    A y = -2y+x-2z-2w,
    A x = y-2z,
    A z = z-w-2y-2x,
    A w = -w-z-2y.

Put h=y-2z and g=2y+z. Then K has the orthogonal invariant planes V=span(x,h) and W=span(w,g). Direct multiplication gives

    A x=h,     A h=5x+2h,
    A w=-w-g,  A g=-5w-3g.

Their characteristic polynomials are respectively t^2-2t-5 and t^2+4t-2, with roots 1±sqrt(6) and -2±sqrt(6). They are all distinct, and each plane's two roots are algebraic conjugates over the rationals. In either plane each eigenvector has nonzero coefficients along both basis vectors, because its off-diagonal coupling is nonzero.

Fix any omitted site v in x. Its projection onto K is a nonzero multiple of x. The two unseen simple full invisible roots are precisely -2±sqrt(6); their original eigenvectors are in W, have zero v entry, and have nonzero z projection (as well as nonzero y and w projections). Use the two rational card conjugators

    q1=Q_z Q_w,   q2=q1 Q_W,

where Q_z and Q_w are signed line reflections and Q_W negates the invariant plane W, fixing W-perp. Both fix the omitted coordinate and survivor ones. The second conjugates the old card to the same new card because Q_W commutes with A. Unlike q1, q2 is not a symmetric involution: it fixes w and x, and on the equal-length basis y,z its matrix is

    [ -3/5  -4/5 ]
    [  4/5  -3/5 ].

It is identity outside span(y,z). Both q_i have rank(q_i-I)=2. All these matrices remain rational when restricted to the surviving coordinates.

## 2. Algebraic conjugacy forces a symmetric residual

Let P be any actual old-to-new survivor isomorphism at v, and B_i=q_i^T P. Both B_i are rational orthogonal matrices commuting with the old card A_0 and fixing its ones walk space pointwise. In particular their skew parts S_i=B_i-B_i^T preserve every card invisible eigenspace.

Recall the [apex dimension argument](RANK-FOUR-F4-LEAF-CUBIC-MOMENT.md), section 4. At an eigenvalue theta, an invisible card eigenvector orthogonal to the omitted neighbor column extends by zero to a full invisible eigenvector. This is one linear constraint, so an invisible card eigenspace has dimension at most one plus the dimension of the full invisible eigenspace vanishing at v. In the present simple spectrum, every invisible card eigenspace is at most one-dimensional, except possibly the two spaces at the unseen roots -2±sqrt(6), which have dimension at most two. If the skew part is nonzero on either, it has rank two there and its range contains the zero-extended original unseen eigenvector restricted to the survivors. On the card walk space the skew part vanishes.

Moreover the invisible eigenspaces at the two roots are exchanged by the field automorphism of Q(sqrt(6)) negating sqrt(6). Indeed they are the solution spaces of the rational card eigen-equation with eigenvalue theta and the rational linear equation of orthogonality to ones. The matrix S_i is rational, so its restriction rank is the same at the two conjugate roots. Equivalently ranks of these linear maps commute with the field automorphism, and extending scalars to the reals does not change rank. Consequently each residual skew has rank either zero or four, not two.

On each possible two-dimensional invisible card eigenspace at an unseen root, Q_W is a reflection on the original unseen eigenline and identity on its orthogonal complement there. The plane is preserved because Q_W commutes with A_0, fixes ones and fixes the deleted coordinate. From B_2=Q_W B_1, their determinants on that two-dimensional space have opposite signs. An orthogonal two-dimensional operator with negative determinant is a symmetric reflection; hence at most one of B_1,B_2 can have nonzero skew on either such space. Together with conjugate-root equality of ranks, this implies at least one of B_1,B_2 is symmetric on the entire survivor space.

For either conjugator the exact skew expansion is

    P-P^T=(q_i-I)B_i-B_i^T(q_i^T-I)+(B_i-B_i^T).

Using a symmetric residual gives rank(P-P^T)<=4. If this rank is four, equality forces range(q_i-I) into N=range(P-P^T). This expansion does not assume q_2 symmetric.

## 3. Rank four is impossible

The cross resolvent discrepancy at v is a nonzero scalar times z, and zero on w: the x direction sees only V, whose target-shore projection is the z line. The leading adjacency discrepancy on z is nonzero. All four z sites have globally unique full walk responses, as do all the other sites of the four disjoint size-four types. By the paired-line cycle argument in [the ordinary corank-two proof](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md), section 3, every changed z site is on a non-involutory cycle. Compressing any such actual cycle through unchanged points, a single changed site or two distinct changed sites is impossible (the same site changes its point, and distinct-slope lines have only one intersection). Summing the paired response differences around the cycle requires equal numbers of opposite z signs. Thus all four z sites occur in one actual non-involutory cycle.

Suppose rank(P-P^T)=4. If B_1 is symmetric, the plane span(z,w) lies in N by saturation. Its full support has eight sites. The union of non-involutory cycles has size at most twice the skew rank, with equality only for four-cycles. Hence it consists of eight sites, exactly all z,w sites, with two four-cycles. All four z sites lie in one of them, so P has an exact four-cycle on z, and z itself lies in its two-dimensional quarter-turn skew plane. Since the old and new induced z graph coincide (no discrepancy within a type), that cycle is an automorphism of the induced graph on z. The signed indicator has opposite signs at opposite cycle positions because it is in the skew plane. The only edge orbits under a four-cycle rotation are the cycle edges and the antipodal matching. Their adjacency actions on this sign vector are respectively zero and minus the vector. Thus its induced signed eigenvalue belongs to {0,-1}. But the actual diagonal coefficient of A z on its own type is +1, contradiction.

If instead B_2 is symmetric, the movement plane span(y,z) is in N. The same support saturation forces exactly two four-cycles on those eight sites, and P restricts to a skew orthogonal quarter-turn J on the four-dimensional N, with J^T=-J and J^2=-I. The operator q_2 preserves N, as it is identity off its movement plane contained in N. In that decomposition its trace on N is 2-6/5=4/5 because it is identity on two dimensions and has the displayed rotation on the other two. Symmetry of B_2 on N would give

    q_2^T J = (q_2^T J)^T = -J q_2,
    J q_2 J^(-1) = -q_2^T.

Taking traces forces trace(q_2|N)=0, contradicting 4/5. This is the non-involutory conjugator obstruction; it does not apply an involution compression to a rotation.

At least one of these two alternatives must hold by section 2, so rank four is excluded.

## 4. Rank two is impossible

The four changed z sites all belong to one cycle. At rank two this is exactly a four-cycle, with every other cycle involutory. The induced graph on z has signed eigenvalue +1: the positive sites can each have at most one positive neighbor, so each must be adjacent to its same-sign partner and to no opposite-sign site, and symmetrically for the negative sites. Thus it consists exactly of the two same-sign disjoint edges. Since the exact four-cycle on z is an automorphism of this graph, its matching is the antipodal matching of the cycle (the adjacent-edge orbit has length four). Therefore z is alternating along the cycle and is its eigenvector of eigenvalue -1, perpendicular to the two-dimensional skew plane of the cycle.

The first residual B_1=Q_z Q_w P preserves the z coordinate block, since both P and q1 do. On this block Q_z commutes with the alternating-sign four-cycle and fixes its skew plane. Thus the skew part of B_1 is nonzero on z, but its z-block range is perpendicular to z. Since the whole skew matrix is block diagonal across z versus its complement, its entire range has z projection perpendicular to z. Yet every nonzero rotating invisible card block must be at an unseen simple root and its range contains the original unseen W eigenvector. Each such eigenvector has a nonzero projection proportional to z, by section 1. This contradicts perpendicularity. Rank zero was already impossible from the changed-site cycle condition.

This exhausts every actual permutation at the chosen high endpoint omission, excluding both all-four coefficient profiles (shore exchange just renamed the source). Thus the all-four path profile is entirely excluded.

## 5. Audit and scope

The exact input coefficient pair is from the qualified eight-site filter, with arbitrary exterior, not a search of graph orders. The old restriction and both characteristic polynomials are computed explicitly. The rationality argument uses the two distinct irreducible conjugate unseen roots, not a claim that all card eigenvalues are simple. The card eigenspaces in question include only vectors orthogonal to ones, which is a rational equation; the card walk subspace is fixed. The determinant comparison is only on possible invisible two-dimensional eigenspaces. Rotation q2 fixes the deleted coordinate, so it really is a second conjugator for the same matched card. Its non-symmetry is explicitly used in the correct skew expansion and trace calculation. The rank-four support cases rely on exact equality, the four changed sites' compressed cycle, and the true within-type unchanged graph. The rank-two argument uses the exact same-sign matching forced by coefficient +1 and an original unseen eigenvector, which survives with nonzero z projection. No condition on the rest of the graph is used.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), the earlier campaign's exact paired-card and apex arguments, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) for its earlier low-corank framework (retained proof inaccessible). Renewed bounded source search found [Rutz](https://aixiv.online/abs/2612.12018), proposed distinct-walk-sequence theorem which could overlap this all-distinct type profile; abstract available, full manuscript inaccessible here, no exact priority or correctness conclusion. Written self-audit only; no independent mathematical review or formal verification of this result, and no general reconstruction solution. Retain on research.
