# Coupled rectangles with a zero nonincident cross response are impossible at all-four size

31 December 2026. Restricted ordinary vertex-deck progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The remaining coupled two-rectangle discrepancy at walk corank four reduces, up to literal rank-two realignment, to all four types of size four with every rational cross row full. The all-four coupled branch with an identically zero nonincident cross resolvent entry is impossible, including its two-doubled-root case. This does not exclude the all-full-row coupled branch nor the rank-two discrepancy. Arbitrary graph order and exterior.

## 1. Literal realignment if any signed type is tiny

In the [two-rectangle midpoint and uniform type-size theorem](RANK-FOUR-TWO-RECTANGLES-SHORE-BOUND.md), both two-dimensional shores give reflections conjugating A to A'. If any signed type is size two, its line reflection is the literal transposition of its sites. Realign A' by that transposition (on the same reflected shore), leaving a rank-one reflection on the remaining line as the exact conjugator. The difference between a real symmetric matrix and its conjugate by a rank-one reflection has rank at most two: in the reflected line plus its orthogonal complement it changes only the cross block, a single row and its transpose. The walk space is unchanged because the literal transposition fixes M pointwise, and the ordinary deck remains equal. Thus this case either gives isomorphism or reduces to a rank-two aligned discrepancy at the same walk corank. This reduction is valid also for a coupled midpoint; it does not require a single rectangle switch to commute with all other couplings. It is not a proof of rank-two reconstruction. The only size profile requiring a separate full-rank argument is all-four.

## 2. Zero nonincident row gives the split planes and rational conjugators

Assume all signed sizes four, with cross convention D=x odot z+y odot w and midpoint preserving shores (x,y),(z,w). In the equal-length signed basis the old restriction is

    A_K = [[d,b,-2,0],
           [b,e,0,-2],
           [-2,0,f,h],
           [0,-2,h,k]].

The midpoint is coupled, at least one of b,h nonzero. Assume the nonincident resolvent entry from x to w vanishes identically. Exchange names if necessary; if either nonincident entry vanishes we may assume this one. Orthogonality of cyclic spaces, as in the size-bound theorem, gives complementary invariant planes

    V=span(x,s),    s=b y-2z,
    W=span(w,g),    g=-2y+h z,

with h=-b and b nonzero, since <s,g>=0. Their separate two-dimensional restrictions have nonzero off-diagonal couplings, so each plane has two simple roots within that plane and each eigenvector has nonzero projections on both its basis directions. The spectra of V,W may share one or both roots. In particular every W eigenvector has nonzero y,z,w components. All W eigenvectors vanish at an omitted x site v. Each visible V eigenvector has a nonzero v coordinate.

At an x omission use the exact rational conjugators

    q_1=Q_z Q_w,    q_2=q_1 Q_W=Q_z Q_g.

The latter fixes w and acts as a proper rotation on span(y,z), with cosine C=(h^2-4)/(h^2+4), strictly greater than -1 because h nonzero. Its compression (and that of its transpose) to the z coordinate block is multiplication by C in the z direction, identity perpendicular to z. This follows directly from Q_g=I-2g g^T/||g||² and Q_z=I-z z^T/2. Both conjugators fix the omitted coordinate and survivor ones, have rank-two movement spaces respectively span(z,w) and span(y,z), and are rational in vertex coordinates.

Write P for a genuine old-to-new card permutation and B_i=q_i^T P for the orthogonal commuting residuals fixing the old card's walk space. Only unseen simple W roots can have nonzero residual skew: any W root also in V is visible at v and its invisible card eigenspace has dimension one, by the zero-extension argument with the visible full V eigenvector. At a rotating invisible card eigenspace the original unseen W eigenvector belongs to the residual skew range. The relative product B_2=Q_W B_1 toggles determinant on each possible two-dimensional unseen eigenspace, hence

    rank(skew B_1)+rank(skew B_2)<=4,
    rank(skew P)<=4+min(rank(skew B_1),rank(skew B_2))<=6.

The rational discrepancy row at v changes precisely the four z sites, by a common nonzero scalar times z (the V cross component is supported on z, with nonzero leading coefficient). Their paired responses are distinct in full graph, and all four belong to one actual non-involutory cycle of P.

## 3. Pure-cycle obstructions, including shared roots

If P has a pure four-cycle on z, B_1 preserves its coordinate block. The balanced z sign pattern in that cycle is either in its skew plane, in which case Q_z P_z is symmetric there, or is alternating, in which case the skew range there is perpendicular to z. Thus the entire range of skew(B_1) has z projection perpendicular to z. If nonzero it would contain an original unseen W eigenvector with nonzero z projection. Contradiction. Consequently B_1 is symmetric on the whole card, and z lies in the pure four-cycle's skew plane.

Rank two is impossible in this situation: outside the z four-cycle P is involutory. Symmetry of B_1 on the complement implies P commutes there with Q_w, giving P w=±w and B_1 w=∓w. Since w generates W under the old card operator, B_1 is scalar on W, so P g=q_1 B_1 g would have z projection proportional to z. But P preserves the z coordinate block and is a quarter-turn there, sending z to a perpendicular vector; g has nonzero z coefficient. Contradiction.

Nor can P have two pure four-cycles on z,w with both signed lines in their respective skew planes. In this case B_1 w=P w is a nonzero vector of the full walk space M, supported on w perpendicular to its signed line. To see the contradiction, write w=gamma_1 phi_1+gamma_2 phi_2 in the normalized W eigenvectors at distinct roots theta_i, with both gamma_i nonzero. Extend eta_i=B_1 phi_i from the card by zero at v; it is invisible and satisfies (A-theta_i I)eta_i=alpha_i e_v. If theta_i is also a V root, dot with its visible original eigenvector in V: alpha_i=0. Then eta_i is a full invisible eigenvector at theta_i with zero omitted coordinate; the sole possible V component is along that visible eigenvector and must vanish, so eta_i belongs to W. For each unshared theta_i, project onto V:

    proj_V eta_i=alpha_i (A|V-theta_i I)^(-1)u,
    u=proj_V e_v.

The vector u is cyclic on the two-dimensional V (both components nonzero). If both roots are unshared, these two resolvent vectors are independent by their different component ratios in the V eigenbasis; if only one is unshared its corresponding vector is nonzero. Since B_1 w in M has zero V projection, all unshared alpha_i vanish too. Every eta_i therefore belongs to W, so B_1 w belongs to W, contradicting its nonzero membership in M. This proves the pure-pair obstruction even when the two plane spectra share roots.

## 4. Rank four with a symmetric residual is impossible

If B_1 is symmetric, rank-four saturation puts z,w in the skew range N. Their eight-site support consumes exactly two four-cycles, one pure z since all z sites occur in one cycle, and the other pure w. Both signed lines are in their quarter-turn planes. Section 3 excludes this.

If B_2 is symmetric, rank-four saturation puts y,z in N, again two exact pure four-cycles with z in its own skew plane. On the z quarter-turn plane let J denote the permutation and C_0 the orthogonal compression of q_2^T. In a basis containing the normalized z direction this compression is diag(C,1), and J is an antisymmetric orthogonal quarter-turn. Thus the compression of the skew of B_2=q_2^T P is

    C_0 J+J C_0=(1+C)J,

nonzero since C>-1. Contradiction to symmetry. This does not assume the second conjugator is an involution.

Rank two or zero is impossible by section 3 and the changed-site cycle requirement. Thus any actual matching would have both residuals nonsymmetric, necessarily with skew ranks exactly two at distinct unseen W roots.

## 5. Two nonsymmetric residuals also fail

At skew rank six both residual bounds saturate, placing all three directions y,z,w in N. Twelve required support sites force exactly three pure-length four-cycles, with one of them precisely the four z sites. Section 3 says B_1 must be symmetric, contradiction.

At rank four the z-containing cycle cannot be exactly four (same obstruction). It has length five or six and is the only non-involutory cycle. Write C_site for its vertex set and O for its complement; P_O is involutory. The range of skew(B_1) is contained in

    N + span(z,w) + P^T span(z,w),

from the exact expansion B_1-B_1^T=(q_1^T-I)P-P^T(q_1-I)+(P-P^T). Outside C_site, N is zero and P^T z is also supported in C_site. The original unseen W eigenvector in that range has nonzero entries on every y site. Thus each y site outside C_site must lie in the support of P_O^T w_O, i.e. must map to a w site outside C_site. The second residual has analogous range containment with span(y,z) instead of span(z,w); its original unseen W eigenvector has nonzero entries on every w site. Hence every w site outside C_site maps to a y site outside it. In particular the numbers of y and w sites inside C_site are equal.

If neither y nor w meets C_site, the first residual is block diagonal on C_site versus O, and its restriction there is Q_z P_C. It cannot be symmetric, because a rank-one reflection times a symmetric matrix would give skew rank at most two for P_C, whose actual rank is four. This nonzero C_site skew block consumes the entire rank-two residual budget, impossible with its unseen original eigenvector nonzero on the outside y,w sites. Therefore some y and w sites meet C_site. The sole long cycle has all four z sites and at most two extra sites, so it is exactly a six-cycle with one y site and one w site, the remaining three y/w sites paired by transpositions outside.

On this long cycle, the off-diagonal C_site-by-O block of the first residual skew is

    ((P_C)^T w_C w_O^T - w_C w_O^T P_O)/2.

Here w_C and P_C^T w_C are independent signed singletons on different cycle sites. Also w_O and P_O^T w_O are nonzero with disjoint supports (w sites and paired y sites outside the cycle), hence independent. The displayed block has rank two and its column range is span(w_C,P_C^T w_C). The first residual has total skew rank two, so this is the C_site projection of its whole skew range. But the original unseen eigenvector in that range has nonzero entries on all four distinct z sites in C_site; it cannot belong to a span supported on just two sites. Contradiction.

This exhausts every possible actual permutation rank and closes the all-four coupled branch with at least one zero nonincident rational cross response. The only remaining full-rank rectangle profile after literal reductions is the all-four coupled midpoint with all rational cross entries nonzero.

## 6. Audit and attribution

The reduction by a literal transposition retains the ordinary deck and common full walk space after realignment; rank two remains a genuine open obligation. Zero cross response refers to the full rational resolvent entry inside K, not the absence of a leading adjacency edge. Complementary plane eigenvectors project onto y,z,w because both within-shore coefficients are nonzero. The pure-cycle projection lemma handles shared V/W roots by the zero-extension equation against a visible eigenvector, so it never uses an inverse at a shared root. The q_2 compression is a proper rotation, not assumed symmetric. Rank-six saturation is used only when both residual skew ranks are two; the rank-four two-rotation support restrictions instead use exact skew range inclusion and the original unseen eigenvector. The final cross-block argument uses the actual permutation outside the only long cycle, where it is involutory, rather than assuming a particular exterior. No bound on parent graph order is involved.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), earlier campaign paired-card, apex and complementary residual projection arguments, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) earlier low-corank framework (retained proof inaccessible). [Rutz](https://aixiv.online/abs/2612.12018) advertised distinct-walk-sequence result could overlap the all-four profile; full proof inaccessible in bounded direct review, no priority or correctness conclusion. Written self-audit only; no independent mathematical review or formal verification. General corank four and unrestricted Kelly–Ulam remain open. Retain on research.
