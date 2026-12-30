# The 6h core decouples into two planes on ten or twelve active sites

30 December 2026. Structural partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the proper connected six-type discrepancy 6h (F4:024567), the [preceding pencil reduction](RANK-FOUR-SIX-TYPE-F4-6H-PENCIL-RESIDUE-DICHOTOMY.md) excluded every nonzero extra diagonal resolvent coefficient. The remaining scalar and nonscalar triangular branches both reduce to two perpendicular invariant planes and exactly two unsigned active-core size profiles: g,h+g,f,f+k have size two each, and h-k,h+k have the same size one or two. This excludes all tiny-support cases and all other size patterns; the possible remaining ten- or twelve-active-site configurations still allow arbitrary unchanged exterior and arbitrary graph order. Neither 6h nor general reconstruction is yet solved. Self-audited, no independent review or priority claim.

## 1. A common orthogonal reflection from binary midpoint and cubic identities

Use A,A',K,D,F=(A+A')/2 and the ordered six projective row types g,h-k,h+g,h+k,f,f+k, with nonempty unsigned sizes a,m,n,b,e,j, respectively. As before D=f odot h-f odot g+k odot g, and the columns f,g have disjoint coordinate supports. Their evaluations are ±1 where nonzero and they annihilate ones.

At either h-k or h+k site, every entry into each of supp(f) and supp(g) is changed (this follows directly by evaluating D at these two mixed types). Each midpoint entry there is 1/2. Therefore both Ff and Fg vanish on both mixed types by signed column balance. Since Ff,Fg belong to K and h-k,h+k evaluations span the h,k row directions, F preserves L=span(f,g). Let R be its orthogonal complement in K; symmetry makes R invariant also. Put

    c=n/(a+n),   d=j/(e+j),
    h_0=h-cg,    k_0=k-df.

Then h_0,k_0 span R. With eta=c+d-1,

    D=eta f odot g+f odot h_0+k_0 odot g.

In particular D has zero R-by-R block. The exact cubic diagonal difference is

    A'^3-A^3=F²D+FDF+DF²+D³/4.

Since F preserves L,R and D_RR=0, its R-by-R block is just (D³)_RR/4, and multiplying the cross blocks gives

    (D³)_RR=eta ||f||²||g||² (h_0 odot k_0).

At an h-k site the projection of its coordinate vector to K lies wholly in R, because f_i=g_i=0. The diagonal cubic equality of the aligned parents thus gives

    0=eta ||f||²||g||² h_i k_i/2
     =-eta ||f||²||g||²/2.

Hence eta=0, or equivalently a e=n j. Consequently D=f odot h_0+k_0 odot g has invertible pure cross block, and negating L and fixing R and K-perpendicular gives a regular orthogonal conjugation A'=Q_L A Q_L. The orthogonal planes need not have disjoint coordinate supports; no literal permutation is inferred from this fact.

## 2. Repeated full responses and elementary support bounds

The only possible repeated full-response labels are the two sites of a size-two f or g support. Indeed a repeat is a literal difference e_i-e_j in K, and no such vector contains an exterior coordinate. For a general coefficient vector (F_0,H_0,C_0,G_0), its six signed type evaluations before row signs are

    G_0, H_0-C_0, H_0+G_0, H_0+C_0, F_0, F_0+C_0.

If C_0!=0, at least one f-type value and at least one h±k-type value are nonzero. To have at most two nonzero types would require G_0=H_0+G_0=0, hence H_0=0, making both h±k nonzero and giving at least three. Thus C_0=0 for a vector supported on at most two types. If H_0!=0, both h±k and at least one of g,h+g are nonzero, again impossible. So H_0=0 as well. The only surviving values are the two equal f-type values and the two equal g-type values. A nonzero vector on at most two coordinates must therefore be in span(f) or span(g), and its whole corresponding signed support has size two. Such a balanced size-two vector is a literal transposition reflection.

At a mixed h±k omission the regular reflector Q_L fixes the omitted coordinate. In each of the scalar and nonscalar cases used below all full invisible roots are visible at that site; we justify visibility separately in each case. By the same apex zero-extension argument as in earlier proofs, the commuting residual of an actual card permutation is symmetric. Its skew rank is therefore at most four, so its union of non-involutory cycles has at most eight sites. All changed sites with unique full responses must lie in that union by the fixed-line matching argument, and if rank four is attained its skew image contains the full two-dimensional range of the regular reflector minus identity. These facts do not require that the orthogonal R plane have disjoint support from f,g.

## 3. Nonscalar triangular pencil

The nonzero extra diagonal coefficient has been excluded in the prior [6h residue dichotomy](RANK-FOUR-SIX-TYPE-F4-6H-PENCIL-RESIDUE-DICHOTOMY.md). Suppose the remaining triangular pencil is nonscalar:

    T=f odot h/p + k odot g/q + U(Z) f odot g/(p q),   p!=q.

By the earlier F4 exclusive-root orthogonality argument, h·k=b-m=0, so b=m. It also supplies a second regular orthogonal conjugation by negating L_1=span(f,k) and fixing its perpendicular. The four directions f,g,h_0,k_0 are now mutually perpendicular. In this basis L_1=span(f,k_0), whereas L=span(f,g). Their reflections commute, and their product negates span(g,k_0) and fixes span(f,h_0). Since both reflections separately conjugate A to A', their product commutes with A. Thus the two planes

    V=span(f,h_0),       W=span(g,k_0)

are invariant for A, A' and F. The discrepancy crosses the two lines within each plane, and F preserves f,g lines individually (it preserves L and also V,W), so F preserves h_0,k_0 individually as well.

Substituting h=h_0+cg,k=k_0+df in the triangular expression and using the absence of any V/W cross entry shows exactly

    T=f odot h_0/p+g odot k_0/q.

Each invariant plane has nonzero cross action of A, so at a mixed h±k omission its projection onto the two planes is a nonzero multiple of h_0 and k_0 respectively, and sees both roots of each corresponding quadratic. This includes the shared-root case: if a root is doubled because it occurs in both quadratics, it is visible at the omitted site. Thus the all-root visibility and symmetric residual claim of section 2 applies.

If one of f,g supports has size two while the other is larger, conjugate A' by the literal tiny-support reflection Q_y, leaving only the other reflector Q_x. Since F has no cross term between f and g lines, the new full discrepancy is x odot h_0 for x=f, or x odot k_0 for x=g. But h_0 has fractional nonzero entries -c or 1-c at the g-support types, and k_0 has analogous fractional entries at the f-support types; 0<c,d<1 because all types are nonempty. Multiplying those by the unit signed entries of x gives a nonintegral entry of a difference of simple adjacency matrices, impossible. If both supports are of size two the original Q_L is already literal, so this is not a nonisomorphic pair.

Thus both supports have even sizes at least four. At a mixed omission every site in both supports is changed, has unique full response by section 2, and must lie in the non-involutory union of size at most eight. Both supports therefore have size exactly four. Together with a e=n j this gives a=j,n=e. Since F preserves the individual f,g lines, the f/g midpoint cross coefficient is zero. At a pure f site the entries to the pure g type are changed, and the sole unchanged g-support type is h+g. The centered midpoint signed sum there is (Fg)_i=0, so it is a sum of n terms of magnitude 1/2 equaling zero; hence n is even. At an f+k site the sole unchanged g-support type is pure g, giving a even. Positivity and a+n=4 force a=n=e=j=2.

At a pure f site (or an f+k site), use the regular conjugator negating h_0 and g, since the switch on each decoupled plane can be realized by negating either one of its two lines. This conjugator fixes the omitted coordinate: h_0,g are disjoint in support from f. Its projected omitted direction has a nonzero component along f in V and along k_0 in W, since f_i=±1 and k_0 evaluates as ±1/2 on either f type. Both roots in each plane are visible by the nonzero plane coupling, so the card residual is symmetric and actual skew rank at most four.

The full rational changed support is all h±k sites and both g-support types. Indeed the h_0 contribution is nonzero on every mixed h±k site; on the g-support, both h_0 and g entries are nonzero and their two rational coefficient factors 1/p and 1/q are linearly independent over the reals as p!=q. Thus the two terms cannot identically cancel at any g-support site. These 2m+4 changed sites all have unique full responses (both signed supports are four, and no other repeats exist). Therefore 2m+4<=8, or m=b<=2. This establishes the stated two size profiles for nonscalar triangular pairs.

## 4. Scalar common pencil: tiny-support cases are impossible

Now suppose T=D/p for one common quadratic p, the remaining scalar triangular branch. Both invisible roots are doubled. At a mixed omission its nonzero projected direction is in R, and the cross L/R block of A is invertible, so it is not an eigenvector and both roots are visible. This gives the same symmetric residual and skew-rank bound as in section 2.

The rational changed row at an h±k omission is scalar times f±g. Its signed restriction to any actual cycle belongs to K by the earlier signed-cycle sum argument. Since that restriction is supported within the union of f and g supports, it vanishes on both h±k row types and hence belongs to L=span(f,g). Thus every cycle meeting either leaf support contains that whole support. If both supports are large, the argument in the [6f scalar support theorem](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-SUPPORT.md) shows they are both exactly four, each is its own exact four-cycle and their signed vectors lie in its quarter-turn plane. If one support has size two, absorbing that literal transposition into the new parent at this fixed omitted site reduces the regular reflection to rank one and the changed row to the other signed support. The scalar resolvent formula remains valid because the relabeled new parent on K has the same quadratic and agrees on K-perpendicular. Thus the actual skew rank is at most two there, and the other support also has size four. Both tiny supports reconstruct by a literal permutation.

The tiny/large case is excluded by the exact three-label reciprocity of the [scalar 6f tiny closure](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-TINY-RECIPROCITY.md); we check here the hypotheses that depend on the 6h row list. Let x be the large f or g vector, y the other tiny vector. From a e=n j, their respective two type sizes are equal halves, so c=d=1/2. Write F x=A_x x+xi y, and absorb Q_y into the new parent. The resulting difference is

    D''=x odot l,   l=h-((1+xi)/2)g   if x=f,
    D''=x odot l,   l=k-((1+xi)/2)f   if x=g.

Binary entries at the two tiny labels force the coefficient (1+xi)/2 to be zero or one. Thus l is h or h-g, or k or k-f as applicable. Its signed support consists of all h±k sites and exactly one tiny label, and is disjoint from supp(x). It annihilates ones. Its size is positive even and at least four (both mixed types nonempty, plus one tiny label).

As in the 6f proof, A x=A_x x-2l and the common quadratic imply span(x,l) invariant; reflecting either of its two perpendicular lines conjugates the realigned pair. For a matched omission on either support the corresponding regular reflection fixes the omitted label. Both doubled roots are visible: if only one were visible, the full projected resolvent column on K would be a scalar multiple of that projection, which the conjugator fixes, contrary to the nonzero changed row. Hence the card residual is symmetric, the actual skew rank at most two, and the signed-cycle restriction holds. Within K, the only vectors supported on supp(l) are multiples of l: if x=f, the zero f/f+k rows force f,k coefficients zero, and the one zero tiny g-type imposes the indicated relation between h,g; if x=g, the zero g/h+g rows force g,h zero and the zero tiny f-type imposes the relation between f,k. Similarly the only K vectors supported on x are multiples of x, by the independent zero row types on the complement. Thus each whole support lies in one actual changed cycle. At an x omission this forces |supp(l)|=4; at a preserved l omission the changed x cycle is exactly four. Both signed vectors are in their cycles' quarter-turn planes by rank saturation.

All four x omissions and exactly three of four l labels remain matched after the tiny transposition (the fourth l label is tiny). Within either support the four walk responses are distinct, since a two-coordinate difference cannot be a multiple of its signed four-site vector. This supplies precisely the hypotheses of the earlier three-label reciprocity lemma: two disjoint signed four-site supports, common scalar dyad resolvent difference, actual rank-one-driven four-cycles with opposite signs, four matched omissions on one side and three on the other. Its normalized degree cycles and two-sided quadratic interpolation proof apply unchanged. Hence the tiny/large case is impossible.

## 5. Scalar both-four case has the same decoupled support bound

Only both f,g supports of size four remain in the scalar branch. Their sizes imply a=j,n=e by a e=n j. At a fixed mixed omission, the two separate actual four-cycles from section 4 preserve their respective signed supports, with both signed vectors in their quarter-turn planes.

If F on the normalized f,g basis has nonzero off-diagonal x, the exact [both-four local cross certificate for 6f](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-BOTH-FOUR-CLOSURE.md) applies without any change: the cross-block D values are negative sign products on pure f/pure g and positive sign products on f+k/h+g, zero otherwise; the type masks are of sizes e and a=4-e; old binary bits, shared nonzero signed midpoint coefficient and exact two-four-cycle cross conjugacy are exactly its necessary constraints. It found no such cross block for any e. Thus x=0.

Write the two scalar roots theta,eta with midpoint mu=(theta+eta)/2. Since F_L is diagonal when x=0, the off-diagonal of (F_L-mu I)² is zero. The scalar identity (F_L-mu I)²+D²|L/4=(theta-eta)² I/4 implies D²|L has off-diagonal zero. But in the orthonormal f/2,g/2 basis its off-diagonal is 4 h_0·k_0=4(b-m). Hence b=m. The four directions f,g,h_0,k_0 are mutually perpendicular. The scalar anticommutator identity and invertible paired cross block D now imply F_R is diagonal in h_0,k_0: in block notation, with X the diagonal invertible map from R to L along those directions, (F_L-mu I) X+X(F_R-mu I)=0. Thus both planes span(f,h_0) and span(g,k_0) are invariant, as in the nonscalar branch.

The same zero-midpoint parity argument yields a=n=e=j=2. At a pure f omission the regular conjugator negating h_0 and g fixes the omitted coordinate, and both scalar roots are visible by the nonzero decoupled plane coupling. Its symmetric card residual gives skew rank at most four. Here the scalar changed row is precisely all h±k sites plus the pure g pair (rather than both g types): D at pure f has those and no h+g entries. Thus it contains 2m+2 individually unique changed sites. If m>=3 there are at least eight such sites, forcing skew rank four, and saturation puts the whole plane span(h_0,g) in the skew image. This plane is supported on all h±k sites plus the full four g-support, i.e. 2m+4>=10 sites, impossible for skew rank four. Therefore b=m<=2.

This proves the claimed identical decoupled two-profile reduction in the scalar branch as well.

## 6. Scope and audit

The midpoint cubic contradiction is applied only at actual mixed types, whose coordinate projection lies in R. It does not assume coordinate-disjointness of the two orthogonal planes. In the nonscalar branch, the two regular conjugations and their commuting product justify decoupling before using a tiny transposition or a pure-support card conjugator. The repeated-response classification covers all possible two-coordinate differences, including exterior and singleton cases. The scalar tiny case imports the earlier three-label reciprocity only after explicitly verifying signed support, visible doubled roots, unchanged matched labels and distinct within-support responses. The scalar both-four finite test uses exactly the same forced cross block and actual permutations as its proven 6f version, with no new assumption on other graph coordinates. At the last pure f omission the nonscalar and scalar changed-support counts differ; both are handled with their proper support and skew-saturation bounds.

Only the two size profiles (a,m,n,b,e,j)=(2,1,2,1,2,2) and (2,2,2,2,2,2) with the two decoupled planes remain in 6h. These count active signed types, not the total graph order, and their binary configurations and exterior attachments have not yet been closed. No full 6h/corank-four/general reconstruction theorem follows here. Credit [Stanić's signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [Shabbir switching note](https://amessbee.github.io/reconstruct/) and [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) may overlap the remaining distinct-response cases; full manuscript unavailable, no validity/priority conclusion. The tiny support cases explicitly include repeated responses. No exact prior 6h reduction located in bounded review. Self-audited, no independent review or formal verification; retain on research.
