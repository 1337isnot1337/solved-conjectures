# The maximal F5 discrepancy must be a decoupled two-plane switch

28 December 2026. Partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), following [the F4/F5 polynomial-pencil reductions](RANK-FOUR-F4-F5-PENCILS.md). Assume full walk corank four, rank-four aligned adjacency difference and Stanić's full F5 signed projective core, with arbitrary nonempty signed blowup classes and arbitrary unchanged exterior. We rule out its two-invisible-eigenvalue branch and every nonzero mixed pencil coefficient. Its only remaining spectral structure is a pair of orthogonal, invariant two-dimensional switching modules with distinct quadratic denominators. This is not yet an ordinary-deck reconstruction theorem for F5. Self-audited only; no independent review, formal verification or priority claim.

## 1. Coordinates and repeated responses

Use the F5 row evaluations g,k,h-k,h-g,h,h+g,h+k,f of the preceding proof, in the coordinate basis f,h,k,g of K. Thus

    D=f odot h+k odot g

where odot denotes uv^T+vu^T, and every row type is represented with both its actual size and its chosen signs. The f column is supported on the unique leaf type; f is orthogonal to h,k,g, and k is orthogonal to g. A coordinate coefficient vector (a,b,c,d) gives a K vector with signed evaluations d,c,b-c,b-d,b,b+d,b+c,a respectively.

Any K vector not a multiple of f has support on at least three nonempty types. Indeed if b!=0, the pure h type and at least one from each of the h±k and h±g pairs are nonzero. If b=0 and c or d is nonzero, the corresponding pure k or g type and both of its mixed types are nonzero. Thus e_i-e_j can lie in K only on the f type, when that leaf class consists of two oppositely signed sites. Equal full walk responses at i,j are equivalent to e_i-e_j in K by the Laurent expansion of the all-ones resolvent. In particular all responses at sites outside the leaf type are mutually distinct and distinct from all other sites. No genericity hypothesis is imposed on the leaf itself.

Each of f,h,k,g is orthogonal to the full ones vector. The number of nonzero entries of each is even, because all entries are 0 or ±1. In particular h is nonzero on five nonempty types and hence has at least six nonzero entries; k and g each have at least four, and f at least two.

The previous pencil proof established, after exchanging k,g when necessary,

    T=E'-E = f odot h /p + k odot g /q + R(z) (f odot k)/(p q),

where p,q are monic quadratics with distinct real roots within each, deg R<=1, and the other mixed coefficient is zero. Each p-only or q-only pole is a simple invisible eigenvalue; a common root is a double invisible eigenvalue. For p=q the polynomial R vanishes and T=D/p. In the nonscalar case h is perpendicular to g, and A'=Q A Q for the involution which is -I on span(h,k), +I on span(f,g) and identity on K^perp. Its rank of motion is two. We use these exact previous results, rather than assuming the two shores are graph vertex classes.

## 2. Exclude the coincident pencil

Suppose p=q. Then T=D/p. At a vertex v of the leaf type, the nonzero changed local paired responses are precisely Y=supp(h), since the row of D at v is ±h. The space of K vectors supported on Y is the line span(h): vanishing on the pure f,k,g types enforces that immediately. The two local invariant coordinates and their full-line equation are as in [RANK-FOUR-NINE-TYPE-CORE.md](RANK-FOUR-NINE-TYPE-CORE.md), section 3. For an actual card permutation U, compress its cycles through sites where the old and new paired points are identical. On Y all full-response slopes are distinct by section 1, so a compressed cycle cannot have length one or two; the latter would have two different intersections of two distinct lines. Summing the local coordinate changes around each compressed cycle uses the common scalar 1/p and yields both zero sign sum and zero sign-weighted sum of full walk responses. Consequently the restriction of h to that cycle is a nonzero element of K supported on Y. Since this support subspace is one-dimensional, there is exactly one compressed cycle containing all Y, of even length. This proof does not use distinct responses among unchanged sites being compressed away.

For this scalar pencil, the [scalar-pencil card lemma](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md) and [double-conjugator saturation](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2, give rank(U-U^T)<=4 and, when equality holds, K_v={w in K:w_v=0} contained in the skew range (on survivor coordinates). These statements need only the scalar pencil, invertible D on dimension-four K and the active omitted site, not the F6 grid.

Since |Y|>=6, the actual cycle containing it must have length at least six. A length-ell permutation cycle supplies floor((ell-1)/2) nonreal pairs, so the rank bound forces length exactly six and rank skew four. All other cycles are fixed points or transpositions. But K_v here is span(h,k,g), whose union of supports contains all seven non-leaf types, at least seven vertices. The skew range is supported only on the six-cycle. This contradicts double-conjugator saturation. Hence p!=q.

## 3. A nonzero mixed coefficient is visible at the omitted leaf

Now assume R!=0. Fix a vertex v of the leaf type. Every simple invisible full eigenvector has nonzero v coordinate.

At a p-only root alpha the residue of T, up to a nonzero scalar, is

    f odot (h + rho k),   rho=R(alpha)/q(alpha).

The two factors are perpendicular; a nonzero rank-two difference of rank-one projections on two distinct lines in their span has unprimed and primed unit generators with nonzero components along both factors and opposite relative signs. In particular the f coefficient is nonzero, so evaluation at v is nonzero.

At a q-only root beta the corresponding residue is

    k odot (g + tau f),   tau=R(beta)/p(beta).

The evaluation at the leaf is nonzero provided R(beta)!=0. If p and q share a root, absence of double poles forces R to vanish at that common root. A nonzero polynomial of degree at most one cannot also vanish at beta, so this is established in the three-eigenvalue case.

If p and q have disjoint roots, suppose R(beta)=0 at one of the q roots. At that root the two eigenlines are in span(k,g), with nonzero coefficients on each orthogonal factor. At each of the two p roots alpha, the unprimed eigenvector has nonzero h+rho k component. Orthogonality to the unprimed beta eigenvector gives

    h^T k + rho ||k||^2 =0,

using f perpendicular k,g and h perpendicular g from the previous proof. Thus R(alpha)/q(alpha)=c, the same constant, at both roots of p. The polynomial R-c q of degree at most two vanishes at both roots of the monic p and has leading coefficient -c. Therefore R=c(q-p), also when c=0. Evaluating this at beta gives 0=-c p(beta); since the roots are disjoint, c=0, contrary to R!=0. This proves the claim for all simple roots.

If there is a common root mu0, its rank-four residue is the difference of the rank-two spectral projections Pi'_0-Pi_0 on K and is invertible there. Equal matched diagonal weights show ||Pi'_0 x||=||Pi_0 x|| for x=P_K e_v. If both projections vanished, their difference would kill nonzero x, impossible. Thus the leaf has a nonzero projection into the double invisible eigenspace as well. (A main eigenvalue may equal an invisible eigenvalue, but its common main projection cancels from T.)

It follows that every invisible eigenspace of the v-deleted card is simple. For completeness: if an invisible card eigenvector is extended by zero to w, then (A-mu I)w=gamma e_v and w is perpendicular to full ones. At an invisible full eigenvalue with a full invisible eigenvector nonzero at v, dotting with it gives gamma=0, so the card invisible dimension is exactly one less than the full invisible multiplicity (at most one). At any other eigenvalue, two independent invisible card eigenvectors would give a nonzero linear combination with gamma=0, yielding a full invisible eigenvector at that eigenvalue, impossible. This handles coincidences with main eigenvalues and does not assume the full card spectrum is simple.

## 4. Exclude the nonzero mixed coefficient by card cycles

Retain R!=0 and v on the leaf. The involution Q from section 1 fixes e_v: the projection on K of e_v is a scalar times f, and f is in the fixed shore. Write Q_0 for its survivor block. It is symmetric, conjugates the two actual cards, fixes ones and has movement space L=span(h,k) on survivors. For any actual old-to-new card permutation U, put B=Q_0 U. Then B commutes with the old card adjacency, is orthogonal and fixes its walk space. The invisible card eigenspaces are simple by section 3, so B is symmetric. We have

    U=Q_0 B,   U-U^T=(Q_0-I)B-B(Q_0-I),
    Q_0 U Q_0=U^T.

The skew identity gives rank(U-U^T)<=4. Its equality case forces L contained in the skew range N=range(U-U^T) by the same sum-rank argument as the double-conjugator lemma, here using the single reflection Q_0.

The changed paired sites in this deletion are exactly

    Y=supp(h) union supp(k).

Indeed the row of T is a signed copy of h/p+R k/(p q). On a nonzero h site it cannot vanish identically as a rational function because the h term has leading order z^-2, whereas the k mixed term is O(z^-3). On a k-only site the mixed term is nonzero. All Y responses have distinct slopes. As before, compress through unchanged paired points in the actual cycles: a one-cycle is impossible and a two-cycle would require two points of intersection of distinct fixed lines. Thus every changed site is in an actual cycle of length at least three. We make **no** assertion of even lengths or separate weighted walk sums for this nonscalar pencil.

The h support has even size >=6 and there is at least one pure k vertex outside it. Thus |Y|>=7. With at most two nonreal eigenvalue pairs of U, its non-involutory cycles must consequently be of lengths (3,4) or (4,4): a single cycle is at most six, and any total beyond eight is impossible. In both cases the skew rank is four and L is contained in N.

### 3-cycle plus 4-cycle

In this case exactly seven sites are in non-involutory cycles, so all seven are changed sites. There are no unchanged migrants. On N the symmetric operator U+U^T has distinct eigenvalues -1 and 0, with its two-dimensional corresponding spaces the nonreal plane of the 3-cycle and the nonreal plane of the 4-cycle. Since Q_0 U Q_0=U^T, Q_0 preserves both planes. On each it conjugates a rotation of nonreal eigenvalues to its inverse and is a symmetric orthogonal involution. It therefore cannot be ±I there, and has a one-dimensional -1 eigenspace and a one-dimensional +1 eigenspace on each plane. The whole -1 eigenspace of Q_0 is L, so the restriction of L to the 3-cycle is one-dimensional. Equivalently the two column vectors h,k restricted to that 3-cycle are linearly dependent.

All three sites belong to Y, so their two-coordinate evaluations (h_u,k_u) are nonzero and must have the same projective direction. They are signed 0,±1 vectors. Choose a coordinate nonzero in that direction; its entries on the three sites must all be ±1. Since L is contained in N, that coordinate column restricted to the 3-cycle is in the 3-cycle nonreal plane, which has zero sum. Three ±1 entries cannot sum to zero. Contradiction.

### Two 4-cycles

The skew range of each 4-cycle consists precisely of vectors with opposite coordinates negated. Thus, since h,k lie in N, on either actual 4-cycle every opposite pair of two-coordinate evaluations is q,-q. This statement allows unchanged migrants with two-coordinate evaluation zero. Every nonzero projective direction among the two-coordinate evaluations must have even total size, since all nonzero sites are on the two 4-cycles.

But in the F5 row list there are exactly four nonzero projective directions in (h,k) coordinates: H-only (from h,h-g,h+g, at least three sites), K-only (from k, at least one), H+K and H-K (at least one each). Their even total sizes must consequently be at least 4,2,2,2, respectively. This requires at least ten changed sites, whereas the two 4-cycles contain only eight. Contradiction.

Both possible cycle types are eliminated; hence R=0. By the previous single-mixed-direction theorem this proves both mixed coefficients vanish for the maximal F5 core.

## 5. Remaining exact structure and scope

The only remaining F5 possibility is

    T=f odot h/p+k odot g/q,   p!=q,
    f perpendicular h,k,g; h perpendicular k,g; k perpendicular g.

The equality h perpendicular k follows from the simple-residue orthogonality equations of the preceding proof when both mixed coefficients vanish. These four lines are mutually orthogonal. The two planes span(f,h) and span(k,g) are common invariant subspaces of both adjacency restrictions: for disjoint roots each plane is spanned by its two independent unprimed eigenvectors, likewise primed. For one common root the simple p-only and q-only eigenlines each lie in their own plane; their perpendicular lines within each plane lie in the common-root eigenspace, which is their two-dimensional joint orthogonal complement. Thus the two planes are invariant also in the shared-root case. Each discrepancy within a plane is a rank-two checkerboard switch, with arbitrary exterior still present. We do not assert that ordinary-deck equality can be inherited by the individual switches, or that either is a graph isomorphism.

Attribution: the classification and full F5 core come from [Stanić, 2026, Theorem 4.3 and Figure 1](https://doi.org/10.26493/1855-3974.3666.43a). The exact coordinate pencil is established in the preceding file. [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) has prior low-corank quadratic-frame and finite-core routes, with full retained proof unavailable. Direct renewed source checking on Dec 28 included [Monikandan, arXiv:2601.00620](https://arxiv.org/abs/2601.00620), [Dufresne, arXiv:2604.16567](https://arxiv.org/abs/2604.16567) and the current ProofAtlas open status; no exact earlier F5 reduction located in this bounded review, no priority claim.

Audit: all uses of two-line intersection require distinct slopes only among changed vertices, proved by the exact F5 support argument, not among all vertices. The scalar compressed-cycle weighted identity is applied only to a common rational coefficient. The nonscalar branch uses no unjustified independent separation of rational walk-response sums. In the nonzero mixed branch the proof of nonvanishing at every q-only pole distinguishes shared and disjoint root cases, uses the correct orthogonality relation and exact degree bound on R, and includes the residual double-root projection test. The symmetric commutant argument is about *invisible* card eigenspaces only. Skew saturation applies to the actual card permutation. The angle argument for (3,4) works because there are distinct cosine eigenvalues and all seven sites change; on (4,4) the opposite-pair test permits migrants. The remaining decoupled branch, all other smaller cores and general Kelly–Ulam are open. Keep on research pending independent review.
