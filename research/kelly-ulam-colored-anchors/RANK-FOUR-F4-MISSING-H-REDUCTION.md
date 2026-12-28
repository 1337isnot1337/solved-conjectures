# Seven-type F4 without pure h: scalar closure and nonscalar six-site card reduction

28 December 2026. **Partial, not finished** for Kelly–Ulam #1643. For the seven-type representative 7c (F4:0124567 in the [proper-core ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md)), at full ordinary walk corank four and rank-four discrepancy, the scalar pencil case is reconstructed. The nonscalar case reduces to exactly twelve active vertices, two disjoint quadratic spectra, and only two possible actual non-involutory cycle structures on each f-support deletion. Arbitrary unchanged exterior is allowed. The nonscalar case and general conjecture remain open. Self-audit only, no independent review or priority claim.

## 1. Exact pencil and midpoint

Use the coordinates of [F4/F5 pencils](RANK-FOUR-F4-F5-PENCILS.md), with the pure h type removed. The remaining nonempty projective rows are

    g,k,h-k,h+g,h+k,f,f+k.

The axes f,g,k give their three diagonal equations; the evaluations h±k additionally give H_hh=H_hk=0 by addition and subtraction. The remaining mixed rows give H_hg=H_fk=0. Thus the coefficient kernel is precisely the full F4 kernel, and its polynomial-inverse proof applies unchanged:

    D=f odot h-f odot g+k odot g,
    T=f odot h/p+k odot g/q+R f odot g/(p q),

where p,q are real monic quadratics with distinct roots individually. If p=q then T=D/p. Otherwise the exclusive-root orthogonality argument gives h perpendicular k and the midpoint F=(A+A')/2 commutes with the involution negating span(f,k), fixing span(h,g). All notation is as in that proof.

Put X=supp f, Z=supp g, a=|X|, d=|Z|, e=|f+k| and j=|h+g|. Both a,d are positive even, both types in each support are nonempty. At either h±k evaluation every midpoint entry to X or Z equals 1/2, so Ff,Fg vanish there. The two evaluations independently force the h,k coefficients of both vectors in K to be zero. Thus F preserves L=span(f,g). Define h0=h-jg/d, k0=k-ef/a and c0=e/a+j/d-1. Then D=f odot h0+k0 odot g+c0 f odot g.

The only possible full walk response repeats are the two sites of X when a=2, or Z when d=2. Indeed a K vector having nonzero h but zero k coefficient meets both mixed types and at least one G type. A nonzero k but zero h coefficient meets both mixed types and pure k. When both coefficients are nonzero it meets pure k, at least one mixed type, and at least one G type. Otherwise it belongs to L, with disjoint X,Z supports. This proves the claim via the two-coordinate K criterion.

## 2. Scalar branch

Assume T=D/p. The scalar anticommutation identity on L from [the scalar F4 proof](RANK-FOUR-F4-SCALAR-RECONSTRUCTION.md) implies that if c0 is nonzero then Ff,Fg are individually eigenvectors. If a=2, then e=1 and the pure g evaluation of Af=Ff-Df/2 would be half-integral unless c0=0. Thus a=2 forces j=d/2. Similarly d=2 forces e=a/2. These deductions use neither scalar D² nor a Gram-size identity.

Use the actual-card skew rank bound and double-conjugator saturation in [the seven-type missing-mixed proof](RANK-FOUR-F4-MISSING-MIXED-RECONSTRUCTION.md): rank skew at most four, and at rank four the skew range contains K_v, whose support union includes all types other than the omitted type. Distinct full slopes among changed sites place them all in non-involutory actual cycles; rank two accommodates at most four sites, rank four at most eight.

If a,d>=4, a mixed h±k omission changes X union Z, at least eight sites with distinct slopes. Rank four is forced but its support must include pure k and the other mixed type as well by saturation, impossible.

Write m for the total size of the two mixed h±k types, b for pure k; m>=2,b>=1.
If d=2,a>=4, omit pure g. Its changed support has a/2+b+m sites (pure f, pure k, both mixed types), at least five and even, hence at least six. The other types total 1+a+b+m>=8. Equality would require a=4,b=1,m=2 and then the changed size is five, contradicting parity. Thus other types exceed eight and rank four is impossible, while rank two cannot accommodate six changed sites.

If a=2,d>=4, omit pure f. The changed support has d/2+m sites of distinct slopes, and the other types total 1+d+b+m. For d>=6, the latter exceeds eight, while the changed size is at least five and even, impossible. So d=4. If m>=3, the same two bounds contradict one another. Thus m=2, one site in each signed mixed type. Balance of k on its support b+2+1 forces b odd. If b>=3, omit pure g. Its changed size is b+2+1>=6; though the two f sites share a response, only pure f changes, so changed slopes are distinct. All other types total 4+b+2>=9, giving the same contradiction. Hence b=1.

The final candidate has a=2,d=4,e=1,j=2,b=1,m=2. In particular ||h0||²=3, ||k0||²=7/2 and h0·k0=h·k=0, since the two mixed types are singletons of opposite coordinate product. With c0=0, write Ff=rf f+beta g,Fg=2beta f+rg g by symmetry. At a pure g site one of the two X entries of F equals 1/2 and the other is binary, hence beta=±1/2. On L in normalized f,g basis the L-L block of D² is diag(6,14). The off-diagonal of the valid scalar centered sum-of-squares identity

    (F-tI)²+D²/4=delta² I

gives beta sqrt(2)(rf+rg-2t)=0, so rf+rg-2t=0. Consequently the difference of the two diagonal entries of (F-tI)² on L is zero, but that of D²/4 is (6-14)/4=-2. Contradiction.

Only a=d=2 remain, with c0=0. The reflection negating L is exactly the two disjoint transpositions of their opposite signed pairs. It commutes with F and reverses the cross-block D, hence conjugates A to A'. This closes the entire scalar 7c branch.

## 3. Nonscalar structure

Suppose p!=q. Sections 1–3 of [full F4 nonscalar reduction](RANK-FOUR-F4-NONSCALAR-CORE.md) apply: the proof of F preservation uses the two mixed rows, the integrality tests use the retained pure g and f axes, and the proper conjugator for a mixed omission evaluates both h,k nonzero. The exclusive roots are simple and nonzero at a mixed apex; if one root is shared its rank-four residue ensures nonzero projection. Consequently the invisible card spectrum there is simple, the proper conjugator has movement rank at most two and all changed sites X,Z are in at most eight non-involutory sites. Integrality forces both types in X and Z to be positive even, so a=d=4, e=j=2. We obtain four mutually perpendicular columns and invariant planes:

    D=f odot h0+k0 odot g,
    T=f odot h0/p+k0 odot g/q,
    Ff=rf f,Fg=rg g,Fh0=rh h0,Fk0=rk k0,
    h0=h-g/2,k0=k-f/2.

As h·k=0, the mixed types have equal sizes n>=1. Pure k size b is even by column balance and b>=2. At any g-support omission, the changed row of T has support X union pure k union both mixed types, size 4+b+2n. This is the exchanged f/g version of the full F4 nonscalar proof: all simple root evaluations nonzero, shared root projection nonzero if present, conjugator reflecting f,k0 fixes the apex, and skew rank at most four. Hence b=2,n=1 and exactly eight non-involutory sites in two four-cycles. By rank saturation the movement plane span(f,k0) lies in the skew range; its evaluations at opposite positions are negatives. The two distinct directions on X (pure f and f+k) force opposite signs within each pair. There are exactly 12 active vertices; full graph order remains arbitrary.

For every f-support deletion the corresponding conjugator reflects the plane P=span(g,h0) and fixes the apex. Again the invisible card eigenspaces are simple, including the possible shared-root case, by the same full F4 argument. The six changed sites are Y=Z union the two mixed singletons. All full slopes are distinct. Rank skew is exactly four and rank saturation places P in its range. For an actual card permutation U we have Q U Q=U^T, where Q is the reflection negating P (since Q^T U is a symmetric commuting card symmetry).

## 4. Disjoint spectra

Now ||f||²=||g||²=4, ||h0||²=3, ||k0||²=5. Hence

    p=(z-rf)(z-rh)-3, q=(z-rg)(z-rk)-5.

As in the full F4 proof, rf,rg are integers in [-2,1] from their signed four-site supports; rh,rk are integers by evaluating 2Ah0 or 2Ak0 on the opposite support where the half-unit nonzero coordinate occurs. On pure k and mixed sites the equation Ak0=rk k0-(5/2)g has g=0, and the unit k0 entry there gives -3<=rk<=2, using total positive and negative mass three each.

In fact rh is either -1 or 0. Let H=2h0 on Y. On each mixed site m, H_m=2h_m and the four edges to Z are forced: A(m,z)=1 iff g_z=-k_m. On Z, H=-g on pure g and H=g on h+g. With g balanced on four sites, either each G type is balanced or the two G types have opposite constant signs. In the first case H sums to zero on Z and the two mixed h signs are opposite by balance. Each mixed site has one neighbor in each G type contributing zero in total to AH; its only other possible H neighbor is the other mixed site, contributing 0 or -H_m. In the second case H is constant on Z and both mixed signs are the opposite sign by balance. The two G neighbors contribute -H_m and the other mixed site contributes 0 or H_m. The equation AH=rh H-3f on a mixed site thus gives rh in {-1,0} in both cases.

If p,q share a root, their distinct monic integer quadratics have an integer common root. Both discriminants must be squares. For p the only square among (rf-rh)^2+12 is 16, attained by (rf,rh)=(-2,0) or (1,-1), giving roots (-3,1) or (-2,2). For q the only square among (rg-rk)^2+20 with difference at most four is 36, attained by (rg,rk)=(-2,2) or (1,-3), giving roots (-3,3) or (-4,2). A shared root requires respectively

    (rf,rg,rh,rk)=(-2,-2,0,2) or (1,1,-1,-3).

Each is impossible using the fixed f and k0 columns. The four sites K*=pure k union both mixed types have k0 values ±1, with two of each, because the balanced f pairs imply the sum of the half-unit k0 values on X is zero. Total positive and negative masses of k0 are three. At any K* site y, (Ak0)_y=rk k0_y. If rk=2, its neighbors in the k0 support must include every other same-sign entry and no opposite-sign entry, by attaining the maximum signed sum. Thus any x in X has exactly the two same-k0-sign K* neighbors. If rf=-2, its neighbors within X are exactly the two opposite-f-sign sites, one per type, with opposite k0 signs and zero total k0. The resulting (Ak0)_x=4 k0_x contradicts required 2 k0_x (since g_x=0).

If rk=-3, every K* site has every opposite-k0-sign neighbor and no same-sign neighbor within that support. Thus the K* contribution at x is -4 k0_x. In the case rf=1, its only X neighbor is the same-f-sign site in the other type, whose k0 value is -k0_x. Then (Ak0)_x=-5 k0_x contradicts -3 k0_x. All contributions outside X union K* vanish. Therefore the spectra of p,q are disjoint.

## 5. Shape of every f-omission non-involutory cycle

There are exactly two nonreal eigenvalue pairs of U. Since all six Y sites are non-involutory, the only candidate non-involutory cycle length lists are (3,3),(3,4),(4,4),(6). All others with two pairs have fewer than six sites. Coordinate evaluation pairs (g,2h0) are nonzero on Y, in exactly three distinct directions each occurring twice: G0, G1 and the two mixed sites. All other sites have both entries zero. Because P lies in the skew range, P is orthogonal to each cycle's constant vector and to its alternating vector when even.

A (3,4) decomposition is impossible. The relation Q U Q=U^T implies P invariant under U+U^T. Its eigenvalues on the two nonreal rotation planes of a 3 and a 4 cycle are distinct (-1 and 0 respectively). On each rotation plane the involution Q must have one negative and one positive eigenline, because it reverses the rotation. Consequently P is the sum of one line in each plane, and its two evaluations on each cycle must be proportional. Two cycles cannot contain three distinct nonzero evaluation directions.

For (4,4), the opposite positions in each cycle must have opposite evaluation pairs, since P is in the nonreal space. The two zero positions must be one opposite pair. Thus one cycle contains only one nonzero direction and the other contains the other two distinct directions. On the whole nonreal space U^T=-U, and Q U Q=U^T implies U P perpendicular to P. But the skew pairing x^T U y on P for the two coordinate columns equals zero on the cycle with a zero opposite pair, and is a nonzero signed multiple of the determinant of the two distinct evaluation directions on the other cycle. Contradiction.

The only remaining patterns are two three-cycles or one six-cycle, with no additional sites in the non-involutory support. In a three-cycle the three evaluation pairs sum to zero. On a six-cycle each of its two parity triples sums to zero (orthogonality to both the constant and alternating vectors). In either case every such triple must have exactly one site of each of the three distinct directions: two proportional nonzero pairs and one other cannot sum to zero, and each direction has only two sites. Hence each triple consists of one pure g site, one h+g site and one mixed singleton. All actual permutations at f deletions satisfy this very restricted structure; the final simultaneous compatibility across all matched deleted cards is not yet proved impossible.

## 6. Audit and prior art

All rank and actual-card arguments refer to the aligned ordinary deck, not solely to a polynomial deck. The midpoint invariance uses the retained h±k evaluations, and nowhere assumes that the missing h type exists. The scalar D² computation is a block computation at forced sizes, not the erroneous claim that D² is scalar. Parity is of balanced signed columns and adjacency-difference rows. The nonscalar size and spectral conclusions only use the parts of full F4 proof whose row support and nonvanishing hypotheses were checked above. The shared-root exclusion uses binary extremal neighbor sums, with the f-type signs established by the g deletion. The final cycle obstruction uses the actual conjugator and skew saturation, not an arbitrary matching.

Classification credited to [Stanić, Theorem 4.3 and Figure 1](https://doi.org/10.26493/1855-3974.3666.43a). [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) records the earlier spectral-frame route; full retained argument unavailable. Renewed direct primary-source searches found Farrugia's [walk-matrix corank-two classification](https://arxiv.org/abs/2612.33579), not this ordinary-deck theorem, and Wang's [claimed general proof metadata](https://explore.openaire.eu/search/publication?pid=10.5281%2Fzenodo.19642359), whose full argument remains inaccessible and unaudited. Neither the validity of that claim nor priority of our partial argument is asserted. This is a research checkpoint, not a general resolution or an independently reviewed publication.
