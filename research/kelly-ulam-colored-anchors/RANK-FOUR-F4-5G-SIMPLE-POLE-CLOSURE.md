# Entire proper five-type 5g reconstructed: simple-pole cut obstruction

30 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). For common ordinary walk corank four and aligned rank-four discrepancy with signed core F4:02467 (5g), every graph mate is isomorphic. The scalar branch was [closed separately](RANK-FOUR-F4-5G-SCALAR-BOWTIE-CLOSURE.md). Here all three-root and four-simple-root invisible spectra are excluded by a finite structural cut classification independent of multiplicities, graph order and exterior. Five of eight proper five-type cores, all eleven six-type and all larger proper connected cores are now reconstructed/excluded. General corank four and Kelly–Ulam remain open. Self-audited written proof and exact structural arithmetic, no independent review/formal verification or priority claim.

## 1. Cut structure of a simple eigenvalue

Use the signed indicator basis a,b,c,d,e and the five-type circuit description in section 1 of the preceding scalar 5g proof. All multiplicities n_t are positive. The space K is exactly the subspace of coefficient vectors q=(q_a,...,q_e) satisfying sum_t q_t=0, with inner product sum_t n_t q_t q'_t for coefficient vectors q,q'. The discrepancy type graph has nonzero pairs

    ab, ad, bc, bd, be, ce.

All other pairs have zero discrepancy, and the diagonal is zero. For every eigenvalue of A|K the corresponding spectral projection in A'|K has the same sitewise diagonal, by the aligned full diagonal resolvent equality and the equal action on K-perpendicular.

At a simple eigenvalue choose old and new unit eigenvectors phi and phi'. In coefficient coordinates their values satisfy |q'_t|=|q_t| at every type. Every type with nonzero value is therefore either sign flipped or unflipped. Both coefficient sums vanish, so the sums of the old coefficients on the flipped and the unflipped subsets vanish separately. If the spectral projection changes, neither subset is empty and each contains at least two types. Up to a global sign of the new unit vector the flipped set F has size two, and its disjoint unflipped set H has size two or three. The projection difference is supported exactly on the cross pairs F × H (each entry there is a nonzero multiple of q_i q_j). All other pairs have zero difference. If the projection is unchanged, use an empty cut; no restrictions are placed on that eigenvector.

There are exactly 25 nonempty unoriented cuts (15 disjoint 2+2, and 10 disjoint 2+3), plus the empty one. Orient the 2+2 cut by smaller bit mask first; orient a 2+3 cut with the two-element side first. Complementing the flipped side is an irrelevant global sign change of phi'.

Two distinct simple eigenvalues have old vectors perpendicular and new vectors perpendicular. Adding and subtracting their two inner products gives the following necessary condition: on their common nonzero support, neither the group with opposite flip status nor the group with equal flip status can have exactly one element, since that group would have weighted inner product equal to a single nonzero term n_t q_t r_t. This condition uses strict positivity of multiplicities and no assumption on the signs of the products. Skip it when one cut is empty.

## 2. Three distinct invisible roots

There are two simple roots alpha,beta and a doubled root rho. Write R_alpha,R_beta for the simple projection differences. The sum of all invisible projection differences is zero, so

    D=(alpha-rho) R_alpha+(beta-rho) R_beta.

Both coefficients are nonzero. At each of the six discrepancy edges at least one simple cut must separate its endpoints. At a nonedge, separation by exactly one cut is impossible, because then its entry would be a single nonzero summand. These coverage restrictions, plus the pairwise common-support condition from section 1, leave no pair of cuts.

For reproducibility, enumerate all unordered pairs drawn from the 26 patterns, with repetition. Six pairs meet the coverage restrictions; zero meet the orthogonality condition as well. The [standalone exact certificate](fiveg-simple-pole-cut-check.js) checks this by bit masks; a direct second in-conversation implementation using ternary assignments of types to flipped/unflipped/zero and set intersections yielded the same counts. This is an enumeration of signed projective support patterns, not of parent graphs or numerical eigenvalues. The empty cut is included, so no assertion of changed simple projection was silently assumed.

## 3. Four simple roots

Let R_j be the four simple projection differences with pairwise distinct eigenvalues theta_j. Then sum_j R_j=0 and D=sum_j theta_j R_j. Each nonzero discrepancy edge must occur in at least two cut supports: one nonzero entry alone cannot sum to zero. At a nonedge a count of one is likewise impossible. A count of two is also impossible: two nonzero entries x,y would satisfy x+y=0 and theta_i x+theta_j y=0, and distinct theta_i,theta_j force x=y=0. Thus the six edges have cut counts >=2; nonedges have counts 0,3 or 4.

Enumerate all unordered quadruples of the same 26 cuts with repetitions. Twenty-six quadruples meet the count constraints. Four also meet the pairwise common-support condition. With bit masks a=1,b=2,c=4,d=8,e=16 and each cut written (F,H), they are exactly

    (3,12), (5,10), (6,25), (6,25)
    (3,24), (10,17), (18,13), (18,13)
    (3,28), (3,28), (5,18), (6,17)
    (6,24), (10,21), (10,21), (12,18).

Both the standalone certificate and the separate ternary-assignment implementation return these same four unordered patterns. For each, choose the duplicated 2+3 cut P and a 2+2 witness Q as follows:

    P=(6,25), Q=(3,12)
    P=(18,13), Q=(3,24)
    P=(3,28), Q=(5,18)
    P=(10,21), Q=(6,24).

The following additional necessary condition makes each impossible, independently of the enumeration. Denote the two sites on P's flipped side by types i,j; any old vector with this cut has coordinates t,-t on these types, with t nonzero. Its other three coordinates on the unflipped side sum to zero. The Q old vector has exactly four nonzero coordinates. It includes both types i,j and two of the three remaining types, say k,l. On the shared support, the equal-status and opposite-status groups each consist of one of i,j and one of k,l; this is immediate from the listed masks (also checked in the certificate).

Orthogonality of old and new vectors now gives two separate weighted two-term inner-product equations. Since the Q coordinates and the positive type sizes are nonzero, each equation uniquely determines the corresponding unflipped coordinate (q_k or q_l) as a fixed multiple of t. The third unflipped coordinate is then also a fixed multiple of t by its zero sum. Hence all old eigenvectors with cut P orthogonal to this fixed Q in both graphs belong to the same one-dimensional line. But the repeated P cut belongs to two distinct simple roots, whose old unit vectors must be perpendicular. Contradiction.

For illustration in the first line, Q=(3,12) has old coefficient vector (x,-x,y,-y,0) with x,y nonzero; P=(6,25) has (r,t,-t,s,w), r+s+w=0. The two restricted inner-product equations are n_a x r - n_c y t=0 and -n_b x t - n_d y s=0. Thus r and s, then w, are uniquely determined up to the parameter t. The other three listed pairs have the same two-term structure. This last step excludes the four remaining structural patterns for arbitrary positive real type weights, so in particular for all integer multiplicities.

## 4. Conclusion and audit

With one invisible eigenvalue A|K and A'|K would be the same scalar, against rank-four D. With exactly two distinct roots, the common quadratic directly gives T=D/p, and full-rank difference excludes multiplicities 1+3, since a difference of rank-one projections has rank at most two. This is precisely the scalar branch already handled by the literal-swap/reciprocity argument. Three and four roots have now been excluded in sections 2–3. Therefore the entire F4:02467 (5g) branch reconstructs.

The 25 cut count explicitly includes every possible nonzero spectral projection change on this five-type circuit; orientation is harmless because new eigenvector sign does not change a projector or orthogonality. We never constrain the unchanged simple eigenvector via an empty cut. Each coverage argument is a necessary linear identity in spectral projection differences; in particular the nonedge count-two prohibition explicitly requires four distinct roots and is not used in the three-root case. The repeated-cut conclusion depends on two different old eigenvectors being perpendicular at distinct roots, not on coinciding normalized spectral coefficients. No numerical eigenvalue or parent-graph enumeration is involved. The exact structural certificate has 6 three-root coverage pairs, 0 orthogonality-compatible; 26 four-root coverage quadruples, 4 orthogonality-compatible and all 4 have a proportionality witness. The independent implementation here is a second direct self-check, not independent mathematical review.

Attribution: [Stanić, rank-four signed classification, Theorem 4.3 and Figure 1](https://amc-journal.eu/index.php/amc/article/download/3666/2272), and [ProofAtlas low-corank work](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof not accessible). Renewed Dec 30 searches show [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), an advertised distinct-full-walk theorem without rank restriction whose full text is still unavailable here. Possible overlap, no priority or validity conclusion. The odd scalar cases include repeated responses outside that advertised scope. Keep this research checkpoint unpromoted pending consolidated mathematical review; the unrestricted conjecture, corank-four rank-two discrepancy, and smaller/remaining core cases are not solved by this argument.
