# Mixed-versus-eight unbalanced signed cycle excluded

31 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The unbalanced four-type signed cycle at walk corank four cannot have one shore of type sizes (2,4) and the other (4,4) for nonisomorphic aligned ordinary-deck mates. Together with the all-four closure and size bound, only both mixed shores (2,4) remain for this signed type. Arbitrary graph order and exterior. Self-audited, no priority or independent review.

## 1. Exact remaining input

Use [the shore bound](RANK-FOUR-UNBALANCED-C4-SHORE-BOUND.md) and [the all-four closure and paired profile table](RANK-FOUR-UNBALANCED-C4-ALLFOUR-CLOSURE.md). Let L signed types be y2,x4 and R signed types r,g of size four, with

    D=y odot (r+g)+x odot (r-g).

The unnormalized signed basis is y,x,r,g, with F|L=[[a,b],[c,d]], b=2c, and F|R=[[e,f],[h,k]], f=h. These are midpoints on the shores, unchanged adjacency restrictions. The earlier exact paired profile check leaves 52 tuples, classified by the numbers of unseen simple invisible roots at the four types:
- 32 have array 0200 and four simple roots.
- Four have array 1100 and three distinct roots.
- Sixteen have four simple roots, with b(x)=1 (arrays 0100,0110,0101).

In all three branches the tiny y omissions qualify for exact two-four-cycle motions on R with the symmetric Q_R residual (b<=1 and other source type size4), by the preceding theorem. If all x omissions also qualify using those motions, the earlier mixed source paired table gives zero allowable coefficients. We prove this for the latter two branches; the first has its own direct contradiction.

## 2. High x branch: both pure target four-cycles force impossible diagonal coefficients

In each of the 32 high-x tuples b=±2, and at least one of the two F|R diagonal entries is outside {0,-1}, as checked directly in [the mixed-eight certificate](four-cycle-mixed-eight-closure.js). Put t=r-g and epsilon=-b/2, so epsilon=±1. Literally transpose the tiny y in the new parent, leaving the old parent unchanged. The new realigned graph is Q_x A Q_x, and every x omission retains its actual card match. Since x sees exactly two simple roots, its cyclic invariant plane is

    V=span(x,s), s=t+epsilon*y.

Indeed Ax=d x+b y-2t=d x-2s and V has dimension two. Let W=V-perp within K; its two roots are simple and unseen, distinct from both active roots. The exterior-of-x space is K_ext=span(y,r,g)=span(s) orthogonal direct sum W. The realigned discrepancy row at any x omission is a nonzero rational scalar times s. The signed-cycle restriction forces each of the three types r,g,y to be wholly on one actual cycle, since K consists of separate disjoint signed lines and each appears in s.

For an actual matched x-card permutation P use q1=Q_s and q2=Q_Kext, rank one and rank three reflections, respectively. Both fix v and are valid conjugators (Q_x and Q_s each flip the active-plane coupling; Q2 additionally negates the commuting W plane). As in [the active-four support bound](RANK-FOUR-F4-5C-ACTIVE-FOUR-BOUND.md), complementary residuals satisfy

    rank(skew B1)+rank(skew B2)<=4,
    rank(skew P)<=2+rank(skew B1)<=6.

All eight R sites have unique full responses and change, so the actual skew rank is four or six.

At rank four the two actual four-cycles occupy exactly R. Because each full R type is on a single cycle, one cycle is precisely r, the other precisely g. If B1 skew rank were two, its rank-bound equality would put s in N=range(skew P), impossible as epsilon*y is nonzero outside R. Rank zero is impossible by the same bound. Thus B1 skew rank four and B2 symmetric. Restrict to R, where q2=Q_R and B2=q2 P is symmetric. The rank-four skew expansion saturates on R and puts both r,g in their respective four-cycle skew planes.

At rank six saturation forces B1 skew rank four, B2 symmetric, and N includes s and W hence all of K_ext. Thus both y sites are in N as well as the eight R sites. The two whole R types cannot share a single cycle (an eight-cycle consumes rank six with no room for y). Separate cycles either are two exact R four-cycles with a third cycle of length three/four containing y, or have lengths four and six, the latter containing one R type plus the y pair. A four-plus-five union is too small. In the six-cycle case y is in N, so its two sites are on the same parity with opposite signs. That parity class contains exactly one of the four R sites, impossible because that signed R line must sum to zero separately on each parity. Thus R again consists of two exact pure cycles, with r,g in the corresponding skew planes.

In both cases P preserves each R type. The induced four-site graph on each is unchanged by the realignment, so is invariant under its four-cycle. Such an induced graph has a constant cycle-edge flag and an opposite-edge flag t0 in {0,1}; on the two-dimensional quarter-turn plane, cycle edges sum to zero and the opposite-edge operator acts by -t0. The signed line lies in that plane, so its F diagonal coefficient on its own type is in {0,-1}. This holds independently for r,g. All 32 input profiles violate this pair of diagonal requirements. The entire high-x branch is excluded, without a numerical check of the parent graph order.

## 3. The four repeated-spectrum tuples split into two invariant planes

For the four profiles of array 1100 the exact input has F|L diagonal, and F|R has equal diagonal entries. Thus t=r-g,u=r+g are invariant directions for F|R, and V=span(x,t), W=span(y,u) are orthogonal invariant coupling planes. Each has two distinct roots; their union has three roots, one shared doubled root and one distinct simple root of each plane. At an x omission the shared root is visible and doubled, so only the other W root is an unseen simple root.

Use the original pair now, with conjugators q1=Q_t Q_u and q2=Q_t Q_y, both rank two, fixing v. Their relative product negates W. At the sole unseen simple root the determinant comparison toggles the residual determinant, so rank(skew B1)+rank(skew B2)<=2. In particular one residual is symmetric, giving rank(skew P)<=4. All eight R sites change and are unique, so rank four gives two exact four-cycles on R. The original Q_R residual B1 then acts involutorily off R. Any nonzero skew would contain the unseen simple eigenvector, whose y projection is nonzero since the W coupling is nonzero. This is impossible with skew supported entirely on R, so B1 is symmetric. Thus all x as well as y omissions qualify, contradicting the zero row of the mixed-source paired table.

## 4. Sixteen simple-spectrum low-x tuples: exact local skew-square exclusion

For the remaining 16 tuples x sees three simple roots. Work with the original parents and q=Q_R on an x deletion. The possible skew ranks are four or six because eight R sites change and the residual skew rank is at most two. At rank four we have two exact four-cycles on R; the residual skew is supported on R and must be zero by the nonzero source component of its unseen simple root. Thus this rank gives a qualifying motion. It suffices to exclude rank six for every one of these profiles.

If rank six occurs, saturation of 2+2+2 puts R and the original unseen eigenvector in N. That eigenvector's L projection has no x coordinate and is nonzero on y, so N contains all R and y signed lines. There are ten required signed sites; every non-involutory cycle has signed sum zero for every one of the three separate lines, and every even cycle has each parity sum zero separately. Enumerate the cycle lengths with skew rank six and at least ten sites:
- A single cycle has length at most eight, impossible.
- One rank-four cycle and one rank-two cycle can have ten sites only as six-plus-four, all signed. Each parity of the six-cycle has three signed vertices and cannot be balanced in each separate type, contradiction.
- Three rank-two cycles give lengths 3,3,4 (ten sites), 3,4,4 (eleven), or 4,4,4 (twelve). Two triangles with all ten sites signed are impossible by the odd number of signed sites in each triangle. The twelve-site case is the earlier saturated quarter-turn compression: q reflects R in N, the four-dimensional perpendicular compression has rank at least two, so the rank-two residual skew would avoid R, contrary to its containing an original unseen vector with nonzero R projection.

Only a triangle and two four-cycles, eleven sites with exactly one passive site, can remain. The triangle contains a balanced pair of one signed type and the passive site. Each four-cycle contains two opposite pairs, each pair of the same type with opposite signs. This follows from the individual signed parity balances, as each opposite pair is a parity class on the four-cycle. Unlike section 2, no assertion that a whole R type must lie on one cycle is made for this nonscalar row.

The [mixed-eight certificate](four-cycle-mixed-eight-closure.js) enumerates every such motion: choose the triangle pair (four possible opposite-sign pairs in either R type, one in y), both orientations of its cycle with passive label 10; partition the remaining eight signed sites into four opposite-type-sign-balanced pairs; choose which pair shares a four-cycle with the first anchored pair, then both orientations for each four-cycle. All other sites are involutory and both q and the residual skew are trivial on them. There are exactly 480 configurations before the residual test. Let K_s be the skew part, without division by two, of the integer-scaled residual 2qP, where

    2q=2I-r r^T-g g^T.

Its rank is at most two, equivalently every four-index skew Pfaffian is zero. Exactly 192 motions satisfy these necessary rank conditions. The test uses integers only.

For each prior coefficient tuple the full unseen original eigenvector has coordinates (w0,0,w1,w2) in y,x,r,g. It spans the kernel of the rows for the x coordinate of A,A²,A³ on the three evaluation directions y,r,g. Since only one simple root is unseen and all roots are simple, the kernel is one-dimensional. Take an exact nonzero integer cross product of two independent rows, verifying it annihilates all three. This gives the actual site vector phi=w0 y+w1 r+w2 g. At least w0 and some R coefficient are nonzero. Since rank six saturated the skew bound, the residual has a two-dimensional rotating eigenspace at the unseen root containing phi. In particular

    K_s² phi = -gamma phi, gamma>0.

Test this necessary condition by checking K_s² phi is a nonzero scalar multiple of phi, cross-multiplying integer coordinates. None of the 192 candidate motions passes it for any of the sixteen coefficient profiles. Therefore no rank-six actual motion exists in this branch. Every x omission is again a symmetric exact-two-four-cycle qualifying motion. The mixed-source paired table applied to both source types is impossible.

Direct result of the standalone certificate:

    mixed 52, high 32, repeated 4, simple 16
    local motions 480, skew-rank-at-most-two 192
    remaining 0.

This closes every mixed-versus-eight configuration. The earlier all-four closure treated both-eight; only (2,4) opposite (2,4) remains for the unbalanced cycle.

## 5. Audit

The high branch uses the rank-one realigned conjugator only after x cyclic dimension two proves its active plane invariant. The y transposition fixes the required x omission. Rank-four high saturation is invoked for B1 only when rank two would make the 2+2 bound an equality, and for the symmetric Q_R residual on R after the correct rank-three complementary reflection has been restricted. Rank-six high geometry explicitly charges both y and the R directions via saturation. The final diagonal test uses induced graphs on each actual four-cycle, which are unchanged by the realignment.

The repeated branch uses two rank-two conjugators and only the unseen simple root for determinant comparison; no assertion that the whole invisible spectrum is simple. The simple branch uses no scalar row cycle restriction. All signed-line supports lie in N by rank-six saturation, justifying parity and sum checks even though y has repeated full responses. The rank-two Pfaffian test is exact. The original eigenvector test is only a necessary square condition, not an assumed knowledge of an exterior companion eigenvector. All possible passive positions are represented by the sole dummy, other involutions independent. The result is not a bound or enumeration of full graph order.

The certificate was directly executed, using the earlier paired profile output. Credit [Stanić's signed classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) earlier low-corank routes, [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) advertised distinct-response theorem (full proof inaccessible). No exact earlier mixed-versus-eight result found in bounded search, no priority guarantee, no independent review or formal verification. General conjecture, both-mixed four-cycle, path, two rectangles and rank-two corank-four branches remain open. Retain on research.
