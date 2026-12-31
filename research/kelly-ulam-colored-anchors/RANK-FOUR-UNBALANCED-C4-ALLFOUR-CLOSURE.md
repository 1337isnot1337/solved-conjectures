# All-four unbalanced signed cycle excluded by a common seven-site exterior graph

31 December 2026. Restricted ordinary-deck result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). For the rank-four discrepancy of the unbalanced four-type cycle at walk corank four, all four types cannot have size four. The exact necessary midpoint profiles reduce from 6,400 to 64, then 36, then four scalar pencils, all impossible. One mixed (2,4) shore against (4,4) has only 52 remaining necessary profiles. Both mixed shores remain. This is a structural exclusion for arbitrary graph order and exterior, not a general reconstruction theorem.

## 1. Setup and low eight-site omissions

Use [the four-cycle shore bound](RANK-FOUR-UNBALANCED-C4-SHORE-BOUND.md). The four disjoint signed indicators are individually balanced and span the four-dimensional common invisible space K. In the vertex sign basis l1,l2,r1,r2,

    D=l1 odot (r1+r2)+l2 odot (r1-r2).

The midpoint F preserves both shores, and the two rank-two shore reflections are exact orthogonal conjugators. All sizes are two or four; a (2,2) shore is already permutation isomorphic. Sizes four give four individual distinct full walk responses, distinct also from every other site. The cross block is invertible, so each invisible eigenspace projects injectively to either shore and the at-most-two unseen invisible roots of any active omitted site are simple.

Let v be in L and let both R types have size four. All eight R sites change in the full rational row at every such deletion and hence lie on non-involutory actual permutation cycles. Let P match the old card to the new one, q=Q_R, B=qP. As in the previous support theorem, rank(skew B)<=2b(v), rank(skew P)<=4+2b(v).

We say an omission qualifies for the exact eight-site motion table if either b(v)=0 or b(v)=1 and its other source type has size four. At b=0 the rank is necessarily four; its eight sites are exactly two four-cycles. At b=1, rank six would saturate, putting R and the unseen original eigenvector into the skew range. Its other source type of size four produces twelve necessary long-cycle sites. Thus they are exactly three four-cycles. The quarter-turn compression from the shore bound rules this out (rank-two residual skew would be perpendicular to R, contradicting the unseen original eigenvector). Rank four again gives exactly two four-cycles on R. Outside R, P is involutory, so B skew is supported on R. If nonzero it would contain an unseen original eigenvector with nonzero L component, impossible. In either qualifying case B is symmetric.

We do NOT use this reasoning to qualify an arbitrary b=1 omission whose other source type has size two.

## 2. Two high source types also qualify

Suppose both L types have b=2. The shore bound establishes orthogonal invariant planes V=span(x,t), W=span(y,u), where x is the omitted signed type direction, y the other one, and t,u are the corresponding two orthogonal cross directions r1+r2,r1-r2 (possibly exchanged). Indeed the two input cyclic subspaces see disjoint sets of two simple invisible roots, and contain the indicated cross directions by subtracting the source part of Ax,Ay. Every original eigenvector of either plane has nonzero source and target projections.

At an x omission there are two rank-two conjugators q1=Q_t Q_u and q2=Q_t Q_y, both fixing the omitted vertex. Their residuals B_i=q_i P commute with the old card. Their relative product negates W and fixes W-perp. At each of the two unseen simple roots the invisible card eigenspace has dimension at most two and contains the original W eigenvector; the relative product negates that line alone. Thus at most one of the two residuals can rotate at that root, by the complementary determinant comparison. It follows that

    rank(skew B1)+rank(skew B2)<=4,
    rank(skew P)<=4+min(rank(skew B1),rank(skew B2))<=6.

Rank six would force both residual ranks equal two, both expand-at-equality bounds saturate, and N=range(P-P^T) contains both movement planes span(t,u) and span(t,y). In particular it contains R and y. The scalar row at x has fixed target direction t. The signed-cycle restriction therefore requires each full R type to lie in one cycle: t is nonzero on both types, and a restriction in K must take the whole type or none. This scalar fact is used only on this two-high spectral splitting.

If |y|=4, saturation puts twelve sites on exactly three four-cycles, and the previous quarter-turn compression excludes rank six with q1. Suppose |y|=2 instead. The two R types cannot share one actual cycle: their eight sites would consume rank six while N also contains y. Their separate cycles have lengths at least four each. At rank six the only possibilities including both y sites are two exact R four-cycles plus a third cycle of length three/four, or a four-cycle on one R type and a six-cycle on the other R type together with both y sites. The five-plus-four case has only nine sites. For the six-cycle case, y belongs to N, so its two nonzero opposite signs occur on the same parity class. This leaves exactly one R site on that three-site parity class, impossible because that R signed line also belongs to N and must sum to zero on each parity class. In the two-four-cycle case q1 negates one signed line in each quarter-turn plane and fixes the other; B1 is symmetric on R. Its nonzero rank-two skew would therefore be outside R, contradicting the unseen eigenvector's nonzero R projection. This excludes rank six including the tiny source case.

Rank four now requires two exact four-cycles on R and an involution on the complement. As before B1 skew would be supported on R but any unseen original vector has nonzero source projection. Thus B1 is symmetric. Both high source types qualify, including the unequal (2,4) source shore.

## 3. The exact necessary paired-column profile table

Use [four-cycle-paired-profile-filter.js](four-cycle-paired-profile-filter.js), whose underlying exact local-graph, degree and column-count routines are in [fivec-paired-column-count-filter.js](fivec-paired-column-count-filter.js). For clarity the table requires the same R induced graph and its coefficient matrix at all qualifying deletion types/signs, but different allowed actual motions. Each P is two four-cycles on the balanced four-plus-four signed sites. The exact integer Q_R P symmetry, cycle sum/parity in the skew range, induced edge orbit invariance, and full degree order constraints are checked. At a surviving outside vertex the binary column into R must be mapped by B_R=Q_R P; the outside part of B is the actual involutory permutation. Hence the old column multiset with the omitted column removed must be invariant under this B_R. Unknown exterior multiplicities are nonnegative integers only on neutral words (zero dot product with both signed types). Common multiplicities across all omissions are solved by the earlier union-find equality/fixed-value test; no exterior size limit.

All active source columns into R are forced because every cross block changes:

    c_{j,s}=(1 - s(r1+(-1)^j r2))/2, j=0,1, s=±1,

viewed as an eight-entry binary word. Each of the four words has known full source-type multiplicity n_j/2. The omission delta is s(r1+(-1)^j r2). Exact full degree-class order feasibility across all deletions uses degreeD from the earlier checked certificate: d(Pi)-d(i)=new omitted incidence(Pi)-old omitted incidence(i), with full signed balance in each degree class, and common degree pattern across omissions.

For source sizes (2,4) or (4,2) there are 24 admitted R midpoint matrices for one qualifying type and **zero** for two qualifying types. For source (4,4) there are 24 for one type and eight for both. The latter eight are all diagonal matrices:
    
    (0,0), (-1,0), (0,-1), (-1,-1),
    (1,-1), (-1,1), (0,-2), (-2,0).

A midpoint matrix's diagonal and off-diagonal entries here are in the unnormalized signed-indicator basis. The exact allowed coefficient bounds for a shore of size pair (m,n) are a in [-m/2,m/2-1], d in [-n/2,n/2-1], b in [-n/2,n/2], c in [-m/2,m/2], m*b=n*c. They follow from binary signed neighbor sums and self-edge exclusion. Use those bounds on both shores, with A cross coefficients -D/2. For each 4-by-4 rational action compute the number of distinct roots via rank of (I,A,A²,A³) and the visible root count of each signed basis direction via the corresponding Krylov rank; input matrix is integer and elimination is BigInt. As the operator is symmetric in the signed Gram inner product, it is diagonalizable. Every doubled invisible root is visible, so their difference counts exactly the unseen simple roots.

The direct exact outputs, taking the mixed shore in canonical order (2,4), are

| L sizes | R sizes | initial tuples | low-qualification table | plus two-high table |
|---|---|---:|---:|---:|
| 2,4 | 2,4 | 576 | 576 | 576 |
| 2,4 | 4,4 | 1920 | 206 | 52 |
| 4,4 | 2,4 | 1920 | 206 | 52 |
| 4,4 | 4,4 | 6400 | 336 | 64 |

Swapping the two types of a shore only changes type signs/permutation in the unbalanced cross block. Exchanging shores interchanges the unequal rows. In particular, for the all-four profile only invisibility arrays 0000, 2200 or 0022 survive, and **every omitted type qualifies** by sections 1 and 2. All 64 remaining coefficient pairs are the eight matrices above on each shore. The two-mixed and mixed-versus-eight profiles are not closed in this theorem.

## 4. A common seven-vertex exterior graph in all sixteen omissions

For the all-four profile, repeat the local joint action certificate retaining the actual induced graph mask, four actions (one for each sign/type), common degree orders and compatible exterior counts. See [four-cycle-colored-exterior-filter.js](four-cycle-colored-exterior-filter.js). The code directly checks 5,120 compatible joint action choices (each counted once per induced graph and four action choices, not once per allowed degree order).

For each joint choice at the R shore the four active column words are mapped by each of the four B_R actions to four distinct neutral words. These sets of four words are identical across the four omissions, and the omitted word always maps to the same distinguished neutral word d*. The column-count equations imply full exterior counts exactly one for d*, and exactly two for each of the other three words. The code checks all these identities, rather than assuming the word sets agree. It also verifies that the degree pattern selects precisely the two lower-degree vertices of each R type for d*, though the following argument only uses the common counts.

Let E_R be the seven full exterior vertices with these words. At **every** L omission v, the actual outside P maps the seven surviving L vertices bijectively to E_R, according to the four word labels. Why the set E_R is common across all eight omissions, not just four: choose one representative of each sign/type class, then for any other omission in that same class replace its representative while keeping the other three. The joint count and degree constraints are unchanged and remain feasible for the actual choices. The verified common image-set condition forces the replacement to have the same word set and distinguished word, because the other three choices are unchanged. Thus every actual motion has this common seven-vertex destination set. Outside the R shore the two parents agree in adjacency. P maps L minus v to E_R, so their induced graphs are isomorphic. In particular H_L has equal edge counts after each vertex deletion, hence is regular. The same reasoning shows H_R regular using E_L (not assumed identical or disjoint from E_R).

Filter the induced-graph masks to regular graphs; the exact code retains 100 possible target masks with qualifying joint actions, and reduces the eight possible midpoint matrices to six:
    
    (0,0), (-1,-1), (1,-1), (-1,1), (0,-2), (-2,0).

Thus 36 coefficient pair profiles remain.

There is a stronger necessary test: H_L minus v must be isomorphic to the **same induced graph on E_R with the neutral word labels preserved by the local column transport**. Use labels in fixed sorted-word order, with one occurrence of d* and two of the other words. For each induced R mask and word set/deficit, record the union of its allowed four-label permutations separately for each omitted sign/type, over all feasible joint choices. This grouping is a relaxation (it permits independent choices for different omissions even if their other constraints would conflict), which is safe for exclusion.

For each induced L mask, all eight omissions, and each allowed permutation at its sign/type, assign the remaining seven L sites to seven labeled E_R positions in the prescribed word classes. The only freedom within any two-site word class is its swap, so every such bijection is listed by three binary choices. Encode the induced graph transported to those seven positions by its 21-bit edge mask. Intersect the possible masks across all eight omissions. A nonempty intersection is necessary because the exterior graph is fixed. Perform also the reverse test using the same H_L,H_R but the other shore's word pattern. No restriction on the adjacency of E_R to the rest of the graph is imposed, no finite bound on the exterior order, and no assumed relation between E_L and E_R.

The exact run leaves **four** coefficient pairs:
    
    F_L in {0,-I}, F_R in {0,-I}.

All four have exactly two distinct invisible roots, each doubled. All nonscalar all-four cases are excluded.

## 5. The final four scalar profiles are impossible

For any of these four profiles, every active omission sees both doubled roots, and every invisible card eigenspace is at most one-dimensional. The [scalar two-conjugator saturation theorem](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2, applies: at skew rank four the skew range of the actual permutation includes the whole K_v={z in K:z_v=0}. This follows by taking two rank-two movement-plane conjugators fixing v, whose distinct movement planes span K_v and whose commuting orthogonal residuals are symmetric. In these specific profiles one may also explicitly take q1=Q_t Q_u and q2=Q_t Q_y where x,y are the source types and t,u their cross directions: F_L,F_R scalar and equal target/source sizes make the two planes span(x,t),span(y,u) invariant, and both q1 and q2 conjugate the parents. Both residuals are symmetric by the card dimension bound. At rank four their combined movement spaces include the nonzero other source line y.

But all eight target sites have unique responses and are changed; actual skew rank four means two four-cycles on exactly the target sites. Its skew range is supported there, cannot contain y. This is a contradiction. Hence the entire all-four size profile of the unbalanced four-cycle is excluded.

## 6. Audit and attribution

The high-high qualification relies on complementary rank-two conjugators and a scalar row, not on counting unseen roots of arbitrary nonscalar full-support deletions. The low table does not qualify b=1 with a tiny other source type. The finite table uses exact integer arithmetic with a conservative interval of signed-neighbor possibilities; it never assumes a binary realization exists for a retained midpoint tuple. The paired column multiplicity constraints include common exterior counts and common ordered degree patterns but do not assert their sufficiency. The fixed seven exterior vertices follow from verified *full* word multiplicities, not from identifying an arbitrary seven-node subgraph or choosing one exterior per omission. Replacement of a representative within a sign/type is valid because the actual other three motions stay fixed. The transport intersection relaxes joint constraints via a union over feasible actions; rejecting even this relaxation is safe. The final scalar argument requires two different movement planes and residual symmetry, not an unjustified larger rank saturation. All tests are on structurally bounded signed support and seven forced exterior vertices, with arbitrary rest.

Direct certificate receipts: paired profile code commit 09352d4e614f11045fe2520f5759bba5add219d5, blob 285ef3bc6cab1166e287105c6bbbd287b7ed7acc; colored exterior code commit ddb44a810315b0b0f6c26b24e37e0103f2977304, blob 7a8217774d074ff45a0d77f83363eeddd9e3543b. Both directly executed and exact readback on research; no independent mathematical review or formal verification. Earlier [Stanić classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas low-corank framework](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/), [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) credited; the last two full retained arguments were inaccessible. No priority claim. General Kelly–Ulam, mixed four-cycle profiles, the other four-type cases and the rank-two corank-four discrepancy remain open. Keep on research.
