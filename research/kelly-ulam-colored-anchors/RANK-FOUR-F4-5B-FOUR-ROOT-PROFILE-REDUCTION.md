# Four-root 5b: exact circuit block and finite structural profiles

31 December 2026. Partial ordinary-deck result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), common walk corank four and rank-four discrepancy F4:01246 (5b). All other spectral branches of 5b reconstruct or are excluded. Here the last four-simple-root branch reduces to five unsigned profile families up to a simultaneous type exchange, with arbitrary graph order/exterior. These are structural size restrictions from exact identities, not an enumeration of graphs. This does not close 5b. Self-audited, not independently reviewed, no priority claim.

## 1. Circuit operator with exactly two diagonal levels

Use the notation and sole surviving four-simple template of the [5b cut reduction](RANK-FOUR-F4-5B-SPECTRAL-CUT-REDUCTION.md) and the signed parity/response facts of the [three-root closure](RANK-FOUR-F4-5B-THREE-ROOT-CLOSURE.md). On disjoint types a,b,c,d,e of sizes m,n,p,q,l, K is the hyperplane of signed coefficients whose first four sum to zero. The four circuit signed sums are S, and the leaf e is balanced. The simple root alpha of cut ab|cd and the simple root gamma of cut bc|ad have old directions

    X=(1,-1,Y,-Y,0), Z=(U,1,-1,-U,0).

The other two simple eigenvectors span the plane P with orthogonal basis V=(R,1,-R,-1,0), e. In the primed graph these directions have respectively the ab, bc and ac signs flipped, with e fixed for P. The coefficients Y,U,R are nonzero. Orthogonality of X and V before and after the sign flip, and of Z and V, gives

    m R+q Y=0, n+p Y R=0, m U R+n=0.
    R²=nq/(mp), U²=np/(mq), Y=-mR/q.

Let theta=<V,A V>/||V||². The isometry aligning the old and new oriented eigenvectors of the plane P maps V to V' (its ac signs flipped) and e to e. It follows that the circuit block of the P restriction has coefficient theta times the circuit-line projector, in the respective parent. Write

    P1=(a-b) odot (c-d),
    P2=(b-c) odot (a-d),
    P3=(a-c) odot (b-d)=P1+P2.

The circuit discrepancy is -P1+P3=P2. The differences of the three circuit-line projectors are

    -2Y/||X||² P1, -2U/||Z||² P2, -2R/||V||² P3.

Their sum is zero because the three lines in each parent span exactly the same circuit hyperplane and are orthogonal. The exact circuit discrepancy can thus be written as (alpha-theta) times the first difference plus (gamma-theta) times the second. P1 and P2 are independent, so

    theta=alpha, gamma-alpha=-||Z||²/(2U).

In particular, on the circuit coefficient hyperplane, the old circuit-block operator is alpha I+(gamma-alpha) times the Z-line projector. It does not require either root of the two-dimensional plane P to equal alpha; indeed the plane couples V and e.

The leaf action is

    A e = p_e e + l/(2R) V,

for some real p_e. To see the coupling coefficient, the circuit component of A e lies on V, the corresponding primed one lies on V' with the same coefficient, and their difference is D e=-l(a-c). Since V'-V=-2R(a-c), the coefficient is as displayed. At a b site its absolute signed neighbor sum l/(2|R|) is bounded by l/2, hence |R|>=1.

## 2. All circuit intertype signed neighbor sums are extreme

For a circuit site i of sign s_i, multiply its signed neighbor-sum row on the circuit by s_i. On the circuit coefficient hyperplane it agrees with the row of alpha I-|Z><Z|/(2U), using weighted coefficient inner products (each column j contributes its type size n_j). Thus it differs from that model row by a constant, since the only relation on circuit coefficients is their sum zero.

At a site of type a the old ab signed neighbor sum equals (s_i S-n)/2 and the ac sum equals (s_i S+p)/2, because D_ab=+1 forces opposite signs and D_ac=-1 forces equal signs. The model entries there are -n/2,p/2. The constant shift is s_i S/2. At each of b,c,d the same conclusion follows from any nonzero discrepancy edge incident to that type: its model entry is -n_j/2 for a plus discrepancy edge and +n_j/2 for a minus one, exactly the actual sum with shift s_i S/2.

At the unchanged ad pair, the model entry at a is q U/2; the actual signed neighbor sum after the shift must have absolute value at most q/2. Hence |U|<=1. At the unchanged bc pair, the model entry at b is p/(2U); the same binary signed-sum bound gives |U|>=1. Consequently

    U=+1 or -1,
    np=mq,
    n/m=q/p=k>=1, |R|=k, R=-n/(mU).

The last inequality follows from the leaf moment. Every circuit intertype signed sum is now extreme: for ad and bc the actual old adjacency is exactly equal-sign incidence if U=+1 and opposite-sign incidence if U=-1. The other intertype edges were already fixed by discrepancy. The within-type signed row sum normalized by s_i, for any circuit site of type size n_i, is

    alpha-U n_i/2+s_i S/2.

The bound on this sum from excluding the selected site itself yields 0<=alpha<=min_i(n_i-1) if U=+1 and -min_i n_i<=alpha<=-1 if U=-1. There is no assumption on the internal induced adjacency beyond its signed row sums. In addition the old leaf attachment at a/c is extreme, and at b/d has normalized signed sum +l/(2R) or -l/(2R) respectively, an integer, so l/(2k) is a positive integer.

## 3. Exact skew budgets depend on the omitted type

All four invisible roots are simple and visible at every circuit site: by the sole cut template, every root has nonzero evaluation on each circuit type. At an omitted coordinate orient each primed eigenvector to agree there. The orthogonal conjugator Q mapping all four old to new unit eigenvectors and fixing K-perpendicular fixes ones and the omitted coordinate. Its image away from identity is the span of the four eigenvector differences. This span, computed from the stated cuts, is as follows:

| Omit | Difference span | Rank(Q-I) | Supported types |
|---|---|---:|---|
| a | span(c-d,b-c,e) | 3 | b,c,d,e |
| b | span(c-d,a-d) | 2 | a,c,d |
| c | span(a-b,a-d,e) | 3 | a,b,d,e |
| d | span(a-b,b-c) | 2 | a,b,c |

For a/c the two plane eigenvectors, after the sign adjustment to fix the omission, contribute independent combinations of b-d and e: both eigenvectors form a basis of P, and sign flipping back to fix a/c gives difference on b-d and e. At b/d their differences lie on a-c. The singleton cut differences supply the other directions listed. All ranks are exact since the signed indicator columns have disjoint supports.

The apex bound implies a symmetric commuting residual for the actual ordinary-card permutation U_card. As in the prior rotation proof, its skew rank is at most twice the displayed rank, with equality implying the entire difference span belongs to the skew image. The exact changed support equals the last table column, since independent nonzero simple-root residues cannot cancel at different poles and all circuit evaluations are nonzero. Each unique changed response belongs to non-involutory cycles. A type of circuit size >=2, and a leaf of size >=4, have individually unique responses by the earlier K-support reasoning. Thus:

- At b/d, if at least five unique changed sites occur, rank is four and whole supported size <=8.
- At a/c, if at least nine unique changed sites occur, rank is six and whole supported size <=12.

These are saturation bounds, not assumptions of distinct full responses.

## 4. Exhaustive positive size profiles

All circuit sizes have the same parity, l is positive even, and n=km,q=kp,k>=1.

If the circuit sizes are even, every circuit site has unique response. The b/d bounds give m+p+q<=8 and m+n+p<=8. With m,p>=2, n>=m,q>=p, any m>=4 would make m+n+p>=10, and any p>=4 similarly makes m+p+q>=10. Hence m=p=2 and n=q=2 or 4. In the first case, if l>=8 there are at least 14 unique changed sites at an a omission, exceeding the twelve-site budget. Thus l<=6. In the latter case the a/c support has ten unique circuit sites, forces skew rank six, and saturation gives 10+l<=12, hence l=2.

If the circuit sizes are odd and m,p>=3, the b omission has >=9 unique circuit sites, impossible. By the simultaneous exchange a with c and b with d (and reversing the leaf sign to preserve D) assume m=1. Then n=k is a positive odd integer and q=np. If p>=3 the b omission changes both p and q sites, each >=3, so saturation gives 1+p+np<=8. This forces p=3,n=1,q=3. If p=1, n=q=k. If k>=5, the a omission changes at least ten unique circuit sites and saturation requires 2k+1+l<=12, impossible. So k=1 or 3.

For the all-singleton case l>=10 would supply ten unique changed leaf sites at any a/c omission, requiring 3+l<=12, impossible. Thus l<=8. In either of the other odd cases, an a omission (or its exchanged counterpart) changes six unique circuit sites and has circuit support size seven. If l>=6, at least twelve unique changed sites force saturation and 7+l<=12, impossible. Hence l<=4.

The additional exact integer condition l/(2k) in section 2 further removes all k>1 profiles from these lists: for even (2,4,2,4;l=2), k=2 gives l/(2k)=1/2; for odd (1,3,1,3;l=2 or 4), k=3 gives l/(2k)=1/3 or 2/3. Neither is integral. Thus **only three families actually remain**:

| m,n,p,q | k | Possible l |
|---|---:|---|
| 2,2,2,2 | 1 | 2,4,6 |
| 1,1,1,1 | 1 | 2,4,6,8 |
| 1,1,3,3 (or exchanged) | 1 | 2,4 |

All remaining leaf attachments to circuit sites are extreme, since |R|=1. The bound on alpha additionally gives alpha=0 or -1 when at least one circuit type is singleton (according to U=+1 or -1 respectively); all-two gives alpha in {0,1} or {-2,-1}. The plane on V,e remains coupled, with theta=alpha and the displayed exact leaf moment.

## 5. Literal reconstruction of the all-singleton family

For (m,n,p,q)=(1,1,1,1), the four signs coincide, so normalize them positive. The extreme unchanged ad and bc incidence is present if U=+1, absent if U=-1. Since R=-1/U, the old leaf sign profile is (+,R,-,-R); only a,c flip in the new graph. These are precisely the two patterns in section 5 of the [three-root closure](RANK-FOUR-F4-5B-THREE-ROOT-CLOSURE.md): R=+1 corresponds to absent ad,bc, and R=-1 to both present. The very same literal permutations reconstruct, without making any assumption on the roots of the coupled plane P:

- R=+1: old a to new b, b to c, c to a, d to d.
- R=-1: old a to new c, b to a, c to b, d to d.

Every exterior column on the singleton circuit is constant (orthogonality to a-b,a-c,a-d), all circuit-to-leaf columns match after the permutation, the old and new circuit edges match, and adjacency elsewhere is unchanged. Fix all vertices outside the circuit. This closes the entire singleton family for arbitrary l, in particular all four sizes in the table. Only the all-two and unequal 1,1,3,3 circuit families remain.

## 6. Audit and limits

All computations are in signed-indicator coordinates, not a switch of the simple parents. The circuit operator formula follows from the weighted projectors, including theta of the two-root plane rather than incorrectly assigning either of its roots to V. The actual sign-normalized binary row bounds retain the common S shift; the self-site is excluded in the diagonal bound. The orthogonal difference span is computed using both eigenvectors in P, not only its single circuit line. The rank-six saturation uses at least nine guaranteed unique changed sites. The odd support reduction permits possible repeats on singleton types. The final divisibility uses the exact leaf action, legitimate because its balanced support consists of actual binary neighbors. No numeric graph-order search or exterior restrictions are involved.

The two nonsingleton families still require actual ordinary-card arguments or literal isomorphisms. This is substantial progress on 5b, not its full closure. General corank four, nonscalar 5c and smaller/disconnected/rank-two branches remain open.

Sources and attribution as in the three-root closure: [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) prior low-corank routes, [Rutz](https://aixiv.online/abs/2612.12018) proposed distinct-response theorem, full text not accessible. No independent review or priority guarantee. Retain on research.
