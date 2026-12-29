# Visibility reduction for the tiny-f nonscalar coupled path in 5f

29 December 2026. Restricted ordinary-deck result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At common walk corank four and rank-four aligned discrepancy of F4 type 5f, assume the l mixed support and f pure leaf each have size two. If the f-g midpoint coupling is nonzero, a nonisomorphic pair must have g4, k4, and an involutory matching at each f omission that exchanges the mixed pair with the pure-k pair. Arbitrary graph order and exterior are allowed. The branch remains open, including the zero-coupling case with a large g leaf. Self-audited, no independent review or priority claim.

## 1. Pure k omissions force a four-site g

Use [the mixed-singleton eigenline theorem](RANK-FOUR-F4-MIXED-SINGLETON-CLOSURE.md) and [the preceding repeated-pair path proof](RANK-FOUR-F4-REPEATED-PAIR-PATH-CLOSURE.md). In our notation K=span(f,g,l,k) has orthogonal signed columns, F=(A+A')/2 preserves L=span(f,g) and R=span(l,k), and D=A'-A=f odot l+g odot k, where odot is a symmetric dyad. The l mixed pair has opposite l signs and equal k signs, so the midpoint on R is diagonal. The f and g leaves are disjoint and balanced; f has two sites and we may assume g has at least four, since two tiny leaves make the L reflection literal. The nonzero midpoint f-g coefficient is ±1/2: applying F to the balanced two-site f vector on a g site gives an integer binary difference, equal to twice the coefficient times the g sign.

Let Q_x denote the orthogonal reflection negating the indicated signed vector x. Realign A' by the literal tiny-f swap, giving A_1=Q_f A' Q_f=Q_g A Q_g, because negating L conjugates A to A'. At pure k sites v this relabeling preserves the matched omitted labels. In the normalized signed basis (l,f,g,k), the original A on K is an irreducible real symmetric tridiagonal matrix with edges l-f, f-g, g-k, each nonzero. Its four eigenvalues are simple and every eigenvector has nonzero coordinate at the endpoint k, by the elementary endpoint recurrence. Hence every invisible eigenvalue is visible at every pure k site. At those omissions Q_g fixes the site and gives rank-one conjugators on the cards. The residual B of a literal card permutation U=qB is symmetric by the apex dimension bound (all invisible roots simple and visible), so skew rank U at most two.

The realigned discrepancy is A_1-A=g odot (k±f), so all g sites change at any pure k omission already at the leading adjacency term. The full walk space and aligned diagonal resolvents are unchanged by Q_g, since the cross-resolvent terms between g and the other signed basis vectors have disjoint coordinate supports. Every g site has unique full walk response when |supp g|>=4. The paired-point fixed-line argument therefore places every g site in an actual non-involutory cycle, and a permutation of skew rank at most two moves at most four vertices in such cycles. Thus g has exactly four sites and there is one actual four-cycle on precisely those sites. Skew saturation puts g in its skew range, so opposite positions have opposite signs. The unchanged induced graph on g is invariant under this cycle.

## 2. The tiny f omissions also see every root

Write N_k=|supp k|, an even integer at least four. The mixed pair contributes two equal k signs and the pure k sites must balance them, so at least two pure k sites exist. By the actual four-cycle in section 1 and the two small signed pairs, the normalized restriction to K of A takes the form (after harmless basis sign changes)

    J = [ a  1        0          0       ]
        [ 1  b        sqrt(2)    0       ]
        [ 0  sqrt(2)  c          sqrt(N_k)]
        [ 0  0        sqrt(N_k)  d       ].

The magnitudes follow from signed norm squares 2,2,4,N_k and the known off-diagonal coefficients of magnitude 1/2. The first two diagonal entries a,b are minus the internal edges of their two-site l,f supports, hence 0 or -1. The g diagonal entry c is minus the opposite-position edge in its circulant four-site graph, since its opposite signs negate and the two neighboring signs sum to zero. Thus c is also 0 or -1. At a pure k site (A k)_v=d k_v (the R midpoint is diagonal and the cross block sends k into g). Since k is balanced and A has binary entries with zero diagonal, multiplication by k_v shows

    -N_k/2 <= d <= N_k/2-1.

This excludes both d=-N_k and d=N_k-1.

A nonzero eigenvector x of J has x_1!=0 by the irreducible tridiagonal recurrence. If an invisible eigenvector vanishes at a pure f site, its second normalized coordinate x_2 must be zero. The first row of Jx=z x then gives z=a, and the second row implies x_3!=0. The third and fourth rows give

    (a-c)(a-d)=N_k.

If a=c the left side is zero. If a=0,c=-1 then d=-N_k, and if a=-1,c=0 then d=N_k-1. Both possibilities contradict the displayed bound on d. Therefore every invisible eigenvalue is visible at either f omission.

## 3. Reflect k instead, and compare the repeated mixed degrees

A different literal realignment of the same original A' is now useful. Let A_2=Q_l A' Q_l, where Q_l is the transposition of the two mixed singleton vertices. The original reflection negating R also conjugates A to A'; therefore A_2=Q_k A Q_k. As F|R is diagonal, the l swap cancels just the f odot l discrepancy, leaving

    A_2-A=g odot k.

For each f omission v, the literal Q_l fixes v, so the matched ordinary cards still correspond. The actual permutation U between A-v and A_2-v factors with the rank-one survivor reflection q=Q_k. Section 2 shows every invisible root is simple and visible there, hence the residual is symmetric and rank(U-U^T)<=2.

The full walk response and aligned diagonal resolvent functions again agree: the reflection changes only cross terms between the k direction and its orthogonal complement in K. In this case l and k overlap in coordinates on the two mixed sites, so this deserves a direct check rather than the disjoint-support argument from section 1. The given aligned parents A,A' had equal full diagonal resolvents at every site. The original reflection negating R relates these resolvents, but we additionally check equality after swapping l. At the mixed singleton sites, the l and k projections have opposite l signs and equal k signs; the diagonal resolvents of these two sites in A need not agree. Consequently one cannot presume equality of aligned full diagonal resolvents after Q_l on those two sites. At **pure k sites**, however, Q_l is literal and fixes them, so the diagonal resolvents and walk responses are unchanged from A' and agree with A. This is enough for the next changed-site argument: every pure k site has a unique full response, but a compressed cycle could also pass through the mixed sites whose aligned diagonal functions are not yet known to agree.

To avoid this issue entirely, use the direct card resolvent transformation under q=Q_k. On the card with omitted f site v, put C_old=(zI-A_{-v})^{-1}. For any actual isomorphism U, U C_old U^T=q C_old q, and U maps the card's ones-response vector w=C_old 1 to q w. The full resolvent identity gives
    w_i=lambda_i-lambda_v E_{iv}/a_v,
where lambda_i=(E 1)_i, E=(zI-A)^{-1}, a_v=E_vv. The K part of w on the k direction is nonzero, since <k,E e_v> is a nonzero rational function (its first nonzero Laurent coefficient comes from the length-two f-g-k path). Thus q does not fix w, and neither does U.

There are two cases.

**Nonzero skew rank.** The upper bound then forces rank two. Saturation in U-U^T=(q-I)B-B^T(q-I) places k in the skew range, which is supported on at most four sites. Therefore N_k=4 and U has an actual four-cycle on precisely supp k. But the card degrees agree label by label: D_2=g odot k annihilates ones and has zero row at the f omission. The four-cycle would force equal card degrees on all four k sites. The two mixed singleton sites have equal full degree (their difference lies in K), but opposite binary adjacency to the omitted f site (the original f odot l discrepancy changes both edges, with opposite l signs). Their card degrees differ by one. Contradiction. No such nonzero-skew matching exists.

**Zero skew rank.** The literal U is then symmetric and involutory. Since q and B are symmetric, U=qB implies qB=Bq. Thus B preserves the k line and acts on it by a sign. Because B fixes the old card response w and <k,w> is a nonzero rational function, that sign must be +1. Hence U k=-k, so U bijects the two k sign classes by transpositions and never maps a k site outside supp k.

If N_k>4, each sign class has N_k/2 sites; one class contains both mixed singleton sites, the other contains none. Thus at least one transposition pairs two pure k sites. For these two sites i,j, aligned diagonal resolvents and lambda_i,lambda_j do agree across A and A_2 (both labels fixed by Q_l), and their distinct full responses give different slopes in the paired-point fixed-line identity. Their card paired points change: the full E_2-E discrepancy at an f omission is a nonzero multiple of k from the length-two path, as above. The fixed-line argument forbids the transposition: the old and new points of these two labels would have to be the same two distinct intersections of their two different lines. This uses only the aligned diagonal and response data at the two pure sites, not at the mixed sites. Therefore no such transposition is possible. Necessarily N_k=4.

Every matching U at either f omission is consequently an involution on the four k sites pairing the two mixed sites with the two pure k sites. This establishes the promised all-order support reduction.

## 4. Additional restrictions on the k block

The induced graph on supp k is unchanged by D_2=g odot k. Any involution just established acts on that induced graph as an automorphism exchanging the two pairs. At each pure k site, adjacency to the two mixed sites is equal (the pure k coordinate of A l is zero by the mixed-singleton eigenline property and the f-l cross block). The pair-exchanging automorphism implies the two mixed sites likewise each see equal adjacency to the two pure k sites. Thus the bipartite block between the two pairs is either empty or complete. Their internal edge entries are equal by the same automorphism. The four-site k graph is therefore a matching or an empty graph, joined or not joined across the pairs.

The card degrees of the two mixed sites differ by one after an f omission, as shown above. They are matched to the two pure k sites by the involution. Each pure k site has equal adjacency to both f sites, since its coordinate of A f is zero. Thus its card degree is independent of which f site is omitted. The unordered pure-k card degree pair must equal the two mixed card degrees, which are consecutive integers, at both f omissions.

These conditions still allow a nonscalar candidate. In particular a literal transposition exchanging a mixed site with a pure k site is not excluded by the fixed-line argument, because the mixed site's aligned diagonal function after Q_l need not agree. Do not assume that two different f omissions use the same pairing or that matching permutations preserve full walk labels. The zero f-g midpoint coupling case is also open in this subbranch. 
## 5. Audit and sources

The pure-k omission analysis in section 1 uses a realignment by the tiny f swap; its conjugation by Q_g has disjoint supports between g and all other K directions, so no hidden diagonal issue. The tridiagonal endpoint visibility and diagonal bounds in section 2 are exact; the bound on d uses the balanced signs of k and zero adjacency diagonal. The different realignment in section 3 reflects overlapping k and l. The full diagonal comparison is used only in a hypothetical pure-k/pure-k transposition, with both labels fixed by literal Q_l. At nonzero skew rank the degree contradiction uses actual card degrees, not diagonal data. At zero skew rank, k-line negation is forced by commutation and the nonzero rational projection of w, then the unique-response pure transposition is excluded. No full nonscalar closure claimed. 
Primary classification [Stanić Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a), prior [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) low-corank routes credited; retained full argument inaccessible. Renewed source check [Farrugia 2612.33579](https://arxiv.org/abs/2612.33579) and [Zhu–Yue 2609.36895](https://arxiv.org/abs/2609.36895) concerns walk-only equivalence; [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) all-distinct claim still only indexed abstract, full proof inaccessible. This subbranch contains repeated f/l pairs, outside that stated scope. General conjecture open, no priority guarantee. Research only.
