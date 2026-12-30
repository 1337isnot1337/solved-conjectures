# Forced quarter-turns for the unequal-leaf F4 reflection cores

30 December 2026. Restricted ordinary-deck progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In corank-four, rank-four discrepancy cores 6e and 5f with pure leaf sizes 2 and 4, every active opposite-shore omission with at most one unseen simple invisible root has an actual four-cycle precisely on the four-site leaf and an involution elsewhere, after literal tiny-leaf realignment. The four-site leaf induces a circulant graph and has exactly two adjacent full degrees, each occurring at one positive and one negative leaf site. Such an omission always exists, and in 6e (also 5f when the larger leaf couples to k) at least two distinct opposite-shore row types have this property. This is a necessary structural reduction, not a full reconstruction theorem. Self-audited; independent review and priority remain unverified.

## 1. Setup and support of an unseen vector

Use [the four-site bound](RANK-FOUR-F4-LEAF-FOUR-SITE-BOUND.md). In the disjoint shores L=span(x,y) and R=span(l,k), x is the four-site signed balanced pure leaf and y the two-site signed balanced pure leaf. The original cross block is invertible and the midpoint preserves both shores. A literal y swap realigns A' to A_2=Q_x A Q_x, with Q_x the reflection negating x. Then

    D_2=A_2-A=x odot (r+epsilon y),

where r=l for x=f or r=k for x=g, and epsilon is 0 or ±1. Both parents have the same aligned resolvent diagonal and ones response after realignment. At any R site v with r_v nonzero, original card alignment persists because the literal y swap fixes v, and the resolvent discrepancy row is a nonzero scalar rational function times x. The cycle-sum argument of the four-site bound applies unchanged, forcing every actual card isomorphism U to have all four x sites in one actual cycle. Its length is at least four.

Write b(v) for the number of simple invisible roots of the original A unseen at v. The cross-block injection implies b(v)<=2, and factoring U=qB with q=Q_x restricted to survivors gives

    rank(B-B^T)<=2b(v),    rank(U-U^T)<=2+2b(v).

Here B commutes with the old card and fixes its walk space. If b(v)<=1 and rank(B-B^T)=2, its range is the full two-dimensional invisible card eigenspace of the unique unseen simple full invisible root. In particular it contains the survivor restriction of an original nonzero invisible eigenvector phi with phi_v=0. Both its L and R projections are nonzero by cross-block injection.

We show that the R projection of such phi has at least three nonzero sites. In 6e any nonzero combination of l,k vanishing on one active row type is nonzero on the other three types (the four row types are pure l,k and l±k). In 5f the pure k type has positive even size: the signed sums of l and k vanish, and the sums on the two mixed types in the l direction are opposite, so the pure k signed sum is even, hence its cardinality even. A combination vanishing at one mixed type is nonzero on pure k and on the other mixed type, giving at least three sites. A combination vanishing on pure k is proportional to l, whose support has at least four in the unresolved 5f branch since the l2 cases are already closed. In each case no nonzero coordinate is lost by deleting v.

## 2. The rank-four alternative is impossible

Assume b(v)<=1. The skew rank of U is even and at least two. Suppose it is four. Equality in the rank-sum bound from

    U-U^T=(q-I)B-B^T(q-I)+(B-B^T)

forces rank(B-B^T)=2 and the skew range N of U to contain x and the entire skew range of B, hence phi on the survivors. The actual cycle containing x can have length four, five or six. If its length is five or six it accounts for the whole skew rank, so N is supported on at most six sites including all four x sites. But phi has at least three R sites, disjoint from x, contradiction.

Thus the cycle has length four, precisely the x support, and exactly one other non-involutory cycle of length three or four accounts for the remaining skew rank. N is the orthogonal sum of the two cycle-skew ranges. Its first summand N_x has dimension two and contains x. On this summand U is a quarter-turn J, and q is a reflection negating x and fixing its orthogonal line. Therefore qJ+Jq=0 there. Both U and q preserve N_x and its perpendicular complement; hence B=qU also preserves them. Since B-B^T=qU-U^T q, its range is perpendicular to N_x and indeed has no entry on the x support: on the complementary symmetric part of the four-cycle q is identity, so B has zero skew there as well.

Consequently phi has no x component. Its L projection must be a nonzero multiple of y, so both y sites and at least three R sites are nonzero. As phi belongs to N and has no x entries, these five or more sites must fit into the other cycle of length at most four, contradiction. Thus rank(U-U^T)=2.

## 3. Quarter-turn and full-degree structure

The actual cycle containing x now has length precisely four; elsewhere U is an involution (fixed sites allowed). Write C for its permutation matrix on x. Let H be the induced adjacency on the x support. A and A_2 agree on this support: the discrepancy is off-diagonal between x and the other directions. The card conjugacy therefore gives C H C^T=H. In particular H is circulant and regular.

The signed vector x has two positive and two negative entries. If its signs alternate around the four-cycle, Cx=-x and q commutes with C. In this case B=qU is symmetric outside the x support, and its skew range on x is the entire two-dimensional cycle-skew range, since q is identity on that range. Hence rank(B-B^T)=2 with all its range supported on x. The unseen original phi must belong to that range, impossible because it has a nonzero R projection. Thus the signs are consecutive pairs around the cycle. In this case x belongs to the skew plane, z=Cx is perpendicular to x and C z=-x. The reflection q anticommutes with C in this plane, making B symmetric on the whole card.

Write d for the original full degree vector restricted to the x support. A_2 has the same full degree vector since Q_x fixes the walk space. In A the omitted column on x equals (1+sigma x)/2 for sigma=±1, by the nonzero r_v discrepancy and simple entries; in A_2 it is (1-sigma x)/2. The card-degree conjugacy on x is exactly

    C(d-(1+sigma x)/2)=d-(1-sigma x)/2,
    (C-I)d=sigma(Cx+x)/2.

On this four-cycle C-I has kernel precisely the constants, and (C-I)z=-x-z. Therefore

    d=t 1-sigma z/2.

This gives precisely two adjacent integer degrees, each occurring at one site of either sign of x (since x and z are orthogonal balanced sign vectors). The degree partition on x is independent of v. In particular uniform full degree on the four-site leaf is impossible. The induced H is regular regardless of the arbitrary exterior.

## 4. Existence and multiplicity of qualifying row types

The two mixed omitted projections u_+,u_- span R. If both had b=2, the [two-root separation](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md), section 3, forces equal leaf sizes, contrary to 2 and 4. Thus at least one mixed type has b<=1. The value depends only on the row type, because projected omitted vectors at different sites of that type are scalar multiples (possibly differing in sign). Both mixed types have r_v nonzero.

When a pure r type exists, its projected vector u_0 is independent of each mixed direction and not orthogonal to either. To see this explicitly, put G=Gram(l,k), with diagonal a=||l||², b=||k||² and off-diagonal c=l^T k. For r=l, the two inner products between pure and mixed dual evaluations are (b-c)/det G and (b+c)/det G, both positive: pure k and both mixed types are present. For r=k, they are (a-c)/det G and (-a-c)/det G, nonzero because both mixed types are present. Harmless site signs do not change nonorthogonality. As in the two-root separation proof, two independent projected vectors each with b(v)=2 would have disjoint sets of two visible simple roots, hence be orthogonal. Thus if the pure type has b=2, neither mixed type does; otherwise the pure type and at least one mixed type have b<=1. This establishes at least two qualifying row types whenever pure r exists: both possibilities in 6e, and r=k in 5f.

## 5. Audit and boundary

The rank-four saturation retains the actual permutation cycles, including unchanged participants, and uses the unseen original eigenvector rather than an arbitrary member of the card's invisible space. Its R component survives deletion and has at least three support sites even when a mixed type is represented once. The rank-two sign argument checks the alternating-sign possibility separately rather than assuming the leaf lies in the skew plane. The degree equation uses the two realigned full degree vectors (equal by the shared walk space) and complementary omitted incidence columns, not equality of old and new card degree at each fixed label. The conclusion is valid for every actual card isomorphism at a qualifying omission. It leaves the cases of b=2 at other types, the double-four-leaf pattern and the arbitrary exterior unresolved.

Underlying [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a) and [ProofAtlas low-corank work](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited; retained full ProofAtlas proof unavailable. Renewed primary-source search found [Oliveira–Thatte](https://arxiv.org/abs/1301.4121) and [Sciriha–Borg](https://doi.org/10.1016/j.laa.2023.08.009) on general algebraic or labelled-card reconstruction. Previously indexed Rutz aiXiv:2612.12018 distinct-walk claim still lacks accessible full proof; the present unequal-leaf case has a repeated pair and is outside that advertised scope. No earlier exact quarter-turn reduction located in the bounded review, but no priority guarantee. Both nonscalar cores and general Kelly–Ulam remain open. Keep on research pending actual independent review.
