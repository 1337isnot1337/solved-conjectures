# Both shores of the unbalanced four-cycle have type sizes two or four

31 December 2026. Restricted ordinary-deck result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At walk corank four with full-rank aligned discrepancy of the unbalanced four-type signed cycle, every nonisomorphic aligned candidate has four signed type sizes each in {2,4}, and neither shore consists of two size-two types. Arbitrary graph order and unchanged exterior are allowed. The remaining small structural profiles and the full conjecture are open.

## 1. Direct midpoint reflection, including the previously omitted cycle

Use the four disjoint signed type indicators spanning K in [the four-type midpoint reduction](RANK-FOUR-FOUR-TYPE-MIDPOINT-REFLECTION.md). Each individually has signed sum zero because K is orthogonal to ones; its positive even size follows. This gives a direct strengthening of that midpoint argument: if a pair of signed types is a nonzero discrepancy block, *every* pair of sites across that block changes, so the midpoint F=(A+A')/2 is constantly 1/2 on it. The cross matrix coefficient of F between the two balanced signed indicators is zero. This fact is in vertex coordinates and independent of earlier moment identities.

Label the shores L=span(l1,l2), R=span(r1,r2). The unbalanced cycle is the full bipartite two-by-two signed block with sign product negative. By absorbing signs in the indicators we may write

    D=l1 odot (r1+r2)+l2 odot (r1-r2).

The cross rank is two, and all four blocks change; hence F preserves L,R directly. Reflection negating either shore and fixing its orthogonal complement conjugates the old parent A to A'. The signed indicators form the four independent directions of K. In particular all sites of a type of size at least four have globally distinct full walk responses: a difference of two coordinate vectors in K can only be the whole signed vector of a type of size two. A size-two type is a literal transposition under its signed reflection. If either shore has sizes (2,2), reflecting that shore is an actual isomorphism, already closing it.

The old restriction on K has invertible cross block. Every invisible eigenspace projects injectively into each shore, so has dimension at most two, and doubled roots are visible at any active omitted site. Every site projection sees at least two roots, by the invertible cross block. Define b(v) as the number of unseen simple invisible roots at v, at most two; call v low if b(v)<=1 and high otherwise.

## 2. Skew estimates and high-high orthogonality

At a matched omission v in L, let P be the actual permutation matching old to new card and let q reflect R on survivors. The residual B=qP commutes with the old card and fixes the card walk space. By the usual [apex dimension and skew bound](RANK-FOUR-F4-5C-LEAF-SUPPORT-BOUND.md), rank(skew B)<=2b(v), and rank(skew P)<=4+2b(v). Each rotating residual block at an unseen simple root contains the restriction of its original eigenvector phi, whose projections on both shores are nonzero. Its L projection vanishes on the omitted type and is thus supported on the entire other L type. The skew expansion is

    P-P^T=(q-I)B-B^T(q-I)+(B-B^T).

At equality of its dimension bound, both the reflected plane R and the residual skew range lie in N=range(P-P^T). A non-involutory permutation cycle of length ell contributes 2 floor((ell-1)/2) to skew rank; the non-involutory cycle union has at most twice this rank in sites, with equality only for four-cycles.

If both L types have high omissions, then all four invisible roots are simple. The two L signed directions each see exactly two roots, and together see all four by injectivity of projection onto L. Their cyclic invariant planes are therefore orthogonal and complementary. Each plane contains its L direction, and the L component of its adjacency image must lie on that same direction (orthogonal to the other L direction). Its nonzero cross image, a multiple of r1+r2 or r1-r2, belongs to the same plane. The two cross images are orthogonal. Consequently

    ||r1||²-||r2||²=0.

This is an exact equality of target type sizes, not an assumption of scalarity.

## 3. If one target type is tiny, the other is at most four

Suppose R has one type y of size two and another x of size at least six. Literally transpose y in the new graph, obtaining Q_x A Q_x. At every L omission this realignment preserves the actual card match, because the transposition fixes the omitted vertex. The rank-one reflection on x alone is now a card conjugator; the exact resolvent difference row at any such omission is a nonzero scalar times x. Nonzero follows from the leading adjacency difference, since both L types meet x in the original full cross block, and transposing y does not alter the x-to-L block.

The signed cycle restriction forces all x sites into one actual cycle: signed restriction of that scalar row to any cycle is in K, and x is a single disjoint type. The rank-one skew bound is rank(skew P)<=2+2b(v). If b(v)<=1 and |x|>=8, the cycle rank is at least six, contradiction. If |x|=6, rank four is forced, the cycle is exactly those six sites, and all other cycles are involutory. Equality in the rank bound forces b(v)=1 and the residual skew range into the skew range of P. It contains an original unseen eigenvector's surviving L component, which is nonzero. But the whole non-involutory union is x, contradiction. The old adjacency, hence its unseen roots and residues at the fixed omission, was not changed by realignment.

Thus every L type must be high. Section 2 forces the two R sizes equal, contradicting the assumed unequal sizes. The tiny-target case is proved.

## 4. If both target types are large, neither is larger than four

Suppose both R types have size at least four and their total is at least ten. All R sites are individually unique response sites and change at every L omission, by the full leading D cross row. Thus all R sites lie on actual non-involutory cycles, by the fixed-line paired-point criterion used in [the ten-site support lemma](RANK-FOUR-F4-5C-R-SUPPORT-EIGHT-BOUND.md).

A low L omission is impossible: at least ten unique changed sites and skew bound six force rank six, saturation puts R and the residual original unseen eigenvector into N. The latter has at least two other L sites. Hence the cycle union has exactly twelve sites and consists of three four-cycles. On N the permutation is a quarter-turn J with J^T=-J and J²=-I. The reflection negates R inside N; on R orthogonal direct sum W=N intersect R-perp,

    B-B^T=qJ+Jq=diag(-2J_RR,2J_WW).

The compression to W, dimension four, has rank at least two because J maps its kernel injectively into the two-dimensional R. Since the total residual skew rank is two, its entire range lies in W, perpendicular to R, contradicting the original unseen eigenvector's nonzero R projection. This is the earlier ten-site compression argument, stated here with the at-least-two L support explicitly.

All L omissions must therefore be high, and by section 2 the two R sizes equal. They are even and their total is at least twelve. Since a (2,2) source shore is literal isomorphism, take an omission on the L type whose *other* L type has size at least four. At this omission rank(skew P)<=8, and at least twelve changed R sites require rank at least six. If rank six holds, exactly twelve R sites exhaust three actual four-cycles, with no other long cycles. Both q and P preserve the R site set, and outside it B acts as an involution. Any nonzero residual skew would contain an original unseen eigenvector with nonzero L projection, impossible. Hence B symmetric, which would bound P skew rank by four, contradiction.

If rank eight holds, equality of 2+2+4 in the skew expansion puts R and both residual unseen eigenvectors in N. At least twelve R sites and the other L type of at least four sites are in the non-involutory union. Rank eight permits at most sixteen, so it consists of exactly four four-cycles. The same quarter-turn compression now has W of dimension six and rank at least four (its kernel injects into R). Total residual skew rank is four, so its range is perpendicular to R, again contradicting the original unseen eigenvectors' nonzero R projections.

This proves the bound for the target shore, and exchanging shores proves it for both. Up to shore order each shore has type sizes (2,4) or (4,4). Both (2,2) shores already reconstruct.

## 5. Scope and audit

No graph-order bound is used. The midpoint zero on D-supported blocks follows from constant 1/2 and balanced indicators, including the unbalanced four-cycle; it does not require the coefficient θ in the moment equations to be guessed zero. The low/high count concerns invisible roots only, and the high-high orthogonality uses actual invariant cyclic planes. In the tiny realignment only omissions fixed by the literal transposition are used. The large-case quarter-turn compressions use saturation only at ranks six/eight where the union cardinality forces all cycles of length four. At rank six in the high branch the residual is instead supported entirely on R, not assumed saturated. The final profiles require further ordinary-card arguments and no solution of the unbalanced cycle or general conjecture is claimed.

Attribution [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) earlier low-corank framework (full retained proof inaccessible), [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) proposed distinct walk-sequence theorem (abstract only accessible; no validity/priority conclusion). Fresh bounded source search found no exact earlier four-cycle support result; no priority guarantee or independent review. Retain on research.
