# Exact skew rank at the six-collar g-leaf omissions

30 December 2026. Partial structural result on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the remaining double-four 6e collar, normalize the opposite-shore directions so that l has equal signs at the mixed sites and k has opposite signs. Every actual matched card permutation at a g-leaf omission has skew rank exactly four. If the cycle containing the four k sites has length four, it must have nonalternating signs, and the only other non-involutory cycle is exactly the four-site f leaf. This leaves only that double-four geometry or a single five/six-cycle containing k, with arbitrary involutions elsewhere. The graph order and unchanged exterior are unrestricted. Self-audited, no independent review; not a resolution of 6e or the general conjecture.

## 1. Setup

Use [the opposite-shore four-site bound](RANK-FOUR-F4-DOUBLE-FOUR-R-SUPPORT-CLOSURE.md). The decoupled 6e remainder has f,g each supported on four sites, and R has six sites, in order mixed plus, mixed minus, two pure l, two pure k, with

    l=(1,1,-1,-1,0,0), k=(1,-1,0,0,1,-1).

The four signed directions are pairwise orthogonal; each of their squared norms is four. The invisible subspace K splits into two invariant planes span(f,l), span(g,k) with coprime simple spectra, and the off-diagonal coupling in each is nonzero. Let v lie on g. The two unseen original invisible eigenvectors are in span(f,l), and each has nonzero projections onto both f and l.

Write Q_x for the orthogonal reflection negating x and fixing its orthogonal complement. Full regular conjugators Q_l Q_k and Q_f Q_k both fix e_v. On the card write q_1,q_2 for their restrictions and B_i=q_i U for the residuals of any actual old-to-new permutation U. These commute with the old card, fix its walk space, and satisfy the two-conjugator bounds established in the previous proof:

    rank(skew B_1)+rank(skew B_2)<=4,
    rank(skew U)<=4+rank(skew B_i).

Here skew X means X-X^T. Any nonzero residual skew range contains an original unseen eigenvector: it must come from a two-dimensional card-invisible eigenspace at one of the two simple unseen roots. At equality in an individual rank bound, the skew range N of U contains the entire negated plane of q_i, by the skew-expansion saturation lemma.

The signed-cycle argument from the previous proof forces every actual cycle meeting k to contain all four of its sites. Denote that unique cycle by C. It has length at least four and hence skew rank at least two.

## 2. Rank six is impossible

Assume rank(skew U)=6. Both residual skew ranks must be exactly two, and saturation gives N containing f,l,k. Every vector in N sums to zero separately on every actual cycle of U, since the constant vector on each cycle belongs to the kernel of U-U^T.

The cycle C contains both mixed sites, where l=+1. The only negative l entries are the two pure l sites. The zero sum of l on C thus forces both pure l sites onto C as well. C contains the whole six-site R collar. If C has seven or eight sites, its skew rank is already six, so all other cycles are involutions. But N also contains f with four sites disjoint from R, so at least ten sites would have to be on C. If C has six sites, it is exactly R and contributes skew rank four; the one other non-involutory cycle is a three- or four-cycle. Since N contains f with four sites, that cycle is the exact f support.

In the latter geometry q_1 negates l,k, both supported entirely on R, so B_1 on the f cycle is the original four-cycle permutation. Its skew rank there is already two and accounts for the entire skew rank of B_1. Consequently its skew range is supported only on f. A nonzero residual skew range must contain an unseen original eigenvector with nonzero l component, contradiction. This excludes rank six, without requiring either residual to be symmetric at the outset.

## 3. Exact four-cycle: reflection analysis

Suppose C has exactly four sites, necessarily the k support. The conjugator q_2 preserves C and its complement, and on C equals Q_k. On the four-cycle the constant line and alternating line form the real-eigenvalue subspace, and the perpendicular two-plane is a quarter-turn. A balanced sign vector on four sites is either alternating (up to sign), or belongs to that two-plane (the two same-sign sites are consecutive). In the alternating case Q_k leaves the quarter-turn plane unchanged, so Q_k C has skew rank two. In the nonalternating case Q_k acts on that plane by a reflection, so Q_k C has determinant -1 there and is symmetric; on the other two lines it is also symmetric.

First assume k is alternating on C. Then B_2 has skew rank at least two on C. Its skew range cannot be supported entirely there because any nonzero residual skew range contains an original unseen eigenvector with a nonzero f component, off C. Since B_2 is block diagonal with respect to C and its complement, there must be at least two further skew dimensions off C. Thus B_2 has skew rank four and B_1 is symmetric by the complement bound.

If U has rank four, saturation with q_1 yields k in N. But alternating k is in the kernel of skew U, so it cannot lie in N. If U has rank two, C is the only non-involutory cycle and N is exactly its quarter-turn plane. Symmetry of B_1=q_1 U gives q_1 U q_1=U^T, hence q_1 preserves N (it negates the skew matrix under conjugation). On N, Q_k acts as identity since k is alternating, so this invariance requires Q_l to preserve N. Since l has nonzero support away from C, l is not in N; invariance of a subspace under reflection Q_l then requires l perpendicular to N. But the restriction of l to C is an indicator of the two mixed sites, with k signs opposite there. In the alternating k arrangement these sites are on opposite parities, so their indicator is not in the span of the constant and alternating vectors on C: one coordinate of each parity is one and one is zero. Thus l is not perpendicular to N, contradiction.

It follows that k must have consecutive equal-sign sites on C. Then Q_k C is symmetric, so B_2 has no skew range on C. If B_2 had any nonzero skew range off C, it could not contain either original unseen eigenvector, because each has a nonzero l component and l is nonzero at the two mixed sites in C. Hence B_2 is symmetric.

If U has rank four, saturation with q_2 now gives f,k in N. The k cycle contributes two; the only other non-involutory cycle has length three or four, and must contain all four f sites. Therefore it is exactly the f support, as claimed.

## 4. Rank two is impossible

If U has skew rank two, C must be an exact four-cycle (a three-cycle cannot contain k, and a five/six-cycle contributes four). We already excluded alternating k and proved B_2 symmetric for nonalternating k. In this case the restriction of U outside C is an involution. Symmetry of Q_f U on that complement means Q_f commutes with U there, so U sends f to ±f. Since q_1 fixes f, B_1 also sends f to ±f. For an orthogonal matrix such a real eigenvector is in the kernel of its skew matrix. Thus any nonzero skew range of B_1 would be perpendicular to f. But it must contain an original unseen eigenvector with nonzero f component. Hence B_1 is symmetric too.

Put T=Q_k U on the entire card. On C it is symmetric from the nonalternating case; elsewhere it is the involution U. It is therefore symmetric orthogonal. Since B_1=Q_l T is symmetric, T commutes with Q_l, yielding T l=±l. Restrict to C. There l is the indicator of the two mixed sites, with k signs opposite, so Q_k fixes this restriction. The equality T l=±l would then say that the four-cycle permutation sends this two-site indicator to itself or its negative. The latter is impossible by nonnegativity and the former by transitivity of the four-cycle. Contradiction.

The skew rank cannot be zero because the k-containing cycle has length at least four, nor two or six by the preceding arguments, and it is even. Hence it is exactly four. The only remaining cycle patterns are the exact double-four pattern in section 3, or a five/six-cycle containing all four k sites (with the rest involutory). No assertion is made here that either remaining pattern is attainable.

## 5. Self-audit and source limits

The asymmetry between the two mixed sign patterns is essential: this result is at omissions on g, opposite k, after normalizing l's two mixed signs to agree. It does not assert the rank-six exclusion at f omissions. Cycle sums in section 2 use the already proved saturation N containing l; no claim is made that general permutations conserve l on individual cycles. In section 3 q_2 preserves the exact k cycle because f is disjoint from it, which is why its skew block analysis is valid; no such block assumption is used for the remaining five/six-cycle geometries. Nonzero unseen-root residual skew ranges contain the original eigenvectors by the dimension-two block argument, and each original eigenvector has nonzero f,l components by the nonzero cross coupling. Symmetry commutation and transitivity in section 4 do not impose any restriction on the involutions off C beyond that obtained from the rank. This is an exact structural exclusion, not a bounded-order search.

Credit the underlying [Stanić rank-four signed classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas low-corank approaches](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof inaccessible), and [Shabbir's GM-switching working note](https://amessbee.github.io/reconstruct/) (author summary accessible, linked LaTeX source unavailable). Renewed checks of [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) and its Zenodo PDF found the abstract accessible but PDF/record unavailable; distinct-response instances may overlap, no validity or priority assessment. No exact earlier six-collar skew exclusion identified in bounded review. General Kelly–Ulam, the unequal-leaf cases, and the six-collar double-four remainder stay open. No independent review or formal verification; retain on research.
