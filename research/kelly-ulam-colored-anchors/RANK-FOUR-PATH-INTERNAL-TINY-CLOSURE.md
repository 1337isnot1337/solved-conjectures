# Entire internal-tiny versus eight signed path excluded

31 December 2026. Restricted ordinary vertex-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The last two full-row coefficient tuples with a tiny internal type on the mixed shore of the four-type connected signed path are impossible. Together with the [split-pencil closure](RANK-FOUR-PATH-MIXED-EIGHT-SPLIT-CLOSURE.md), this excludes the entire (internal tiny, endpoint large) versus (4,4) size orientation at walk corank four and aligned rank-four discrepancy, for arbitrary graph order and exterior. The endpoint-tiny mixed orientation still has 48 necessary profiles; disconnected rectangles and rank-two discrepancy remain.

## 1. Exact two-tuple input and the unseen signed line

As in [the reverse profile filter](RANK-FOUR-PATH-MIXED-EIGHT-REVERSE-FILTER.md), write the source internal y of size two, source endpoint x of size four, opposite internal z and endpoint w of size four each. D=y odot (z+w)+x odot z. The remaining two tuples in the unnormalized signed basis (y,x,z,w) are

    L=(-1,0,0,0), R=(0,1,1,-2);
    L=(0,0,0,-1), R=(-1,-1,-1,1).

Both have four simple invisible roots, unseen counts (0,1,2,0), and both rational cross entries nonzero at each source direction. At an x omission, the unique unseen original eigenline is respectively

    phi=y+w,   A phi=-3 phi;
    phi=y-w,   A phi= 2 phi.

These follow by direct multiplication of the previously specified four-dimensional adjacency restriction. Both lines have nonzero y and w projections, and vanish on x. Let P be any genuine old-to-new matched card permutation at an x site, q=Q_z Q_w the shore reflection, B=qP the commuting orthogonal residual fixing the old card's walk space. The apex bound gives rank(B-B^T)<=2, and rank(P-P^T)<=6 by the usual skew expansion. Since all eight opposite sites have unique full responses and changed rational row entries, all are on non-involutory cycles. Thus the skew rank is four or six.

At rank four the eight sites exhaust the two exact four-cycles on the opposite shore. The residual acts involutorily outside that shore. Its skew, if nonzero, would contain the original unseen eigenvector phi with nonzero y projection, impossible with skew supported only on that shore. Hence the residual is symmetric. This is precisely the qualified eight-site motion used in the earlier paired-column table.

## 2. Exclude skew rank six by the exact local square test

At rank six, equality in the expansion

    P-P^T=(q-I)B-B^T(q-I)+(B-B^T)

puts both signed directions z,w and the original unseen eigenvector phi into N=range(P-P^T), because the residual must have skew rank two at the unseen simple root. It follows that y is in N too. Their disjoint support has ten signed sites. The argument in [the earlier mixed-eight theorem](RANK-FOUR-UNBALANCED-C4-MIXED-EIGHT-CLOSURE.md), section 4, applies without change: it depends here only on the support, the two-dimensional reflected plane, the nonzero opposite-shore component of the unseen eigenvector, and the one unseen root, not on the old four-cycle discrepancy.

For completeness, the union of non-involutory cycles at rank six has at most twelve sites. A single cycle gives at most eight, insufficient. Two cycles (skew ranks four and two) can reach ten sites only at lengths six and four, with no passive site; the six-cycle parity classes each have three signed entries, impossible since every separate signed line in N must balance separately on each parity class. Three cycles have lengths 3,3,4 (all signed, contradicting the odd parity of a triangle), 3,4,4 (one passive site), or 4,4,4. At twelve sites N is a direct sum of three quarter-turn planes, with q negating the two-dimensional shore subspace Z=span(z,w) and fixing its orthogonal complement in N. The four-dimensional perpendicular compression of the quarter-turn has rank at least two, because its kernel injects into the two-dimensional Z. The rank-two residual skew must therefore have its entire range perpendicular to Z, contradicting the nonzero Z component of phi. Only the 3,4,4 pattern remains.

Every triangle must contain the passive site and one opposite-sign pair belonging to a single signed type. Each four-cycle consists of two antipodal signed-balanced pairs (one same-type opposite-sign pair on each parity class). This follows from individual signed lines' membership in the actual skew range. All other motions are involutory and outside these support sites. The prior exact local generator enumerates all 480 such permutations on z4,w4,y2 and a single passive site, and retains 192 whose integer-scaled residual skew K_s=(2qP)-(2qP)^T has rank at most two. If rank six were possible, the actual rotating residual has rank two and its range includes phi. For a real skew rank-two operator its square is a negative scalar on its range. Hence the necessary condition K_s² phi=-gamma phi with gamma>0.

[The exact final certificate](four-type-path-internal-tiny-final.js) directly applies the earlier complete local generator to the two displayed unseen lines. In each case all 192 candidates fail the nonzero proportionality condition, checked by cross-multiplying integer components. Thus no rank-six actual card match exists. All x omissions qualify for the symmetric exact-two-four-cycle table, as already do the y omissions (b(y)=0).

## 3. Both source types qualified: zero allowed cross incidences

Apply the same [exact paired-column table](RANK-FOUR-PATH-ALLFOUR-PROFILE-FILTER.md), but now with both source types qualified. The tiny y internal has one positive and one negative site, with forced opposite-shore columns (1±(z+w))/2. The large x endpoint has forced columns on z, and its inactive x–w incidence block is not assumed empty. Enumerate its 90 ordered binary possibilities with both signed balances, exactly as in the earlier path filter. For each R coefficient matrix and each incidence choice the same fixed opposite-shore induced graph, compatible degree orders, actual quarter-turn action and arbitrary full neutral exterior word multiplicities are required across both source types.

The exact verifier returns, for each profile,

    local motions 480, residual skew rank <=2: 192,
    unseen-square survivors 0,
    cross incidence configurations 90, paired-column survivors 0.

Therefore neither full-row tuple is possible. Together with the preceding 16 split-pencil exclusions, this proves the complete internal-tiny versus eight orientation impossible. Remaining connected path cases have a tiny endpoint, large internal type and two opposite large types; the 48 necessary profiles for that orientation are not addressed here.

## 4. Audit and attribution

The input visibility and support conditions are the exact prior tuple filter results, not a leading-order assertion about the absent edge. Rank-six support saturation includes the unseen y component, and the parity exclusions do not assume each whole changed type is confined to one cycle for a nonscalar resolvent row. The local square test uses only a necessary property of a rotating rank-two skew block and the actual original unseen eigenvector. The passive site represents every possible exterior choice; no parent graph order is bounded. The final paired-column test retains the actual neutral inactive incidence block and arbitrary exterior multiplicities. Every arithmetic check is exact integer arithmetic; this is a direct written self-audit, not independent review or formal verification.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), the earlier paired-card support and exact skew-square method, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) earlier low-corank framework (underlying proof inaccessible). [Rutz](https://aixiv.online/abs/2612.12018) advertised a distinct-response theorem; the tiny repeated pair here falls outside that advertised scope, and full manuscript remains inaccessible in the bounded direct source review. No priority or correctness conclusion about other proposals. The universal conjecture is unresolved. Retain on research.
