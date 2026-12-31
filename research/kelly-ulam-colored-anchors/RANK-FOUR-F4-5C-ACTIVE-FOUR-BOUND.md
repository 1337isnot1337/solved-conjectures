# The active R direction of unequal 5c has four sites

31 December 2026. Restricted progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the remaining nonscalar unequal-leaf F4:01346 branch, the direction of the opposite shore coupled to the large leaf has exactly four sites. Of the 88 previous exact necessary tuples only 64 remain. The whole graph order/exterior remains unrestricted. No complete 5c or general reconstruction claim, independent review or priority.

Use [the double-four and unequal moment closure](RANK-FOUR-F4-5C-DOUBLE-FOUR-CLOSURE-AND-UNEQUAL-MOMENTS.md) and [the pure-high exclusion](RANK-FOUR-F4-5C-PURE-HIGH-CLOSURE.md). All surviving 5c mates now have x4,y2 pure leaves, nonzero epsilon, active opposite direction t, other direction t', and common invisible space K=span(x,s) orthogonal direct sum W with s=t+epsilon y. Both planes invariant; realigned adjacency discrepancy x odot s, exact resolvent difference (x odot s)/p(Z) for the active monic quadratic. The totally exterior-of-x invisible space K_ext=span(y,t,t') is span(s) plus W.

At every x omission v, the tiny literal realignment fixes v, so the actual ordinary card matches. The exact row scalar direction s and the signed cycle sum of rational paired points force any signed restriction of s to an actual cycle to belong to K. On the R shore a restriction must have form a t+b t'. The nonempty pure t' type where t is zero forces b=0, so a is either zero or one. Hence one actual cycle C contains every t site. Two conjugators fixing v are Q_s (rank one away from identity) and Q_Kext (rank three). Their residuals B_1,B_2 satisfy

    rank(skew B_1)+rank(skew B_2)<=4,
    rank(skew P)<=2+rank(skew B_1)<=6.

This is exactly the determinant complement argument in [the earlier active-line bound](RANK-FOUR-F4-UNEQUAL-ACTIVE-R-SUPPORT.md), section 1: both roots of the active plane visible; roots of W distinct because of original L projection injectivity, with coincidences with active roots visible doubled and contributing no skew. At any unseen simple W root the relative reflection negates its original eigenvector in the at-most-two-dimensional invisible card eigenspace, toggling determinant, so at most one of the two residuals rotates there.

Let m_t=|supp t|. It is positive even; by 5c bounds at least four and at most six (each arm includes two nonempty even types, total R at most eight and third type nonempty). If m_t=6, C has at least six sites, so skew P at least four.

At rank six, saturation with B_1 puts s and both unseen W eigenvectors in N=range(skew P), hence all K_ext. In particular y,t,t' lie in N, with total y plus R support at least ten sites. If C has length six, t must sum to zero on each parity class of three sites, impossible for six +/-1 entries. If C has length seven/eight it consumes all rank six but cannot contain the at-least-ten sites. Thus rank six impossible.

At rank four, C is exactly the six t sites and every other cycle involutory. B_1 skew rank cannot be zero. If it is two, saturation puts s in N, impossible because its nonzero epsilon y component lies outside C. If B_1 skew rank is four, B_2 is symmetric, so Q_Kext P Q_Kext=P^T, preserving N and anticommuting with its invertible skew operator there. The positive and negative reflection eigenspaces inside N must have equal dimension two. Hence dim(K_ext intersect N)=2. But a K_ext vector supported on those six t sites has no y component and its t' coefficient must vanish (nonempty pure t' sites outside them). Therefore that intersection has dimension at most one. Contradiction. No rank four either.

Thus m_t=4, forcing the pure active type and G each of size two, other pure type of size two or four. No exceptional eight-cycle case arises because 5c always has the other pure type.

Apply this exact condition to the [paired-column certificate](fivec-paired-column-count-filter.js) output after excluding the sixteen pure-high tuples. Direct check:

```js
const low=afterDelta.filter(t=>t.miss[t.m===4?2:4]<=1);
const activeFour=low.filter(t=>(t.m===4?t.H+t.G:t.G+t.M)===4);
if(low.length!==88||activeFour.length!==64)throw Error("active-four count");
console.log({previous:low.length,remaining:activeFour.length});
```

The result is 64 tuples: 48 on the six-site R profile (both S=0 and S=2, both unequal orientations) and 16 on the eight-site R profile, where only the other pure type is enlarged and S=0. All remain open and require actual card arguments.

Audit: the scalar-row cycle restriction is used only after the proven active-plane invariance; the two residual determinants use both W roots only if unseen/simple, not assumed generally. At rank four the dimension-two intersection follows from symmetric B_2, not erroneous rank saturation of a three-dimensional reflection. The nonempty inactive pure type is essential for the intersection and for excluding the rank-six eight-cycle. This is an analytic structural size bound applied to the exact earlier tuple list, not a graph-order enumeration.

Attribution as in [the previous active-line bound](RANK-FOUR-F4-UNEQUAL-ACTIVE-R-SUPPORT.md), [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) and [Rutz](https://aixiv.online/abs/2612.12018) (proposed distinct-response proof, full text inaccessible). Self-audited only; no priority or full conjecture resolution. Keep on research.
