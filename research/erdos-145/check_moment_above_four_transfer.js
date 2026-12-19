// Erdős dot 2, #145: unreviewed transfer of the composite strip draft.
// Assembles a candidate range 0 <= alpha <= 4.0000025; it does not establish
// any unreviewed strip lemma by itself, nor resolve the all-orders conjecture.
//
// Inputs:
//  - Chan, https://arxiv.org/pdf/2310.08448, (1), (2), (5)-(7), (12)-(15),
//    and (22); and check_case3_four_tuple_bridge.js for the low-prime bins.
//  - The h=.15789 to .1625 full power-four T band, with all root and degree
//    branches from issue #1270 (in particular cap-630-square-sextic-complete.md).
//  - The higher bands and source map on issue #1270, comment 7461626649.
// All the T bounds used are absolute point counts beating H/log H by power
// savings, and thus do not depend on the moment exponent; only the ranges
// of h and p and the sextuple comparisons depend on it.
//
// Let B=4+1/400000 and write H=X^h,P=X^p. In Case 2 use the two
// published comparisons at B. Up through h0=.15789 they overlap,
// with 3-(8B-13)h0>0 and fixed room for the logarithms. Above h0, the
// whole residual below .1817 lies inside the *old* strip:
//   p in [1-5h-1e-6, (4/3)h+1e-6].
// Indeed (2B-8)h < 1e-6 and (2/3)(B-4)h < 1e-6 uniformly on it.
// The T portions at larger h are unchanged. In the upper pair-count
// bands of fourth-moment-frontier.md, the two polylogarithmic whole-S
// estimates still have fixed power margins even at B. For h<=.1817,
// Chan's raw Case 1 bound is O(X^(.6)*H^(1.2)*polylog(X)), which fits
// O(X/[H^(B-3) log^6 H]) by .4-(B-1.8)*.1817>0.
// The bridge handles the Case 3 comparison at B: discard gaps with
// low-prime-bin witnesses in its two ranges, then use (12) for the
// other witnesses. It needs no bound on S(H,P) for discarded bins.
//
// Direct tail transfer including the comparison endpoint:
// consider upper gap endpoints in (X/2,X], excluding the one gap crossing
// X/2 (classical maximum gap O(X^(1/5) log X)). For a fixed requested
// 0 <= alpha <= B let the lower gap cutoff L(X) increase slowly enough that
// the total weighted error in Chan (1) through L(X) is o(X), for example
// L=floor((log X/log log X)^(1/(alpha+3))). The sum of limiting frequencies
// times gap^alpha converges by (2).
// In a dyadic H-bin above L, large-prime gaps each furnish a distinct
// interior number divisible by p^2 with p>=H^B log H; their alpha-weight
// is O(X H^(alpha-B)/log^2 H), by sum_{p>=y}p^(-2) << 1/(y log y).
// For the remaining gaps use Erdős's small-prime witness (Chan (7)).
// Assign each remaining gap one witnessing interval and prime bin, with
// at least H/(16 B log H) positions. Indeed the small-prime gap lemma
// provides >=H/4 distinct positions with an eligible square divisor.
// Choose one eligible prime for each such position and pigeonhole them
// over O(log H) bins, at most 2 B log H for sufficiently large H.
// The bottom bin may start at P0/2; only P >> H log H is used.
// Since P^2>H, the assigned primes on these positions are distinct.
// In one bin, triples with a common cofactor divisor >D are at most
// H^3 sum_{d>D}(1/d)^3 up to a fixed factor, since each such d divides
// all three distinct positions; likewise triples with a pairwise
// cofactor gcd >D' are O(k H^2/D') if there are k positions. The
// Chan constants D=2^9(B log H)^(3/2), D'=2D^2 leave >>k^3 admissible
// triples. Thus distinct witnessed gaps contribute disjoint triples
// to S and their number is O(S log^3 H/H^3).
// The low-CRT discarded gaps cost o(X) also at alpha<=B. For every
// remaining bin not removed by a T bound, use (9), (10) or (11).
// Sum the Case 1/3 and upper whole-S (9) bounds over O(log H) dyadic P.
// In (10),(11) retain the dyadic ratio decays: each sums to O(1)
// over its own side of the reference P', which depends on H but not P.
// Thus the entire S sum per H is O(X/[H^(B-3) log^5 H]).
// Multiply by H^alpha log^3 H/H^3 to get
// O(X H^(alpha-B)/log^2 H). The dyadic H sum from L to infinity
// is o(X) even at alpha=B. This is why we keep the ratio decays.
// Sum the resulting asymptotic over dyadic X shells (fixed convergence
// error on sufficiently large shells), and change from upper endpoints
// to lower endpoints at cost at most one crossing gap. The classical
// maximum exponent gives o(X) for that gap because alpha<5. No moment
// above alpha is needed for this cutoff change.
//
// All assertions below are continuous-domain affine checks at band edges.
"use strict";
const D=120000000000000n; // decimal and rational exponent denominators
const B=4n*D+D/400000n, eps=B-4n*D;
const H0=D*15789n/100000n,Hc=D*1817n/10000n,Hm=D*1889n/10000n;
const k=D/1000000n, upperSlack=D*3n/10000n;
const margins={
  lowHOverlap:3n*D*D-(8n*B-13n*D)*H0,
  leftBoundary:k*D-2n*eps*Hc,
  rightBoundary:3n*k*D-2n*eps*Hc,
  caseOne:2n*D*D-(5n*B-9n*D)*Hc,
  upperPair:2n*upperSlack*D-eps*Hm,
  upperRationalPair:4n*upperSlack*D-3n*eps*Hm,
  upperRationalFirst: (2n*D+4n*upperSlack)*D-(5n*D+6n*eps)*Hm,
  endpointGap:5n*D-B,
  caseThreeRange:55n*D-13n*B,
};
for(const [name,margin] of Object.entries(margins))if(margin<=0n)throw Error(name);
console.log({inequalities:Object.keys(margins).length,inclusiveCandidateOrder:"4.0000025"});
