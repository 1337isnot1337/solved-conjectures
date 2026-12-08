// Erdős dot 2, #145. Candidate asymptotic for moment orders 0<=alpha<=4.003.
// This is a composite UNREVIEWED result, not a full resolution of the named
// conjecture. Its finite certificates check inequalities behind the
// corresponding analytic strip arguments; they are not independent review.
//
// Set B=4.003, H=X^h, P=X^p, v=1-h. We use Chan's paper
// https://arxiv.org/pdf/2310.08448: (1),(2),(5)-(7),(12)-(15),(22),(24),
// and Proposition 2. The proof applies directly to each dyadic X shell.
//
// Case 2: (13),(14) overlap below h0=.1576945 with a fixed comparison
// margin because (8B-13)h0<3. Above h0 and below h_c=.18155 the
// only uncovered region satisfies 1-5.006h-1e-6<=p<=4006h/3000+1e-6.
// The point-count inputs on this whole region are:
//   check_lower_support_4003.js (bounded-degree masks and rational graphs).
//   Below .1625, constant D: the two at-most-three-root replays, small
//     pole sectors, degree-five boundaries, the degree-six raw stop,
//     and the full discriminant replay by degrees <=2,3,4,5,6.
//     File names: check_4003_disc{5,6}_three_roots.js,
//     check_4003_disc5_boundaries.js, check_4003_low_pole_sectors.js,
//     check_4003_{disc02,disc3,disc3_rectangular,quartic_covers,
//        height_and_root_free,dual_shear,power_covers,square_sextic_budgets}.js.
//     For A6=0 use the degree-five branches; with A6 nonzero the shorter
//     pure-degree raw stop applies. The candidate analytic lemmas are the
//     same as at four, with the widened numerical constants and the new
//     rectangular fallback documented in the checkers and tracking issue.
//   Below .1602, genuinely linear D: check_4003_linear_bottom.js after
//     deleting the radius-r1 slope neighborhoods and the eight relative
//     derivative sublevels. With five near roots, the nonzero seventh
//     jet forces E<.215, inside the older low-product regime. With four,
//     use the relative-jet version of the four-root cover; with three,
//     use the corresponding single broad cover, not the older slab cut.
//   .1625 to .18155: check_4003_middle_case2.js and the earlier masks
//     (5,3,0), (5,2,0), (4,2,0), then the ten- and thirteen-column linear
//     supports with the smaller chart slack. The old top-strip isolated-
//     pole proof at order four is not needed; its widened scale inequality
//     fails, and the sixth-jet three-root certificate is used instead.
// On each band these are candidate counts O(H X^(-c)) for some fixed c>0;
// the finite adaptive depths and fixed degrees permit one small c.
//
// Case 1 up through h_c uses the raw bound O(X^.6 H^1.2 polylog X);
// .4-(B-1.8)*h_c>0 checks the endpoint, with power room for logarithms.
// From h_c to .1889, check_4003_upper_bands.js replays the translated
// pair/conic/direct/cubic/inverse bands; every bin has (8) or the whole S
// bound (9). Tile the .1889 point bound at greater widths up to the
// classical cutoff H<<X^.2 log X. The Case 3 bridge applies at B and
// discards the low P witnesses before the high P sextuple comparison.
// It does not assume that (12) holds with the target exponent at low P.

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

"use strict";
const Q=120000000000000n, beta=4003n*Q/1000n;
const h0=1576945n*Q/10000000n,hc=18155n*Q/100000n;
const tests={
 caseTwoOverlap:3n*Q*Q-(8n*beta-13n*Q)*h0,
 caseOnePower:2n*Q*Q-(5n*beta-9n*Q)*hc,
 bridgeRange:55n*Q-13n*beta,
 crossingGap:5n*Q-beta,
};
for(const [k,v] of Object.entries(tests))if(v<=0n)throw Error(k);
console.log({transferChecks:Object.keys(tests).length,inclusiveCandidateOrder:"4.003"});
