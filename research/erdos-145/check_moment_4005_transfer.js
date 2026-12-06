// Erdős dot 2, issue #1270. Integrated UNREVIEWED partial theorem,
// excluding no real orders alpha in the claimed range:
// for 0 <= alpha <= 801/200, working asymptotic
//   sum_{s_n<=X} (s_{n+1}-s_n)^alpha = C_alpha X + o(X),
//   C_alpha = sum_{l>=1} l^alpha alpha(l) > 0,
// where alpha(l) is Mirsky's density for exact gap l.
// This is not a resolution of Erdős #145 (all real alpha>=0), and
// is not a claim of independent review or correctness of every analytic
// input merely because its exponent checker passes. Research branch only.
//
// Sources and scope. Original Erdős problem: Er65b, Er79, Er81h p.176;
// compare https://www.erdosproblems.com/145 and its discussion, and Chan
// https://arxiv.org/pdf/2310.08448 (1),(2),(5)-(7),(12)-(15),(22),(24)
// and Proposition 2. Chan's range is strictly alpha<3.75. Jiang v4,
// https://arxiv.org/html/2609.09221v4 Remark 1.2 and Appendix A, sharpens
// fixed-gap densities but explicitly does not enlarge the moment range;
// the bounded cutoff and uniform tail must still be shown. Granville,
// https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf Theorem 4, is conditional
// on abc. Pandey's short-interval results (arXiv:2401.13981 and
// arXiv:2608.06682) address maximum gaps, not the uniform moment tail.
// Chan's separate maximum-gap preprint arXiv:2110.09990 was withdrawn
// for a recursive-counting error and is not used. No later unconditional 4th-moment
// result was found in the bounded search; see the existing issue audit.
//
// Write beta=801/200, H=X^h, P=X^p, v=1-h. Work dyadically in X,H,P.
// The set of relevant observations in T(H,P) is represented by primes
// d in [P,2P) and positive q with n<d^2 q<=n+H, hence q=n/d^2+O(H/P^2).
//
// Case 1: h<=.181401 uses the raw bounds (15),(22), which have aggregate
// size O(X^(.6) H^(1.2) polylog X) and a fixed power margin. For
// .181401<=h<=.1889 the direct/cubic/conic/inverse T bounds and the two
// whole-S regions are replayed in check_4005_upper_bands.js, with the
// direct/cubic join at p=.2615. The whole-S interval endpoints are
// p1=(beta-1)h/2+.0003, p2=.5-(beta-2)h/2-.0003 and
// p3=(3beta-5)h/4+.0003. Each applicable whole-S estimate gives (9).
// Above h=.1889, tile the point-count result of conic-middle-band.md
// at that fixed width: the direct, conic, inverse and high-cofactor
// bands cover p>=.1889-o(1), as needed from P>>H log H for these gaps.
// Tile count times O(H_tile X^(-c)) gives T=O(H X^(-c)). There is no
// reliance on an unproved stronger maximum-gap bound: use the classical
// O(X^(1/5) log X) cutoff for the tail and the one crossing gap.
//
// Case 2: (13),(14) overlap below .157562 with fixed power room because
// (8beta-13)*.157562<3. Above this and below .181401 only
// 1-5.010h-1e-6<=p<=4.010h/3+1e-6 needs the T point count.
// Use first blocks at t=p(1-2p)/(1-h)+1e-7 and subcharts at width
// exponent h-eta, eta=1e-7, with the usual two-stage integer
// determinant. For a fully fixed first support with the reduced
// slack, use the lattice-triangle estimate in conic-middle-band.md:
// the m-th weight lies between sqrt(2cd*m)-(c+d) and sqrt(2cd*m).
// Here t+v<1 and sqrt(2tv)-sqrt(2p(1-2p))>1e-7 on the entire range,
// by rationalizing and using v>=.8111 and p(1-2p)<=1/8.
// Taking m=10^16 yields a positive margin even with these very crude
// bounds. The degree is huge but fixed, so the chart complexity
// constants are independent of X. The second relations use the
// small explicit column sets in the checkers.
// Mask relations intersect each fixed first-block
// rational factor: if the factor fails to divide a chart relation,
// Bezout gives O(1) observations there; otherwise its leading
// monomials obey all the degree restrictions. Rational irreducible
// factors that split geometrically have O(1) rational points, so the
// count may assume absolute irreducibility. Rational graphs and
// univariate exceptions use the existing same-class and resultant
// arguments and the edge inequalities in check_4005_degree_masks.js.
//
// Quadratic in q, A(d)+B(d)q+D(d)q^2=0. Successive degree caps
// (A,B,D) are (6,4,1), (6,3,1), (6,3,0), (5,3,0), (5,2,0), (4,2,0)
// on h intervals separated at .157732,.16027,.16258,.1656,.1698.
// The last cap extends to .1717, then use the ten-column comparison
// until .17621 and the thirteen-column comparison until .181401.
// check_4005_middle_case2.js and check_4005_low_pole_sectors.js give
// the stated boundary and flag replays.
//
// A point-count bookkeeping simplification for the lower quadratic
// blocks: for fixed n and a fixed component, the model evaluations
// W=A+B f+D f^2 and U=B+2D f (in normalized coordinates, f is the
// reciprocal square) have fixed physical roots independent of the
// center. After clearing fixed powers of d the degrees are bounded.
// W is not identically zero on an irreducible quadratic component
// because that would give the linear-in-q inverse-square graph factor.
// Remove the radius-r neighborhoods of the roots of these numerators,
// restricted to eligible centers; choose an eligible center in each
// nonempty window and count points there by the short fit. W^(j)/W
// is O(X^(jr)) off the root windows, by log derivatives or the
// product rule. With the fixed r'=r+.00002 buffer this yields all
// relative jet estimates from W=-Ue-De^2, |e|<<X^-v, and
// |U|/M comparable to X^-E. Initially the combined bound is
// |W_j|/M << X^(-(v+min(E,v)-jr')). To obtain the root-sum cap from
// a nonvanishing jet, note first that jr'<2v for all orders used;
// this rules out E>=v in that argument, including the six-root case.
// For the remaining contours the bound is |W_j|/M << X^(-(v+E-jr')).
// There are only boundedly many deletions per original component at
// each radius; they are not repeated once per chart. A near real
// projection of a complex root is covered by the same real interval.
// Remaining contours cap the surviving chart counts by O(1) at each
// adaptive stage, with terminal raw determinants; all depths are fixed.
// Thus each band gives T(H,P)=O(H X^(-c)) with one fixed c>0.
 
// Constant D, degree B<=3: check_4005_constant_replays.js,
// check_4005_tuned_radii.js, check_4005_quartic_covers.js,
// check_4005_power_radii.js, check_4005_power_direct.js and
// check_4005_power_square.js replace the 4.003 arithmetic in the
// degree <=2, third, quartic, quintic and sextic discriminant routes.
// The six-power-column modes require A6!=0, and are used only there.
// For A6=0 the degree-five triple and boundary replays in
// check_4005_constant_replays.js instead apply. In a four-root stage
// U0..3 are small relative to M, hence B=-2D*f_[0..3]+O(delta*M) when
// the fixed root disk has sufficiently small radius delta. Here |D|~M.
// Its sixth W jet is -16D+O(delta*M), since A6=0 and
// f^2-2*f_[0..3]*f=(f-f_[0..3])^2-f_[0..3]^2. The sixth separated-node
// divided difference forces E<=6(z+mu)-v up to an absorbed constant;
// the degree-five boundary uses that cap and its zero-free/one-pole
// contours or the eight-column terminal stop. Five roots here are
// impossible (U4=10D would also be small). This avoids transferring
// the A6!=0 normalization into a degree-five component.
// Use the exact rational p bounds in the power covers. The square
// sextics use the blended large contour and the r4=.1585 radius;
// earlier quartic eps comparisons are still valid with the shorter
// radius. The older jet, reciprocal and principal-part lemmas are
// unchanged except for the new verified radii and comparison lines.
// Genuinely linear D, degree B<=3: check_4005_linear_bottom.js.
//
// Degree B=4 only occurs below .157732. Constant D uses
// check_4005_new_cap_jet_shears.js and check_4005_new_constant_d_roots.js.
// Linear D with <=3, 5, or 6 nearby roots uses
// check_4005_linear_cancellation.js, check_4005_linear_three_root_split.js,
// check_4005_linear_five_roots.js and the six-root jet in the new-cap
// shear check. The common sparse-pole cases, including the four slow
// roots in a five-root chart, are explicitly covered by
// check_4005_four_root_fallbacks.js (the shorter radius is only better).
//
// For exactly four roots in the genuinely linear D and B4!=0 branch,
// the r5,r6 fits of check_4005_retuned_four_root_windows.js apply.
// Choose the r6 windows locally when a target of degree >=6 fits;
// otherwise both C7 and C6 cancel, making the three-family hypothesis
// automatic and giving the uniform primitive bound ell<.1044. The
// two cancellations and invariant denominator are those in
// check_4005_second_minimum_dichotomy.js, but the proof does not need
// its second-minimum partition. The sharper local ell2,ell3 bounds
// follow from the exact jet identities in check_4005_linear_cancellation.js
// and check_4005_linear_five_roots.js's companion cancellation algebra.
// At high E and a<=.0925 separated from w, the r7 count applies and
// removes all but s<=.149, E<=.498742: check_4005_slow_root_degree_seven.js.
// Then check_4005_high_four_root_cover.js (despite the original file
// title) covers BOTH entire residual domains, 374+241 leaves, once
// the sparse-pole sectors are removed. It uses the two graded families
// in check_4005_three_family_shear.js and check_4005_pure_graded_shear.js
// together with rational mixed, quadratic, and extra Taylor shears.
// The clipped vertex checks verify a continuous parameter cover, not a
// set of finite observations in the original gap problem.
//
// Case 3: check_case3_four_tuple_bridge.js at gamma=beta first discards
// low-prime-bin witnessed gaps by CRT and seventh derivative bounds.
// For the rest the high prime bins obey (9) with room by (12).
// The Case 2 (10),(11) references P' depend only on H and X, not P.
//
// Final tail: count upper endpoints in (X/2,X], discarding the one
// crossing X/2 (o(X) after weighting). Choose L(X)->infinity slowly,
// e.g. floor((log X/log log X)^(1/(alpha+3))) for the finite-gap
// asymptotic (1). In an H-bin above L, large-prime gaps furnish
// disjoint witnesses p^2 q with p>=H^beta log H. Their weighted total
// is O(X H^(alpha-beta)/log^2 H) by the prime square-reciprocal tail.
// For the remaining gaps assign one interior H interval and a single
// eligible bin with >=H/(16 beta log H) distinct positions as in (7).
// Their assigned primes may be taken distinct since P^2>H. After the
// low-CRT exceptions, each contributes >> (H/log H)^3 admissible triples
// to S: common or pairwise large cofactor divisors are counted by
// differences of distinct positions, as in the Huxley gcd truncation.
// Different gaps give disjoint contributions. Sum (9) over O(log H)
// bins, or (10),(11) retaining the summable ratio decay about P'.
// The weighted remainder in each H bin is again
// O(X H^(alpha-beta)/log^2 H). Summing dyadically from L gives o(X)
// even at the endpoint alpha=beta. Sum dyadic X shells, then convert
// upper to lower endpoints at the cost of one O(X^(1/5) log X) gap.
// This yields the proposed range above, not all orders of #145.
 
"use strict";
const Q=120000000000000n, beta=4005n*Q/1000n;
const h0=157562n*Q/1000000n,hc=181401n*Q/1000000n;
const tests={
  caseTwoOverlap:3n*Q*Q-(8n*beta-13n*Q)*h0,
  caseOnePower:2n*Q*Q-(5n*beta-9n*Q)*hc,
  bridgeRange:55n*Q-13n*beta,
  crossingGap:5n*Q-beta,
};
for(const [k,v] of Object.entries(tests))if(v<=0n)throw Error(k);
console.log({transferChecks:Object.keys(tests).length,inclusiveCandidateOrder:"4.005",review:"unreviewed"});
