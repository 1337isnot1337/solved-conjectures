# Pure inactive rectangles: common seven exterior sites, and remaining obstruction

31 December 2026. Research continuation of [the 28-profile source-mask filter](RANK-FOUR-TWO-RECTANGLES-SOURCE-MASK-FILTER.md). The results here concern structural conditions, with arbitrary graph order and exterior. No further coefficient profile is excluded by the new finite tests.

## 1. Every remaining full-row restricted invisible root is simple and seen

The 28 surviving pairs have L=(a,b,b,a), R=(e,f,f,e), a,e in {0,-1}, b,f in {-1,0,1}. The normalized invisible restriction splits under x±y and z±w into two symmetric two-by-two matrices

    [[a+b,-2],[-2,e+f]], [[a-b,-2],[-2,e-f]].

Every basis direction has a nonzero projection in both planes, and neither plane has an eigenvector with a zero coordinate (off-diagonal -2). The earlier exact 28-pair list has four distinct roots in every case: computing the two quadratic discriminants gives four pairs with (16,16), twelve with (17,17), eight with (16,20), and four with (17,25). Equal discriminants in a pair do not give equal spectra: the exact rank of the flattened I,A_K,A_K²,A_K³ is four in each. The Krylov rank of each coordinate is also four. Thus each remaining active omission sees all four roots, not merely all but one. This does not imply that the card is controllable.

## 2. Pure inactive configurations force common exterior partners

The three canonical incidence representatives in the previous note include both inactive blocks zero and both full. The second is the complement of the first, up to sign-normalized within-type relabeling, so consider zero. The two source types have full columns (12,12,3,3,192,192,48,48), in the prior coordinate order. The full-row coupled condition entails b or f nonzero; orient the shores so the target's within-shore off-diagonal coefficient is nonzero.

Run the finite invariant induced-graph and degree-order routine on that target shore, retaining its complete set of actions at each actual omission for one fixed common full degree order. This *relaxes* the neutral-count feasibility test, so every actual graph must be represented. The exact [verifier](two-rectangles-pure-common-seven.js) obtains 32 different eight-omission action-support/word-set records (some arise from more than one labeled mask). In every record, **every** action option at every omission maps all seven surviving source columns to the same multiset of seven neutral words, with one word once and three words twice. The code checks the common multiset over all options, not just a sampled tuple. There are 16 distinct such multisets across the records. The target has a nonzero off-diagonal coefficient throughout; the analogous assertion is not made for a scalar target.

For the actual four-type discrepancy, each source column is nonneutral; the actual outside permutation is an involution and all true exterior words are neutral. Therefore precisely the seven exterior vertices with the checked multiset are present in the entire graph: the multiplicities are fixed by the inverse word action and the surviving nonneutral counts. Let E be that fixed seven-vertex set, disjoint from both shores. Every omission v in the source shore S maps S−v bijectively onto E. The edges within S and E do not change in the switching. Consequently H=G[S] is regular, by equality of edge numbers of all vertex-deleted cards with the common E. The same E also gives equality of their word-colored induced graphs with the actual transport labels.

For these pure configurations the direct degree-order routine, for either shore, always yields exactly two low vertices and six high vertices for any common admitted order. The actual gap is one: the two low vertices cannot form a union of length-four cycles, and across a cycle step the full-degree difference is a difference of two binary incidences to the omitted vertex. The equal-degree condition alone would not suffice.

## 3. Stronger local consistency tests are feasible, not a closure

The verifier also tests the following extra necessary conditions on the zero-block pure case, on the oriented direction whose target coupling is nonzero. This deliberately drops some previous paired-profile restrictions, and does not assert actual complete deck realizability.

Fix a source mask, source full degree order (normalize its two levels to 0 and 1), a record from section 2, and the exterior word multiset. Enumerate every source-to-E bijection at every omission using the word multiplicities, encoding the transported source-card induced graph in the seven fixed labeled slots. Require a common 21-bit exterior mask across all eight omissions.

Let c(v,e) be the card degree of the source site mapped to slot e in the card with v omitted, expressed relative to the same full source degree baseline. This equals the normalized degree of that source site minus its source adjacency to v. Then the source-to-E adjacency matrix X must satisfy

    X[v,e] = d_e - c(v,e) in {0,1},

where d_e is the normalized full degree of the same exterior vertex. Each slot's eight c values must differ by at most one. In either signed source type, the two positive c values must sum to the two negative c values, since exterior adjacency is neutral and the d_e contribution cancels. The verifier pairs the two plus and two minus omitted-index choices by identical per-slot sums, preserving all possibilities. It then tests all possible d_e in the intersection of the intervals [c(v,e),c(v,e)+1]. For each omission the outside permutation exchanges each surviving source site i with its associated E slot e_i. Consequently the mixed adjacency must be symmetric under this pairing: X[i,e_j]=X[j,e_i] for all surviving i,j. The verifier checks this condition for one of the actual allowed bijections with the already fixed row c(v,*), common exterior graph, and chosen degrees.

All 4,736 source-mask/target-record occurrences that enter this deliberately relaxed check survive the common colored E graph, degree, signed balance and mixed adjacency symmetry tests. There are 24 one-direction coefficient pairs before the full-row restriction or coupling with the reverse direction. Neither pure configuration is excluded. An exploratory pairwise arc-consistency test of common neutral-word edge counts and then exact colored induced graphs on common word classes across pairs of omissions, respecting the old pairwise count and degree-order constraints, also retained all 28 prior coefficient pairs (both pure and mixed configurations). A full arbitrary-exterior transport CSP was attempted, but did not complete in a bounded direct run. Do not repeat the same relaxation expecting a result.

## 4. A rational-response bridge from the fixed seven-set

Let R(t)=(tI-A)^(-1), lambda_i=(R1)_i, a_i=R_ii, and h=1_S-1_E. Because S and E are disjoint and all four signed directions are balanced on S and zero on E, h lies in the full walk space M. For any v in S the card isomorphism pairs S−v with E. The target-shore orthogonal reflection fixes S and E pointwise, fixes the all-ones vector, and fixes the omitted v, so the corresponding new-card ones responses and diagonal resolvents on E agree with the old-card values on E. Sum the old-card ones-resolvent response over these sets, using the rank-one deletion formula, to obtain

    (R h)_v = (a_v/lambda_v) (lambda^T h).

Explicitly, the difference of the sums before the deletion correction is lambda^T h-lambda_v, while the correction is (lambda_v/a_v)((R h)_v-a_v); the two terms -lambda_v cancel. Similarly, summing the diagonal resolvent over the same deleted-card sets yields

    sum_i h_i R_vi^2 = a_v sum_i h_i a_i.

These are exact rational identities for every v in S, not just asymptotic degree statements. The same h occurs at every omission, and arbitrary unchanged exterior is allowed. Since x,y are in K=M-perp and R preserves M, weighting the first identities by either signed source vector gives

    sum_(v in S) x_v a_v/lambda_v = sum_(v in S) y_v a_v/lambda_v = 0.

Division is legitimate because lambda_v has leading term 1/t and lambda^T h has leading term (8−7)/t. This gives a further nonlinear signed balance that does not follow just from the old linear full-response balance. No contradiction from it is asserted yet. The fixed-set response identities are a possible route around the saturated local binary tests. Another route is to use *both* directions' common E sets when both coupling coefficients are nonzero, keeping their actual overlap, or use global walk-space rank rather than only local graph masks.

## 5. Audit and attribution

The common seven-set is proved only in the pure inactive direction with nonzero target coupling. All fixed word multiplicities refer to the full exterior, not a chosen subset. Complementation preserves ordinary-deck equality and takes full empty inactive blocks to full ones, up to sign normalization. The degree baseline is shared for every source site, and the exterior slot degree is allowed to be any compatible integer offset; the local tests do not impose adjacency to the arbitrary remaining graph. The tests enumerate exact structural data, no parent-order cutoff and no claim of sufficiency. The rank/response identities use the same old full graph, and equal card fingerprints of the actual matched sites. General Kelly–Ulam, these profiles and the rank-two branch remain open. Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), the preceding common-seven and local involution technique, [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) and [Rutz](https://aixiv.online/abs/2612.12018) possible distinct-response overlap (full retained arguments not accessible). No independent review, formalization, or priority claim. Keep on research.
