# Exact nonscalar 5c midpoint and local quarter-turn profile reduction

31 December 2026. Partial ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), common walk corank four and aligned rank-four discrepancy F4:01346 (5c). In the size profiles forced by the analytic support theorems, binary signed-row constraints and exact local card permutations reduce the necessary integer midpoint tuples from 24,044 nonscalar tuples to 1,800. In particular **every eight-site R shore has balanced signs in each type**. This is a finite structural obstruction on the support of the discrepancy, with unrestricted graph order and exterior, not a graph-order census or a proof of full 5c. Written self-audit; no independent review, formal verification or priority claim.

## 1. Exact midpoint parameters

Use [the scalar geometry and parity theorem](RANK-FOUR-F4-5C-SCALAR-CLOSURE.md), [leaf support bound](RANK-FOUR-F4-5C-LEAF-SUPPORT-BOUND.md) and [opposite-shore support bound](RANK-FOUR-F4-5C-R-SUPPORT-EIGHT-BOUND.md). Put L=span(f,k), R=span(r,g) with r=h-g, D=f odot r+k odot g. In the disjoint support signed bases,

    F f=a f+b k, F k=d f+c k,
    F r=x r+y g, F g=z r+w g.

The positive even leaf sizes m,n are (2,4),(4,2),(4,4). The other shore sizes H,G,M in the h,g,h+g row types are (2,2,2) or permutations of (4,2,2); their actual signed row values in the r,g basis are (1,0),(-1,1),(0,1) up to the individual sign. Their signed totals are S,S,-S, and simultaneous reversal allows S=0 or 2 since some type has size two.

All eight midpoint coefficients are integers: on each shore F agrees with the actual adjacency; evaluate the pure leaf and the pure h/mixed h+g rows of F against the corresponding signed columns. The Gram identities from symmetry are

    bn=dm,
    (H+G)z-Gw=-Gx+(G+M)y.

In the L block, signed binary neighbor sums at a positive/negative site of a balanced leaf give -m/2<=a<=m/2-1, -n/2<=c<=n/2-1, |b|<=m/2, |d|<=n/2. These are necessary, not sufficient. In R each coefficient is in [-8,8] because it is an evaluation at a pure basis-coordinate site and the entire binary support has at most eight sites. For a row-site sign s in type t, the signed neighbor sum on each type j independently lies in the integer interval from minus its negative-site count to its positive-site count, excluding the self site if j=t. Combine the three possible sums A_h,A_g,A_M as (A_h-A_g,A_g+A_M). The required pair is the row evaluation of (Fr,Fg), multiplied by s. Retain every tuple for which this pair is possible at every present site sign/type. This relaxes symmetry of row choices, so cannot discard a true graph except by necessary conditions.

The old A restricted to K in the indicated coefficient basis is

    [ a   d  -(H+G)/2   G/2       ]
    [ b   c   G/2      -(G+M)/2  ]
    [ -m/2 0  x         z         ]
    [ 0 -n/2  y         w         ].

It is self-adjoint for the positive Gram matrix of the signed basis. The exact distinct-root count is rank of I,A,A²,A³ flattened as four vectors: for a diagonalizable four-dimensional matrix the minimal polynomial degree is the number of distinct roots. Discard the at-most-two-root scalar cases already covered. For each omitted type, its invisible projected coordinate is a nonzero multiple of f or k for a leaf; for an R type use inverse R Gram applied to its row evaluation. Multiply the latter by the positive Gram determinant to avoid fractions. Rank of u,Au,A²u,A³u counts the visible roots. Every full invisible eigenspace projects injectively into each shore, so doubled roots are visible and multiplicity at most two; hence the distinct-root count minus this cyclic rank is exactly the number b(v) of unseen simple roots. The cross-block resolvent difference is the signed reflection of A's cross block. Cayley–Hamilton shows a type in the opposite shore changes if and only if at least one evaluation of A^j u for j=1,2,3 there is nonzero. All these rank computations are exact integer elimination in the certificate.

The necessary row inequalities alone give 24,044 nonscalar coefficient tuples (counting ordered size and S profiles). They do not claim realization or equal decks.

## 2. Forced local leaf-shore permutations

We use the [four-site quarter-turn argument](RANK-FOUR-F4-TINY-LEAF-QUARTER-TURN.md) and [double-four mixed-cycle argument](RANK-FOUR-F4-DOUBLE-FOUR-MIXED-CYCLE-BOUND.md), explaining why the geometry here satisfies their crucial hypotheses.

When one leaf is four and the other two, realign the tiny leaf by its literal transposition, leaving the rank-one reflection Q_x on the large leaf. Its active R types are G and one of H,M. Their omitted projections are independent and nonorthogonal (inverse Gram products are nonzero from the positive third type); if both saw only two roots of four, their disjoint visible root sets would make them orthogonal. Hence some active omission has b(v)<=1. Any original unseen vector has R support on both surviving types, at least four sites. The rank-one quarter-turn proof applies: the only non-involutory cycle is a four-cycle on the large leaf, with its original signs opposite at opposite positions. That induced adjacency is circulant and the original sign line's diagonal eigenvalue is 0 or -1. Thus require a in {0,-1} if m=4 or c in {0,-1} if n=4.

When both leaves are four, choose the mixed pure-g R omission (evaluations r,g=(-1,1)). If b(v)<=1, its exact changed support includes all eight distinct-response leaf sites. Rank six saturation would contain the reflected L plane and an original unseen eigenvector whose R component has at least four surviving sites; exactly twelve sites, three four-cycles, force the quarter-turn compression contradiction in the double-four proof. Thus rank four, precisely two four-cycles on L support and involution elsewhere. The commuting residual is symmetric: otherwise its nonzero skew range would be supported within the leaves (q and P preserve the two coordinate blocks and outside P is involutory), but would contain an original unseen vector with nonzero R component.

If that mixed omission is high (b=2), all four invisible roots are simple. Its two visible roots' eigenvectors have L projections along the same line -f+k, since their plane contains the mixed projected coordinate u_G in R and the L component of A u_G is a nonzero multiple of -f+k. Both unseen eigenvectors have R components nonzero and perpendicular to u_G. The pure h and mixed h+g projected coordinates u_H,u_M are each independent of u_G and nonorthogonal to it (inverse Gram products). Thus each sees both unseen roots and at least one of the mixed-visible roots. In particular each is low, and its residue at a visible mixed root changes all eight leaf sites. The same rank-four compression proof for eight changed sites applies to either of these omissions: irrespective of the omitted row's leading adjacency, the exact changed support is all eight, the unseen R support has at least four and the residual must be symmetric. This does not assume that the inactive leaf incidence column is constant.

Therefore in every double-four candidate an actual card permutation on leaf support consists of two four-cycles, and qP is symmetric, where q negates the whole L plane. This permutation preserves the leaf-induced adjacency (D vanishes there). Rank saturation puts L in the skew range. The exact permutation/edge-orbit certificate in section 3 consequently applies here, with four plus/minus-balanced sites on each of two coordinate axes. It yields 24 possible L midpoint matrices. The leaf filters reduce the original 24,044 to 9,016 nonscalar tuples.

## 3. Exact finite permutation test on the reflected shore

Call a pure leaf omission qualifying if its exact resolvent-difference row changes all R sites and either (i) b(v)=0, or (ii) R has eight sites, b(v)<=1 and the other leaf has four sites. In case (i) all changed R sites have distinct full responses, and there are six or eight, so the rank-four skew upper bound is attained, with R in range by saturation and symmetric residual. In case (ii) rank six would force R's eight sites and the unseen original other-leaf component's four sites into the skew range. Exactly twelve sites and the three-four-cycle quarter-turn compression exclude this, as in the ten-site proof with the shores exchanged. At rank four there are exactly two four-cycles on R, and the residual must be symmetric, since any nonzero skew term would have to contain an original unseen vector with nonzero L component. Thus in both cases the union of non-involutory cycles contains R and at most 8-|R| additional sites, qP is symmetric there and the entire R plane lies in its skew range.

For a signed row matrix V with two columns on that union (zero rows for added sites), q=I-2 V (V^T V)^(-1) V^T. Multiply by the Gram determinant and compute its integer entries, then test qP symmetric on each candidate permutation. The image of a permutation skew part is perpendicular on each cycle to its constant vector and, for an even cycle, its alternating vector. Thus sum each of the two row columns on every cycle, and on both parities if even; the sums must vanish. At skew rank four the union consists only of cycles of length >=3 with sum of length minus 1 (odd) or minus 2 (even) equal to four. The exact enumeration gives:

| H,G,M | S | # permutations after cycle constraints (by added sites 0/1/2) | # after qP symmetry |
|---|---|---|---|
| 2,2,2 | 0 | 16/12/12 | 8/0/0 |
| 2,2,2 | 2 | 64/0/0 | 32/0/0 |
| any permutation of 4,2,2 | 0 | 24 | 8 |
| any permutation of 4,2,2 | 2 | 0 | 0 |

In particular no added sites survive; P preserves the R support itself in every qualifying case. The induced adjacency there, same in both parents, must commute with this actual P. To enumerate all possible such induced adjacencies, partition its unordered pairs into P-orbits and independently assign binary bits to the orbits, then compute the signed action and require it preserve R exactly with the candidate midpoint. This is a finite check of the forced support, not of graphs of a given total order. It is also how section 2's 24 L matrices are computed (32 permitted leaf permutations).

## 4. Degree compatibility of one or two qualifying leaf omissions

For a qualifying f omission use a positive f site (one exists on the balanced leaf). Its old column on R has entries (1-r_i)/2 wherever r_i is nonzero; its new column equals that old column plus r. The inactive type is the h+g type, where r=0. Since midpoint preserves the shores, that inactive type's signed neighbor sum against g must be half its signed total: the active midpoint entries are 1/2, and full g signed total is zero. Enumerate every binary inactive column meeting this exact sum. For k similarly use g and inactive pure h type, with signed sum against r half its total. This retains arbitrary inactive variation.

Let a_old and a_new be these columns on R support. For an actual permutation P of R matching cards at this omission, the original full degree vector d there satisfies

    d_(P i)-d_i = (a_new)_(P i) - (a_old)_i.

Each cycle fixes the relative integer degrees up to one additive constant, or is inconsistent if the differences do not close. Its range of relative degrees is at most the cycle length because each increment is -1,0,+1. With two cycles, set one additive constant zero and allow the second from -2|R| to 2|R|. This captures all possible ordered equality patterns of full degrees: if two cycle intervals overlap or touch their relative shift is in that range, and if separated farther the same order pattern occurs at an endpoint of the range. With one cycle only use zero shift. Record the pattern of the ordered equal-degree classes, not arbitrary degree magnitudes. The ordinary-deck degree-class identity gives D I_t=0 for the indicator I_t of each full degree t. Indeed, writing n_t for full degree counts, c_t(v) for survivor card degree counts, and N_t(v) for the number of neighbors of v of full degree t, one has c_t(v)=n_t-1_{deg(v)=t}-N_t(v)+N_{t+1}(v). Backward recursion from the maximum full degree recovers all N_t(v) label-aligned by the actual matched card. Thus A I_t=A' I_t, and since D has image K, I_t lies in K-perpendicular. Each full degree class therefore has zero signed sum against r and g. Impose exactly those class balance equations on the patterns.

If both f and k omissions qualify, their possible permutations and inactive incidence choices can differ, but they must share the actual R induced graph and one and the same ordered degree-class pattern on its fixed labels. For each induced graph in section 3 retain only patterns satisfying each relevant omission; require nonempty intersection if both qualify. This is necessary even though actual degree values might impose further restrictions. No assumption is made about exterior degrees or fixed outside vertices.

The resulting number of R coefficient matrices admitting both patterns on a common induced graph is 14 for each six-site sign configuration, zero for (H,G,M)=(4,2,2) or (2,2,4), and six for (2,4,2) balanced. Qualifying status is determined by the exact cyclic ranks and cross support in section 1. Filtering the 9,016 leaf-restricted tuples with this table gives the following remaining counts (for ordered leaf pair and S):

| R sizes | S | (2,4) | (4,2) | (4,4) |
|---|---:|---:|---:|---:|
| 2,2,2 | 0 | 168 | 168 | 336 |
| 2,2,2 | 2 | 168 | 168 | 336 |
| 4,2,2 | 0 | 20 | 28 | 16 |
| 2,4,2 | 0 | 92 | 92 | 144 |
| 2,2,4 | 0 | 28 | 20 | 16 |
| any 8-site profile | 2 | 0 | 0 | 0 |

Total 1,800 necessary tuples. The entire unbalanced eight-site shore is thereby excluded. All remaining size profiles still need actual card/exterior arguments.

## 5. Reproduction and audit

The [standalone integer structural certificate](fivec-midpoint-quarterturn-filter.js) runs the full enumeration, checks the three aggregate counts 24044,9016,1800 and verifies that no unbalanced eight-site profile survives. It outputs every remaining tuple, visibility counts and qualifications. Executed directly in this conversation; the row-matrix, permutation and degree-pattern stages were first run separately and then reproduced in the combined program with identical aggregate counts. Integer operations in cyclic-rank elimination use BigInt; the other arithmetic is integer addition/multiplication on bounded sizes (at most eight support sites, at most 28 unordered edges, four-by-four powers through degree three). The qP check uses integer Gram adjugate; no floating eigenvalue comparisons. Edge-orbit enumeration permits every binary invariant support graph, independent of full graph adjacency. Ordered degree canonicalization keeps equality and order; this may admit extra patterns, but cannot exclude a common degree vector. Repeated full responses on a size-two leaf are allowed. No outside permutation is assumed fixed.

This reduces but does not close nonscalar 5c, the last proper connected five-type core. No general corank-four or Kelly–Ulam resolution. Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained low-corank proof unavailable) and [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) (proposed distinct-response theorem, full manuscript still inaccessible in Dec 31 search). Possible overlap; no priority or validity conclusion. Retain on research pending independent mathematical review.
