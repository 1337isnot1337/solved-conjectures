# The mixed inactive rectangles are excluded by rational diagonal reciprocity

31 December 2026. Restricted ordinary vertex-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), continuing [the all-four source-mask reduction](RANK-FOUR-TWO-RECTANGLES-SOURCE-MASK-FILTER.md). The third, mixed canonical inactive incidence configuration is impossible for every one of the 28 surviving full rational cross-row coefficient profiles. Only the two pure configurations remain (complement-equivalent). This is not a full-rank-corank-four closure, a rank-two closure, or a resolution of the general conjecture.

## 1. A strict rational diagonal ratio lemma

For any real symmetric matrix A, let R(t)=(tI-A)^(-1), a_i=R_ii, lambda_i=(R1)_i and theta_i=a_i/lambda_i². The lambda_i are nonzero rational functions with leading term 1/t. If theta_i=theta_j as rational functions, then lambda_i=lambda_j.

Proof. By the orthogonal spectral decomposition, each a_i is a positive-weight sum of simple fractions 1/(t−mu) over distinct real eigenvalues mu (only the nonzero spectral weights are included). The weights sum to one. Each actual pole is simple and has positive residue. For real t away from poles its derivative is strictly negative, because it is the negative sum of the weights times (t−mu)^(-2). Every finite zero is real: for nonreal t the imaginary part of each fraction has the same nonzero sign opposite to Im(t). Every real zero is simple with negative derivative.

Now theta_i=theta_j implies a_i/a_j=(lambda_i/lambda_j)^2, a square of a real rational function. At any finite point where the two diagonal resolvents have different zero/pole order, the difference must be even. Since each order is −1,0 or 1, the only possible nonzero even difference is ±2, a zero of one and pole of the other. Near that real point the ratio has leading coefficient of negative sign (negative derivative at the zero and positive residue at the pole), so is negative on sufficiently near real punctured intervals. This contradicts being a real square. Therefore all finite zeros and poles of a_i and a_j have exactly the same orders. Their quotient is constant; leading asymptotics give one. Then lambda_i²=lambda_j² and the leading term 1/t fixes the sign. This proves the lemma, without graph order, degree distinctness, simple spectrum or irreducibility assumptions.

In the all-four rectangles, K is exactly the span of four disjoint balanced signed size-four lines. It contains no nonzero two-site difference e_i−e_j, including for arbitrary exterior sites. Equality of full lambda_i and lambda_j would make that difference orthogonal to every A^k1, hence in K, impossible. Therefore **all theta_i are distinct as rational functions**.

## 2. Reciprocal unchanged pairs are impossible

For a source omission v the target-shore reflection fixes the source coordinates, the exterior coordinates, e_v and 1. Hence the new-card and old-card paired ones/diagonal resolvent fingerprint of every unchanged source site agree pointwise. If the actual exterior involution pairs two source survivors i,j, their old-card paired fingerprints are equal. The ordinary rank-one deletion identities then give

    R_vi − R_vj = (a_v/lambda_v)(lambda_i−lambda_j),
    R_vi + R_vj = lambda_v D_ij,   D_ij=(a_i−a_j)/(lambda_i−lambda_j).

The second equation follows by subtracting the old-card diagonal entries and using the first equation; the full response difference is nonzero. These equations compare the same old full graph at all omissions.

Suppose four distinct source sites p,q,i,j have the reciprocal pattern:
- at each omission p,q the actual survivor involution exchanges i,j;
- at each omission i,j it exchanges p,q.

Subtract the sum equations at p,q and use the reverse difference equations at i,j. Symmetry of R gives

    (lambda_p−lambda_q)D_ij
      = R_pi + R_pj − R_qi − R_qj
      = (lambda_p−lambda_q)(a_i/lambda_i+a_j/lambda_j).

Division by the distinct-response difference and substitution of D_ij yield a_i/lambda_i²=a_j/lambda_j². This contradicts section 1. Thus no reciprocal unchanged pair pattern exists, even when all four full degrees agree. This is stronger than comparing only the leading full-degree coefficient of theta, and does not require any knowledge of the exterior degrees.

## 3. Exact mixed incidence closure

By [the source-mask filter](RANK-FOUR-TWO-RECTANGLES-SOURCE-MASK-FILTER.md) the only non-pure incidence representative, in the fixed source/target order (+,+,-,-,+,+,-,-), has the symmetric forward and reverse column word list

    172,92,163,83,202,197,58,53.

All eight words are distinct and nonneutral. Every active omission qualifies for the [two four-cycle motion theorem](RANK-FOUR-UNBALANCED-C4-ALLFOUR-CLOSURE.md) with a symmetric opposite-shore residual B_R and actual exterior involution. For an omitted source index v, if the B_R word action maps a surviving source word to a nonneutral word, its actual image must be the unique surviving source vertex with that word. True exterior sites have neutral words, and the opposite-shore sites are occupied by the two four-cycles. Thus each allowed action determines a unique partial involution p_v on source sites whose images are nonneutral. It does not determine identities of neutral images, which are not used. A fixed point of p_v is permitted but does not create a reciprocal pattern.

[Exact verifier](two-rectangles-mixed-reciprocity.js) uses the prior pinned paired-column routines. For each of the 1,336 invariant target induced masks, its complete permissible action set is known. Retain a common ordered full-degree partition of the eight target sites across all eight actual source omissions, and require each selected action to satisfy its local degree recurrence and the exact column-count equalities/fixed counts. The latter enforce common nonnegative integer multiplicities for every neutral exterior word, with no upper bound on the exterior. Because the induced target mask affects these tests only through its permissible action set, and the chosen degree partition affects them only through the filtered action options, records with identical ordered lists of filtered options may be merged. There are 752 mask/order occurrences and 22 distinct records with nonempty options.

For every record, depth-first search selects one action at each actual omitted source index. Enforce simultaneous neutral-count feasibility by the existing exact union-find routine at each step. Separately test the unconstrained baseline, which passes all 22 records. In the new run prune any partial assignment containing an already determined reciprocal unchanged pair pattern from section 2. The predicate explicitly tests all four distinct indices in the assigned omissions and the unique nonneutral image maps. All eight omitted indices are considered, and no assumption about a common image set of neutral sites, actual source graph, or actual source degrees is made. With this necessary restriction the direct verifier visits 666 search nodes and rejects 802 partial choices; **zero of the 22 records survives**. The mixed inactive incidence configuration is therefore impossible in even this relaxed one-direction test. No statement about the two pure configurations follows from this search.

## 4. Scope, attribution and audit

The diagonal ratio lemma concerns real symmetric resolvents; positivity of spectral weights is essential, so a mere arbitrary rational diagonal would not suffice. It uses the same full lambda normalization on both vertices. The reciprocal identities use actual matched survivor isomorphisms on unchanged source sites, not an arbitrary projected local matching. Their pointwise old/new fingerprint equality comes from the target reflection fixing their coordinates and the omission. Because the mixed source words are all distinct, a nonneutral image identifies a unique actual source site, and the partial map is checked to be involutory. The verifier explicitly rejects absent or nonbinary images of surviving words; common count constraints include arbitrary neutral exterior multiplicities. The simpler one-direction test does not require an assumption about source mask compatibility or degree order on the source, so excluding it excludes all stronger two-way realizations. All arithmetic is exact on structurally bounded support. The pure zero/full cases, which have repeated incidence words rather than repeated full walk responses, remain open; their fixed seven-partner sets and response identities are documented separately. Rank-two ambiguity and general reconstruction remain unresolved.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), the earlier paired-card reciprocity and four-cycle reductions, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) earlier low-corank program. [Rutz](https://aixiv.online/abs/2612.12018) announces the all-distinct-walk-sequence regime, potentially overlapping this restricted branch; full manuscript inaccessible on the bounded source check. No validity or priority conclusion. The strict ratio lemma is an elementary spectral-measure argument; novelty is not claimed. Direct written self-audit and exact verifier only; independent review and formalization absent. Retain on research.
