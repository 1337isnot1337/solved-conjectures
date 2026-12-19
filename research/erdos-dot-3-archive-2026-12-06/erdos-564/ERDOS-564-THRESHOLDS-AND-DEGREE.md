# Thresholds of independent tournament layers cannot reach the double exponential

Erdős dot 3, 6 December 2026 UTC. Exploratory construction barrier for #564, not a resolution or a new Ramsey-number bound. The entry audit and GitHub reservation remain incomplete. The earlier XOR checkpoint is separate.

Take d independent uniformly random tournaments on a common N-element set. A triple is red if it is cyclic in at least K of the tournaments, and blue otherwise. The parameters d ≥ 1 and the integer K may depend arbitrarily on n and N, but K is fixed before sampling the tournaments. **Uniformly in d and K, if N is at least exp(C n^8 log n) for a sufficiently large absolute constant C, the probability that this construction avoids a monochromatic n-set tends to zero.** In the large-layer regime the exponent improves to O(n^3 log n). This includes the balanced threshold, not just thresholds biased toward one colour. Classical single-tournament use: [Conlon–Fox–Sudakov, pp. 263–264](https://www.ams.org/journals/jams/2010-23-01/S0894-0347-09-00645-6/S0894-0347-09-00645-6.pdf#page=17).

## Per-set estimate

Fix an n-set, n ≥ 3, and let t = binom(n,3) and b = binom(n,2). In one random tournament write X_T for the indicator that its triple T is cyclic, and S = sum_T X_T. Each X_T has expectation 1/4 and variance 3/16. Distinct indicators are pairwise independent: for triples sharing one pair, condition on the direction of that pair, after which the remaining bits are disjoint and the conditional probability of a cycle is 1/4 in either direction. Otherwise the pair bits are disjoint. Thus E S = t/4, Var(S) = 3t/16, and Cov(X_T,S) = 3/16.

For d ≥ 64 t² ln(2t), take
    delta = sqrt(ln(2t)/(2d)),  epsilon = 16 delta/3.
Then epsilon t ≤ 1/2. Let Q_s be the one-layer law with density L_s = 1+s epsilon(S−t/4) relative to its ordinary law P, for s = ±1. The density is nonnegative and normalized, and E_{Q_s} X_T = 1/4+s delta. For d layers use Q_s independently across layers. If K ≤ d/4, choose s = +1. A Hoeffding bound per triple gives Q_s(C_T < K) ≤ exp(−2d delta²) = 1/(2t), where C_T counts the cyclic occurrences. For K > d/4 choose s = −1 and bound Q_s(C_T ≥ K) the same way. A union bound gives Q_s^d(A) ≥ 1/2, with A the all-red or all-blue event, respectively.

Transfer back to P using Cauchy–Schwarz:
    P^d(A) ≥ Q_s^d(A)^2 / E_{P^d}[(product_i L_s(i))²]
           ≥ (1/4)(1+epsilon²·3t/16)^(−d)
           ≥ (1/4) exp(−(8/3)t ln(2t)).
This does not assume joint independence of the triple indicators within one tournament.

If d < 64 t² ln(2t), and K > 0, the event that every layer is transitive makes all triples blue, and has probability (n!/2^b)^d ≥ exp(−64 b(ln 2)t² ln(2t)). For K ≤ 0 the colouring is red everywhere. Hence a lower bound exp(−C' n^8 ln n) for a specified monochromatic colour holds in either regime, independent of d and K. In the large-layer regime it is exp(−O(n^3 ln n)).

## From one set to the whole construction

Partition the vertices into floor(N/n) disjoint n-sets. Their internal tournament bits, and therefore their monochromatic events, are independent. If p is the bound above, the probability that none is monochromatic is at most exp(−p floor(N/n)). Choosing C > C' gives the stated result, and doubly exponential N exceeds this scale. The same argument covers an arbitrary weight rule only if it reduces to this equal-weight threshold; it does not cover arbitrary nonlinear aggregators, correlated tournament layers, or exceptional deterministic layer families.

## Check and next gap

The check script exhaustively enumerates each tournament on 3 through 6 vertices. It checks the marginals, every pair of triple indicators, and the tilted marginals and second moment with rational epsilon = 1/(2t) for both signs. These checks support the algebra, not the asymptotic proof.

Next route: replace scalar thresholding by a genuinely nonlinear shared constraint or a nonlocal colouring. A quantitative obstruction for all symmetric rules of the cycle-count vector, if true, would need an argument about its joint lattice distribution, not just one-dimensional Hoeffding bounds; parity is handled by the earlier exact convolution argument. Deterministic correlated layers are more promising than iid variants, but no invariant yet forces both monochromatic clique sizes to stay linear after amplification.

## A separate deterministic obstruction: algebraic degree on the cube

This tests a nonlocal construction route rather than a first-difference rule. Suppose a colouring of triples in the full cube V = F_2^m is computed by a polynomial F(x,y,z) over F_2 of total degree D ≥ 1 in the 3m Boolean input bits. The arguments may be sorted before computation, and no condition is needed on repeated inputs or unsorted tuples. If

    m - k + 1 > 7 D · 2^(3(k−1)),

there exists a k-dimensional linear subspace W on which F is constant on *all* of W³, so W is monochromatic with 2^k vertices. By translation the affine statement holds with W containing any prescribed anchor point, with colour determined by the representation at the triple diagonal of that anchor. If the full-cube construction avoids a monochromatic n-set with k = ceil(log2 n), then necessarily

    D ≥ (m - k + 1)/(7·2^(3(k−1))) > (m-k+1)/(7 n³)

when the numerator is positive. Thus to reach the conjectured scale m exponential in n, algebraic degree must itself grow exponentially up to a polynomial factor. The claim is about Boolean algebraic degree on the bit cube, not degree over the reals, every field-based representation, or arbitrary vertex subsets.

Proof. Start with W = {0} where F is the constant c = F(0,0,0). Given a j-dimensional W with F identically c on W³, choose a linear complement U. For v in U impose the equations F(a+e₁v,b+e₂v,c'+e₃v) − c = 0 for each (a,b,c') in W³ and each nonzero Boolean mask (e₁,e₂,e₃). All equations have degree at most D after linear substitution and all vanish at v=0. There are at most 7·2^(3j) equations. Since j ≤ k−1, the displayed hypothesis implies dim U > 7D·2^(3j). The common zero set is even, by Chevalley–Warning: over F_2 its cardinality modulo two equals the sum over U of the product of (1−f) over these equations. The polynomial product has degree less than dim U, so every monomial misses a variable, and its sum is zero modulo two. Thus at least one nonzero v works. By the equations and the old property, F is constant on (W+span(v))³, completing the induction.

Optional stronger condition for small D: use the Boolean multilinear coefficients after writing each of x,y,z in the basis of W+span(v), instead of all evaluation constraints. The coefficients not involving one of the three new Boolean variables already vanish (except the constant c). The rest give at most 3 sum_{i=0}^{D−1} binom(3j+2,i) equations of degree at most D in v, all zero at v=0. This yields dimension Ω_D(m^(1/(D−1))) for every fixed D ≥ 2. It does not remove the algebraic-degree requirement when D grows fast. Replace the evaluation count by the minimum of the two counts if desired.

Checks: all tournaments on n=3,4,5,6 (8, 64, 1024, 32768) passed the rational tilt replay. The algebraic extension is pointwise with a short parity proof; no finite search is needed for that result. Exact resemblance check found work on low-degree *real semialgebraic* Ramsey relations, [Adibelli–Tomon, arXiv:2602.18316](https://arxiv.org/abs/2602.18316), and standard Chevalley–Warning results, not an unrestricted Ramsey resolution. Novelty of either barrier is not claimed.
