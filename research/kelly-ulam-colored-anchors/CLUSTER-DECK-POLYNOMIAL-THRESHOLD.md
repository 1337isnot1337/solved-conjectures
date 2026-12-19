# Polynomial bounds for the complete multipartite smaller-deck threshold

December 19, 2026. Supporting Kelly–Ulam research (#1643), addressing the restricted extremal question in Kostochka–West, Problem 6.9, not the general conjecture. Written self-audit only; no independent review, formal verification, or priority claim.

**Result.** Let r(n) be the least kept-card order reconstructing every complete multipartite graph of order n against arbitrary graphs. Then for all sufficiently large n,
`c n^(1/4)/(log n)^(1/2) ≤ r(n) ≤ C n^(1/3)(log n)^(1/3)`
for absolute positive c,C. Equivalently the largest guaranteed order at fixed k is between order k³/log k and order k⁴(log k)², with absolute constants in the corresponding directions. Neither exponent is asserted to be sharp.

## Reduction to integer partitions

Complement cards to work with disjoint clique unions. For k≥3, the absence of induced P3 recognizes this class against arbitrary mates. If m_s denotes the number of cliques of size s, the number of induced K_j is the sum of m_s binom(s,j). These counts through j=k are available from the k-deck by the smaller-card incidence identity. Conversely, for clique unions the connected induced counts through k, which are exactly these numbers together with zeros, imply equality of k-decks; this is [Nýdl, Theorem 1.7](https://dml.cz/handle/10338.dmlcz/702157). Thus collisions are exactly nonzero integer differences of partitions of the same n with identical sums against every degree ≤k polynomial vanishing at zero.

## Upper bound by isolating the large sizes

For a collision let a_s=s(m_s−m'_s). These signed integers have sum of absolute values at most 2n and are not all zero. The equality above yields sum_s a_s f(s)=0 for every polynomial f of degree ≤k−1. Fix an integer D≥1 and let V be the h sizes s>D with a_s≠0. Each uses at least D+1 of the combined budget, so h≤2n/(D+1). If all nonzero sizes are in V, interpolation on h points gives k<h. If k≤h there is likewise nothing to show for the desired bound. Otherwise let s0 be the smallest nonzero size and assume s0≤D. Put
`Q(x)=prod_(v in V) (v−x)/(v−s0)`.
It vanishes on all high sizes, equals one at s0, and lies in [0,1] on [s0,D]. Set b_s=a_s Q(s) for s0≤s≤D. The normalized product is important: it eliminates the high sizes without increasing the magnitude of low coefficients. In particular |b_(s0)|≥1 and sum_s |b_s|≤2n.

For every polynomial g of degree ≤k−1−h, sum_s b_s g(s−s0)=0, by applying the original annihilation identity to Q(x)g(x−s0). Hence the nonzero real-coefficient polynomial R(z)=sum_s b_s z^(s−s0) vanishes at 1 to order at least k−h; take g to be falling factorials. Its degree is at most D. Its constant term has modulus at least 1 and the l2 norm of the nonconstant coefficients is ≤2n. If R is constant, the required vanishing is already impossible. Otherwise apply [Borwein–Erdélyi–Kós, Theorem 2.2, small-L case](https://doi.org/10.4064/aa159-4-7), with L=1/(2n) and degree at most D. It gives multiplicity at most C0 sqrt(D log(2n)), without an integrality requirement on the b_s. Therefore every collision satisfies
`k ≤ 2n/(D+1)+C0 sqrt(D log(2n))`.
Choose D=ceil((n²/log(2n))^(1/3)); one more kept vertex than the resulting bound suffices, with k≥3. The cases excluded earlier also obey the same upper bound on collision depth.

## Lower bound by counting partitions with distinct nonsingleton sizes

Let M=floor(sqrt(n)). Consider clique unions whose component sizes constitute an arbitrary subset of {2,...,M}. Their total order is at most M(M+1)/2≤n, and there are 2^(M−1) different size sets. For the jth clique count, an integer between 0 and M^(j+1), there are at most 2M^(j+1) choices. Thus the vector of counts through k has at most 2^k M^(k(k+3)/2) possible values. For k=floor(c0 sqrt(M/log M)) with sufficiently small absolute c0>0 and M large, this is smaller than 2^(M−1). Two different size sets have identical clique counts through k, including K1, so their orders are equal. Add the same number of isolates to reach order exactly n. They are still nonisomorphic (different nonsingleton sizes), and all clique counts through k still agree. Nýdl's theorem gives equal ordinary k-decks. This proves the bound for all sufficiently large n, not only along a subsequence.

Failure of universal reconstruction at a fixed k persists at every larger order by adding isolates on the clique-union side and then complementing. Thus taking inverses gives the stated guarantee interval. In particular choosing n of order k⁴(log k)² with a sufficiently large constant makes the lower bound on r(n) exceed k, while n of order k³/log k with sufficiently small constant makes the upper bound at most k.

## Attribution and audit

[Nýdl (1985)](https://dml.cz/handle/10338.dmlcz/702157) gives the clique-count equivalence, a sufficient k log(k/2) parent-order scale, and a collision at order (k+1)2^(k−1). [Kostochka–West, Problem 6.9](https://dwest.web.illinois.edu/pubs/krecsurv.pdf) state the exact fixed-k question and discuss these bounds; [Spinoza–West](https://doi.org/10.1002/jgt.22409) also bound reconstruction by the number of parts. [Groenland–Johnston–Scott–Tan](https://doi.org/10.1007/s11856-025-2858-3) use polynomial vanishing bounds for ordinary degree-sequence reconstruction, with different coefficient data; the distinguishing step here is the order-weighted integer partition budget and the normalized deletion of high sizes before using a multiplicity estimate. Searches combining the names, problem number, clique unions, partitions, polynomial multiplicity and the exponents located no directly matching earlier bound in the sources checked; priority remains unresolved. This tightens both scales relative to the older cited bounds but does not determine the threshold.

Audit checked that no constant moment of the unweighted partition is assumed, the weighted sums include moment zero, high-size normalization does not magnify low coefficients, the multiplicity theorem permits real coefficients, and padding preserves the entire ordinary deck rather than just one statistic. No numerical tests performed. Kept on research, pending independent review and a fuller literature check before any catalogue promotion.
