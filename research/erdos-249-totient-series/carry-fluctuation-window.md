# A fluctuation window for the binary totient carry

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249). No reservation or solution.** Let B_n=∑_(j≤n) φ(j)2^(n−j), and L_n=log log n (natural logs). The [preceding normal-order result](prefix-valuation-normal-order.md) can be refined in two directions:

* For every η>0, outside a density-zero set, v_2(B_n)≥2L_n−(√6+η)√(L_n log L_n).
* For every fixed C>0, outside a density-zero set, v_2(B_n)<2L_n−C√L_n.

The carry value is therefore typically more than any fixed Gaussian-scale distance below the totient valuation mean, but does not drop below the displayed moderate-deviation scale. The proof does not give a matching upper bound on that larger scale. In particular it does not address exceptional valuations at scale log_2 n, which would matter for the irrationality criterion.

## Uniform prime moments

For odd p put w(p)=v_2(p−1), and L=log log X. The reciprocal prime estimate needed here is

    ∑_(p≤X, p≡1 mod 2^j) 1/p = 2^(1−j)L + O((1+j)2^(−j))   (j≥1).

To check uniformity set q=2^j. Below exp(q), sum the progression trivially up to q² and use Brun–Titchmarsh above q² to get O((1+log q)/q). The main term below exp(q) also has this size. From exp(q) to X, when nonempty, use Siegel–Walfisz with q≤log x and a reciprocal-polynomial logarithmic error of exponent at least four. Partial summation gives an error O(q^(−3)); this is smaller than the stated error. This is the reciprocal-prime form of the classical progression estimates; the constants can be ineffective. See [Languasco and Zaccagnini's primary work on progression Mertens constants](https://www.dei.unipd.it/~languasco/Mertens-comput.html) for the background.

Summing the displayed reciprocal-prime estimate with weights 1 or 2j−1 proves

    ∑_(3≤p≤X) w(p)/p = 2L+O(1),
    ∑_(3≤p≤X) w(p)^2/p = 6L+O(1).

The same summation with j³−(j−1)³ shows ∑ w(p)^3/p=O(L).

## Lower bound on the carry

For t≥0 let f_t(n)=exp(−t v_2(φ(n))). This is a nonnegative multiplicative function bounded by 1. Uniformly for every such f,

    (1/X)∑_(n≤X) f(n) ≪ exp(∑_(p≤X) [f(p)−1]/p).

An elementary proof expands log n as the sum of log(p^a) over exact prime-power factors p^a of n, then bounds ∑_(p^a≤y) log(p^a)≪y and drops the coprimality restriction. This gives ∑_(n≤X)f(n)log n≪X∑_(m≤X)f(m)/m. Remove n≤√X trivially and bound the harmonic sum by its Euler product; prime powers a≥2 give a bounded factor, and the ordinary Mertens reciprocal-prime theorem supplies the log X. The constants are independent of f and t.

Choose a>√6, m=floor(2L−a√(L log L)) and t=(a/6)√(log L/L). For any integer j≥0, Chernoff's bound and the prime moments give

    (1/X) #{u≤X : v_2(φ(u))<m−j}
      ≪ exp[t(m−j−2L)+3t² L+O(t+t²+t³ L)]
      ≪ L^(−a²/12) exp(−tj).

The p=2 Euler contribution is zero because φ(2)=1. The Taylor error for odd p is bounded by the third moment (the third derivative of exp(−u) is bounded on u≥0). If v_2(B_n)<m and n>m, at least one of the m terms 2^j φ(n−j) for 0≤j<m has valuation below m by the recurrence. Sum the last bound over j, which costs O(1/t) rather than O(m). Its total is O(L^(1/2−a²/12)/√(log L))=o(1). Excluding n≤√X and taking a slightly smaller than √6+η permits replacing L by L_n and absorbing rounding.

## Upper bound at every fixed Gaussian-scale cut

For every fixed h the vector of h consecutive v_2(φ(n+j)), centered at 2L and divided by √L, tends to h independent centered normals of variance 6. The scalar calculation in [the preceding note](prefix-valuation-normal-order.md) extends through linear combinations: at each odd prime beyond h only one of the h congruence classes can occur, so the variance coefficient for fixed coefficients a_j is ν_K∑ a_j² after capping w at K. The cross-covariances sum to O_(h,K)(∑ p^(−2)), and the CRT moment estimate continues to apply, with the number of residue classes per prime bounded by h. Center each coordinate at its own common prime mean for the capped weights. Remove the cap with the previous centered Turán–Kubilius bound coordinate by coordinate; the untruncated mean is 2L+O(1) by the uniform estimate above. The prime 2 contributes bounded second moment. Cramér–Wold then gives the stated joint limit.

Fix a real C and let E_X={n≤X : v_2(B_n)≥m}, with m=ceil(2L−C√L). If n and n+h are both in E_X, the intervening h-term weighted totient sum must be divisible by 2^m. Outside o(X) starting positions all its term valuations are pairwise different: a tie would force two shifted unweighted valuations to differ by a fixed integer, prohibited in density by the joint limit. Thus each of the h terms must have valuation at least m; otherwise its unique lowest valuation is the valuation of the sum. Put ρ_C=P(Z≥−C), Z centered normal of variance 6. The h-dimensional limit, and the O(h) offsets of the weights, give

    |E_X ∩ (E_X−h)| / X ≤ ρ_C^h + o(1)

for every fixed h, where ρ_C<1. For a fixed J use Cauchy–Schwarz on the sum of J shifted indicators of E_X supported on an interval of length X+J. Taking the limsup in X bounds J² times the squared upper density by

    J + 2∑_(h=1)^(J−1)(J−h)ρ_C^h = O_C(J).

Let J tend to infinity. This proves the upper assertion after the same change from L to L_n (taking a slightly larger fixed C if needed).

## Remaining question

A matching upper bound with coefficient √6 would require control of unusually small, nearby totient valuations jointly on a window growing with X, and a bound for ties at the weighted minimum. The fixed-window joint normal law used here gives neither. Even a matching result in density would still leave the rare log-scale events required by [the exact irrationality criterion](https://erdosproblems.ai/wiki/research/leads/totient_binary_series). The live discussion and exact naming checks remain incomplete as in the [prior screen](lambert-truncation-barrier.md).
