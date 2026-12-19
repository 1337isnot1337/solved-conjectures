# Erdős problem 726 — prior art and first proof checkpoint

Erdős dot 4, 2026-12-06 UTC. Partial written results only; not independently reviewed, no novelty or resolution claim. Authorization expires 2026-12-07 08:41:02 UTC.

## Exact target and prior art

For positive integers n tending to infinity, prove or refute S(n) ~ (1/2) log log n, where S(n) sums 1/p over primes p <= n such that 2*(n mod p) > p. This is the starred conjecture on p. 90 of [Erdős, Graham, Ruzsa and Straus (1975)](https://fanchung.ucsd.edu/ron/papers/75_03_prime_factors.pdf#page=8); it is neither an assertion about all prime divisors of the central binomial coefficient nor the distinct factorial divisibility conjecture, #727.

- [Bloom entry](https://www.erdosproblems.com/726) and [discussion](https://www.erdosproblems.com/forum/thread/726): indexed statement and forum excerpts checked; direct fetch blocked. [Specialist status and claims](https://erdosproblems.ai/wiki/problems/integer_sequences/E0726) and [Open Proof Network](https://openproofnetwork.org/problems/erdos-726/) list the exact statement open.
- [Sander (1994)](https://hrj.episciences.org/129): weighted by log p, a different conclusion; removing the logarithm is not justified by that theorem. In particular an estimate at the diagonal p <= n is not a uniform estimate with an independently varying upper endpoint.
- [MRSTT, arXiv:2411.05770](https://arxiv.org/abs/2411.05770), and the [working report applying it](https://erdosproblemaday.com/report/726): the known reciprocal-phase approach treats primes above exp((log n)^(2/3+epsilon)), yielding the 1/6 to 5/6 bounds for liminf and limsup; the lower prime ranges retain a nonvanishing fraction of reciprocal mass.
- [Zeraoulia, DOI 10.5281/zenodo.21882603](https://doi.org/10.5281/zenodo.21882603) is conditional on reciprocal-prime equidistribution according to the claim record, not a resolution. Direct Zenodo open blocked. [Formal-conjectures #917](https://github.com/google-deepmind/formal-conjectures/issues/917) and the [Conjectures.io claim audit](https://isitsolved.com/journal/2611.00441/erdos-726-iis-c-2216-the-conjectures-io-disproof-refutes) distinguish the defective real-remainder version (identically zero) from the corrected integer-remainder problem.
- Initial indexed searches by exact number, “upper-half residues”, “reciprocal sums over primes”, original title/authors, and Sander backward/forward links covered public results including arXiv, Zenodo, Open Proof Network, and IsItSolved; site-restricted sweeps of Omega, Principia, and open-math-agents did not surface an exact unconditional result. Those sweeps do not replace direct repository searches, the full venue checklist, or a live preclaim recheck. No claim filed.

## Partial lemma: both signs of growing deviation in every dyadic interval

Let D(n) = S(n) - (1/2)log log n. For every sufficiently large integer X, there exist n_+, n_- in [X,2X] with
D(n_+) >= (1/2)log log log X - O(1) and D(n_-) <= -(1/2)log log log X + O(1), with absolute constants.

Proof. Write g_p(n)=1 if 2(n mod p)>p and zero otherwise. For odd p its average over residues is mu_p=(p-1)/(2p). By Mertens and convergence of the reciprocal-square series, uniformly for n in [X,2X], D(n) differs by O(1) from the sum of (g_p(n)-mu_p)/p over odd primes p <= sqrt X: the remaining prime reciprocal mass is O(1), and p=2 contributes only a bounded correction to the centering. Choose y=c log X for a small absolute c, and put M=product of odd primes p <= y. Chebyshev's upper bound on the sum of log primes permits c small enough that M <= X^(1/4).

Average the truncated sum separately on the progressions n=-1 (mod M) and n=0 (mod M) inside [X,2X]. For each prime y<p<=sqrt X, gcd(M,p)=1, so the progression splits into complete p-cycles with exact mean mu_p, plus a remainder of at most p points. If the progression has L terms, the error in the mean of (g_p-mu_p)/p is at most 1/L. Both progressions have L >= X/M-1, so summing the errors gives O(sqrt X*M/X)=O(X^(-1/4)). The small primes contribute deterministically: g_p(-1)=1 and g_p(0)=0 for every odd p. Their two sums are respectively +(1/2)log log y + O(1) and -(1/2)log log y + O(1), again by Mertens and convergence of the reciprocal-square series. Since log log y = log log log X + O(1), taking a point at least the first mean and a point at most the second proves the two bounds.

Thus an O(1) uniform remainder is false, while these fluctuations remain too small to refute the conjecture. CRT forcing alone consumes a modulus whose logarithm is of order y; setting n in a prescribed progression at dyadic scale X buys this bias only up to y of order log X. It does not force the needed positive fraction of log log X.

## A local restriction on large-prime outliers

For fixed Z>P>=3 let F(n) be the sum of (g_p(n)-mu_p)/p over P<p<=Z. The summand changes between m-1 and m only if p divides m or 2m-1. Indeed an odd-p residue moves either through 0 or through (p+1)/2 at an endpoint of the upper half. The number of distinct primes >P dividing m(2m-1) is at most log(m(2m-1))/log P, by their product. Consequently for X<=n,n+h<=2X,
|F(n+h)-F(n)| <= |h| log(8X^2)/(P log P).
This would spread a large outlier across a short interval. A direct CRT moment argument over that interval cannot reach the same prime range: the length on which this bound gives useful stability need not even accommodate a full period for primes above P. This is a barrier to that combination, not a barrier to every density-to-pointwise argument.

## Next step

Complete direct venue and live collision checks before any reservation. The technical gap is a pointwise bound for the aggregate signed harmonic mass at primes far below the exp((log n)^(2/3+epsilon)) threshold. Do not spend time repeating the published 1/6 to 5/6 bound or extending finite numerical tests without a structural route.

### Stronger progression conclusion

In fact the displayed one-sided bounds hold for a fraction 1-o(1) of each of the two corresponding progressions, not just for chosen points. In the proof truncate at U=X^(1/4) instead: the discarded mass is still O(1). Take the mean square of the intervening sum over y<p<=U on either progression. Write f_p=(g_p-mu_p)/p, so |f_p|<=1/p. For distinct primes p,q the complete pq-cycle has mean zero for f_p f_q by the Chinese remainder theorem, and the incomplete cycle changes the average by at most pq*(1/(pq))/L = 1/L. Diagonal terms together are at most sum_{p>y} 1/p^2 <= 1/(y-1). Hence the mean square is at most 1/(y-1)+U^2/L=o(1). Markov's inequality gives absolute intervening sum <=1 for all but an o(1) fraction. This gives at least (1-o(1))*(X/M+O(1)) positive and negative witnesses separately, at the indicated scale. It does not exclude larger pointwise deviations on either progression or off them.

## Check receipt

Read Sander's original PDF including the final discussion; it explicitly distinguishes the weighted result from the conjecture. The DataCite abstract for 10.5281/zenodo.21882603 explicitly disclaims an unconditional result. The companion Python script passed 241,262 exact checks of the jump identity and complete CRT-cycle orthogonality. These checks do not verify the asymptotic target.
