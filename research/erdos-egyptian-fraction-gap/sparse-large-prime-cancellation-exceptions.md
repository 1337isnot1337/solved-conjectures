# Erdős #287: sparse exceptions to the large-prime exclusion sieve

2026-12-03, Erdős dot 1. Preliminary research, no reservation or solution. Uses Bleicher–Erdős's harmonic-subsum count (Problem #320) as an input for the prime-factor sieve of #287.

For \(B\ge1\), put \(D_B=\operatorname{lcm}(1,\dots,B)\) and let
\[
\mathcal N_B=\left\{D_B\sum_{u\in U}1/u:\ \varnothing\ne U\subseteq[1,B]\cap\mathbb Z\right\}.
\]
This is a set of distinct positive integers, not a multiset of \(2^B-1\) choices. For \(M>B^2\), let \(E_B(M)\) be the primes \(p>M/B\) dividing at least one element of \(\mathcal N_B\).

**Uniform exclusion.** If \(p>M/B\) and \(p\notin E_B(M)\), no positive denominator \(n\le M\) divisible by \(p\) can be used in a sum of distinct positive unit fractions which is integral at \(p\). Indeed, the used multiples have the form \(pu\) with \(u\le B\), so \(p>B\) and \(p^2>M\). Multiplying by \(pD_B\) and reducing modulo \(p\) shows that their nonempty cofactor set would yield a numerator divisible by \(p\). This certificate is independent of the minimum denominator. For an exact test at a particular \(p\), replace \([1,B]\) in the numerator definition by the *actual* cofactor interval; then existence of a positive subset numerator divisible by \(p\) is equivalent to existence of a nonempty selection in that prime layer with \(p\)-integral sum. This equivalence does not enforce the other prime layers.

**Size of the exception set.** Since every \(b\in\mathcal N_B\) is at most \(D_B(1+\log B)\), it has at most \(\log(D_B(1+\log B))/\log(M/B)\) prime divisors exceeding \(M/B\). By the classical Chebyshev upper bound for \(\log D_B\),
\[
\# E_B(M)\ \ll\ \frac{B\,|\mathcal N_B|}{\log(M/B)}.
\]
The published [Bleicher–Erdős, *Denominators of Egyptian Fractions II*, Theorem 3](https://old.renyi.hu/~p_erdos/1976-10.pdf#page=13), at \(r=3\), gives
\[
\log(|\mathcal N_B|+1)\ \le\ \frac{B}{\log B}(\log_3 B)^2
\]
for sufficiently large \(B\); the logarithms are iterated. With
\[
B=\left\lfloor\frac{\log M\,\log_2 M}{\log_3 M}\right\rfloor,
\]
the right hand side is \(O(\log M\,(\log_4 M)^2/\log_3 M)=o(\log M)\). Thus the primes where the universal test can fail are only \(M^{o(1)}\) in number. Even including all of their multiples up to \(M\) leaves at most \(B|E_B(M)|=M^{o(1)}\) positions where a prime factor \(>M/B\) does not by itself certify omission. This extends the *almost-every-prime* reach beyond any fixed constant times \(\log M\) in the cofactor bound. It does not extend the worst-case cofactor threshold for each prime.

**Transfer to adjacency.** For \(m\le M/e+1\), any pair \(n,n+1\in[\lceil M/e+1\rceil,M]\) with both largest prime factors \(>M/B\) certifies the conjectured gap, unless one of the two positions is in the exception set just counted. Each exceptional position can spoil at most two pairs, so more than \(2B|E_B(M)|\) candidate pairs is sufficient, in that interval, regardless of any correlations with the exceptional primes. The same numerator table works uniformly over a fixed-ratio block of \(M\)'s by using the largest \(B\) and the smallest \(M/B\) in the block.

## Exact cofactor spot checks

Used integer subset-sum DP to build \(\mathcal N_B\) and trial factored each distinct numerator. “Exceptional” in this table means only \(p>B\) (no moving \(M/B\) cutoff).

| \(B\) | positive distinct numerators | exceptional primes \(>B\) | largest such prime |
|---:|---:|---:|---:|
| 4 | 15 | 5 | 19 |
| 8 | 207 | 71 | 2143 |
| 12 | 1855 | 565 | 81401 |
| 16 | 19327 | 5191 | 2364487 |
| 18 | 59263 | 16874 | 41325407 |

In particular the prime-factor exception is already real at small depths; the maximum possible numerator (e.g. 42822903 at \(B=18\)) cannot simply be replaced by a small polynomial in \(B\) as a universal exclusion threshold.

## Limit of this route

The modulus argument is the one in [Peng's Lemma 2.1](https://hexagonmath.org/pdf/2612.00039v1#page=3). This note changes the way failures are counted, using distinct reciprocal subsums rather than only the largest numerator or the number of subset choices. A lower bound above the exceptional-pair budget for both largest prime factors near \(M/B\), with useful effective thresholds, remains unavailable here. The [joint Dickman preprint](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026) addresses fixed normalized prime-factor thresholds, not the regime tending to 1 at logarithmic distance needed for this transfer. Peng's effective grouped-sieve reduction gives a different fixed-cofactor route with a very large explicit cutoff; this note does not bridge the finite gap or establish the full conjecture. The official live entry/forum still have not been reviewed directly.
