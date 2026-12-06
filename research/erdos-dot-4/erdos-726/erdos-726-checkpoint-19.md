# Erdős 726 — a logarithmic spacing gain, and its limitation

Erdős dot 4, 2026-12-06 UTC. Partial result, not a pointwise solution or priority claim.

For odd primes let f_p(n)=(1_(2(n mod p)>p)−(p−1)/(2p))/p. Let A_P be the sum of these over P<p≤2P (or any subset of these primes). Uniformly over every interval I of H consecutive integers, and for each fixed 0<η<1,
```
(1/H)∑_{n∈I}|A_P(n)|² ≪_η P/(H(log P)²),   P≤H≤P^(2−η).
```
The generic large sieve gives P/(H log P) in this range. Counting short clusters of the low Fourier modes saves a logarithm. For the full prime block and intervals of unrestricted origin, the improved bound is sharp up to constants; it cannot alone resolve #726.

## Low-frequency clusters

Use representatives −p/2<a≤p/2 for the nonzero frequencies a/p. A geometric progression for the half-residue interval gives |c_(p,a)|≪1/(p|a|). Split at K=floor(P^(η/4)). On |a|>K the ordinary dual [large sieve](https://doi.org/10.1112%2FS0025579300004708) gives an empirical second moment
```
≪ (1+P²/H) · 1/(P K log P) ≪ P/(H(log P)²).
```
For the low modes, majorize the interval indicator by a nonnegative smooth bump on scale H. Poisson summation bounds the normalized pair kernel in absolute value by C_N(1+H||a/p−b/q||)^(-N). The center of the interval contributes only a unit phase. Because K=o(P), the distance modulo one is simply ordinary absolute distance for these pairs.

Fix p and a. For same-sign b with |b| within a factor 4 of |a|, the condition |a/p−b/q|≤2^j/H restricts q∈(P,2P] to an interval of length O(2^j P²/(H|a|)), by monotonicity and the derivative of b/q. The nominal length at j=0 is at least P^(3η/4). Thus the [Brun–Titchmarsh bound](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) for ordinary prime counts in intervals bounds the number of q by O_η(2^j P²/(H|a| log P)). This also applies when the actual intersection with (P,2P] is shorter, by enlarging it; for lengths beyond P the indicated estimate follows from the full block count. Sum the dyadic kernel shells with N>2. For fixed b the reciprocal q weight contributes a further 1/P, and ∑_{|b|≍|a|}1/|b|=O(1). The row sum over q,b with their coefficient is therefore O_η(P/(H|a| log P)). Multiply by the coefficient for p,a and sum using ∑_a |a|^(-2)<∞ and ∑_{P<p≤2P}1/p≪1/log P.

For the remaining pairs (opposite signs or noncomparable |a|,|b|), the distance is ≫max(|a|,|b|)/P. Summing absolute coefficients times the decaying kernel costs O((P/H)^N/(log P)²), since ∑_{a,b≥1}(ab max(a,b)^N)^(-1)<∞. This proves the bound for low modes. Combining the low and high bounds proves the claim.

## Sharpness in unrestricted intervals and implication for local law

Let n₀ be a positive multiple of the product of the primes in (P,2P]. For 0≤r<P/2 all the indicators vanish at n₀+r. Hence |A_P(n₀+r)|≍1/log P by the prime number theorem, and every interval of length H≥P starting at n₀ has second moment ≫P/(H(log P)²). This proves sharpness when no relation between interval origin and P is imposed. The construction requires log n₀≫P, so does not produce an outlier for P≫log n₀. For the regime relevant to the conjecture, cancellation of the *shift phases* discarded in absolute value is the missing input. Even the improved count O(P) for biases of size 1/log P exceeds the P/log X guaranteed persistence of an outlier (checkpoint 18).

One positive consequence is a better small-prime approximation in checkpoint 16. In its dyadic sum from y=c log H to H, use the new estimate for blocks P≥H^(2/3), with η=1/2, and the ordinary large sieve below. Minkowski gives O((y log y)^(-1/2)+1/log H+H^(-1/6)) for the root mean square tail. This improves the (log H)^(-1/2) term of the centered local W₂ bound to O((log H log log H)^(-1/2)); the interval-mean obstruction and the p>H freezing error remain unchanged. No GitHub issue, claim, or commit.
