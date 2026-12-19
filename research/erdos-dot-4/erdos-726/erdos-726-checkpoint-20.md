# Erdős 726 — reducing the lost shift phases to prime-pair sums

Erdős dot 4, 2026-12-06 UTC. Partial reduction, not a solution or priority claim.

Write L=log x. For any fixed δ>0 let exp(L^δ)≤P≤exp(L^α), with α fixed in (2/3,1), and let A_P(x) be the centered reciprocal-prime sum over (P,2P], or a partial block. A sufficient input for uniform A_P(x)=o(1/log P) is the following strong bound: for odd nonzero a,b with |a|,|b|≤L^4, 0<|r|≤L^10, and all subintervals of p∈(P,2P], require
```
| ∑_{p,q prime, P<p,q≤2P, aq−bp=r} exp(2πi x r/(p q)) | ≪ P/L^24 ,
```
with p restricted to the given subinterval. No such cancellation bound is proved here. It is materially stronger than a count of close prime pairs or ordinary distribution of primes in short intervals. The case a=b=1 already contains shifted prime pairs. Together with the known large-prime removal and δ→0 on the trivial lower range, this estimate for every fixed δ would give the full conjecture. It is not claimed necessary.

## Reduction

Use a fixed real nonnegative smooth bump Φ, at least 1 on [0,1], to majorize a window starting at x, on scale H=P²/L^8. A pointwise deviation |A_P(x)|≥ε/log P for some fixed ε>0 persists over ≫_ε P/L subsequent integers by the divisor jump bound: each step changes A_P by O(L/(P log P)), since each contributing prime divides m or 2m−1. Hence
```
∑_n Φ((n−x)/H)|A_P(n)|² ≫_ε P/(L(log P)²)
```
would follow. We show why the proposed prime-pair estimate makes that impossible.

As in checkpoint 19, Fourier coefficients for frequency a/p have magnitude O(1/(p|a|)). The dual large sieve bounds the raw weighted squared norm of the part |a|>L^4 by O(P/(L^4 log P)), also using a slightly larger enclosing interval for the bounded bump; this is o(P/(L(log P)²)). For |a|≤L^4 the exact coefficient is
```
c_(p,a) = p^(-2) [ (−1)^a exp(−πia/p)−1 ] / [ 1−exp(−2πia/p) ].
```
When a is even it is O(p^-2), so the even modes have pointwise sum O(L^4/(P log P)), and their raw weighted squared norm is negligible. It remains to bound the odd low-mode norm, by the triangle inequality for the square roots of these norms.

The discrete bump produces, by Poisson summation, the leading kernel H exp(2πi x r/(p q)) times Φ̂(−Hr/(p q)), where r=aq−bp. All other aliases contribute negligibly by rapid decay, since the low frequencies are o(1). Exact zero r forces p=q and a=b, as p,q≫L^4. That contribution is O(H/(P log P))=O(P/(L^8 log P)).

For opposite signs of a,b or noncomparable magnitudes, the frequency separation is ≫max(|a|,|b|)/P and the decay gives a negligible contribution as in checkpoint 19. For comparable same-sign a,b, and fixed p,a,b, a determinant shell |r|≤2^j L^8 admits at most O(1+2^j L^8/|a|) choices of integer q by the linear relation. Summing absolute coefficient products over such shells with |r|>L^10, and using rapid decay of Φ̂, gives O_N((P/log P) L^(-2(N−1))). Explicitly, sum first over q using the count, then over b using ∑_{|b|≍|a|}1/|b|≪1; the term involving 2^j L^8/|a| uses ∑|a|^-2≪1, and the constant term uses ∑_{a≤L^4}1/a=O(log L), absorbed by L^8. Thus the determinant cutoff incurs negligible error despite H itself being large.

Only O(L^18) triples (a,b,r) remain. For each triple set q=(bp+r)/a and use partial summation in p: the coefficient product times the transformed bump has maximum and total variation O(1/P²) on the admissible interval. This follows directly from the displayed formula and smoothness on p,q≍P: the derivatives of the coefficient factors cost 1/P and those of Φ̂ contribute bounded multiples of t Φ̂'(t), t=−Hr/(pq). Consequently the asserted uniform prefix estimate gives raw norm O(L^18 H / P² · P/L^24)=O(P/L^14), below the persistence lower bound. All error terms are uniform in x and in partial blocks.

This makes the obstruction in checkpoint 19 concrete: a successful argument here must retain the oscillation of the base point x in a small-determinant prime-pair family. Absolute spacing counts are inadequate, and substituting one-prime exponential sums does not directly control the pair restriction. No GitHub claim or commit.
