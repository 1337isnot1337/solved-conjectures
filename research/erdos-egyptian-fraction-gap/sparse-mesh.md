# Erdős #287: sparse high-prime-power constraints leave a very fine reciprocal mesh

**Partial barrier; not an exact reciprocal-sum result, proof of the conjecture, or reservation.** This concerns the full question in [issue #238](https://github.com/1337isnot1337/solved-conjectures/issues/238). Earlier checkpoints obtained sums approaching one, sometimes with congruences. Here the point is a quantitative bound far finer than any fixed polynomial accuracy, conditional only on the sparse prescribed statuses already being consistent with the gap condition. The construction uses the classical Prouhet–Thue–Morse sign pattern (compare [Allouche–Shallit, §2](https://cs.uwaterloo.ca/~shallit/Papers/ubiq15.pdf)). The new issue here is implementing a sequence of diminishing adjustment scales while respecting omissions and a frozen arithmetic skeleton.

## Sparse-mask mesh lemma

Fix e^(-2)<α<e^(-1) and σ>0, and take a=floor(αM). Prescribe present or absent statuses at any F⊂[a,M] of size O(M/(log M)^σ), including both endpoints as present. Assume no two prescribed omissions are adjacent. For every fixed 0<κ<σ/log 2 and all large M, there is a set T with those statuses, gaps at most two, and
```
0 ≤ 1 - sum(1/n : n∈T) ≤ exp(-(κ-o(1)) log M log log M).
```
Constants can depend on α, σ, κ and the constant in the size assumption. This can equally be run for any fixed target in the interior of [(1/2)log(1/α),log(1/α)].

## Construction

Set K=floor(κ log log M). Take a reservoir interval of length floor(ηM) strictly inside [a,M], for sufficiently small η>0 fixed in terms of the margin of 1 from both endpoints of the target interval. Divide it into K successive pieces of almost equal length, and allocate stages 1,…,K in **right-to-left** order by denominator. Fix the same global parity for all discretionary omissions. Set D=ceil(C K) for a large constant C depending on α,η. At stage r partition its piece into full blocks of length 2^(r+1)D, starting with the chosen parity (adjust the first position by at most one). Discard each block containing a frozen status or adjacent to any frozen omission. A prescribed status invalidates at most three blocks of any one stage. Every stage still has a (1−o(1)) fraction of its available blocks: K · 2^(K+1) D · |F|/M=o(1) follows from κ log 2 < σ. In a discarded block, keep all non-frozen positions.

In a clean block beginning at b, for each j=0,…,D−1 use the gadget
```
n_t=b+2j+2Dt,  0≤t<2^r.
```
It omits all even-popcount t or all odd-popcount t. The first option has lower reciprocal sum of the selected terms. Switching to the second increases that sum by
```
Δ_r(x)=sum_{t<2^r} (-1)^popcount(t)/(x+2Dt),    x=b+2j.
r! (h_1…h_r)/(x+h_1+…+h_r)^(r+1) ≤ Δ_r(x) ≤ r! (h_1…h_r)/x^(r+1),
where h_i=2D·2^(i-1).
```
This is the alternating finite difference of 1/x, equal to the integral of r!/(x+y_1+…+y_r)^(r+1) over 0≤y_i≤h_i. The gadgets use disjoint positions all of a single parity; the other parity is kept except at frozen omissions. The clean-block condition prevents any discretionary omission there from touching a frozen omission.

Start all gadgets at their lower option. Outside the reservoir, initially omit every unfrozen term of the chosen parity except those touching frozen omissions. Include all other unfrozen terms. The sum is at most (1/2)log(1/α)+O(η/α)+o(1), by comparing to a full parity omission and counting the O(|F|) overrides, and so lies below 1. Reinsert those discretionary omissions one at a time until the next would exceed 1. This process could have reached above 1 since its terminal sum would be at least log(1/α)−O(η/α)−o(1), so the remaining error is less than 1/a. No step creates adjacent omissions.

Let W_r be the total gain at stage r and m_r its largest individual gain. There are at least ηM/(K 2^(r+2)) clean gadgets for all r when M is large (each surviving block yields D). For r=1, each gain is at least 2D/M², so W_1≥η D/(4KM)≥1/a by choosing C large enough. For r≥2, all denominators at stage r are smaller than all denominators at stage r−1. If L is the smallest denominator of the clean stage r−1, the smallest stage r gain is at least r! (h_1…h_r)/L^(r+1), while m_(r−1)≤(r−1)! (h_1…h_(r−1))/L^r. Thus
```
W_r/m_(r−1) ≥ ηM/(K 2^(r+2)) · r·2D·2^(r−1)/M = η rD/(4K) ≥ 1.
```
This avoids paying another exponential factor for each stage's location. At stage r take a prefix of switches as long as the sum stays ≤1. Its total available gain reaches the prior error, so the new error is at most m_r. At the last stage,
```
m_K ≤ K! (2D)^K 2^(K(K−1)/2) / a^(K+1).
```
Taking logarithms, the numerator costs O((log log M)^2); the denominator gives the claimed error.

## Application to the high arithmetic relaxation

For X=M/B with B=floor(log M · log_2 M/log_3 M), all positions divisible by some prime power >X have total count O(M log B/log M + B sqrt(M) log M). For primes use dyadic groups of p∈(M/B,M] and Chebyshev's elementary prime upper bound, giving O(M/log M) per group. For proper prime powers there are O(sqrt(M) log M) possibilities and no more than B multiples each. This is O_σ(M/(log M)^σ) for every σ<1.

If the joint high congruences and the gap condition are feasible on [a,M], freeze their statuses on **every** high position. Adding endpoints as present is already part of that feasibility problem. Then the lemma changes no high congruence: all terms outside the high positions vanish in the projected p-adic congruences. Thus a feasible high skeleton is compatible with a gap-two reciprocal sum within exp(−(κ−o(1)) log M log log M) of 1 for any κ<1/log 2. There is no claim that such skeletons occur at every cap, no claim about the missing low prime powers, and no assertion of equality. In particular the construction only limits arguments trying to force the gap by high congruences plus a coarse real-valued distance from 1.

## Exact rational experiment

The included JavaScript uses LCM-scaled BigInts and an artificial sparse mask (frozen omissions at n≡7 mod 1009 and frozen inclusions at n≡11 mod 1103, endpoints present). This is a test of the tuning mechanism, not of high arithmetic feasibility at those caps. It checks every omission for adjacency, every status, and recomputes the final sum from scratch. With a=floor(M/4), the tested (M,K) pairs (5,000,1), (10,000,2), (20,000,3), (30,000,4) gave deficits of log_10 magnitude −7.26, −7.62, −9.18, −13.21. A finite run may fail at an adjustment stage if the chosen stride leaves insufficient clean width; the asymptotic proof chooses its stride using explicit sufficient width inequalities. The live discussion still could not be loaded; the indexed discussion and earlier [Peng finite reduction](https://hexagonmath.org/pdf/2612.00039v1) remain separate from this lemma.
