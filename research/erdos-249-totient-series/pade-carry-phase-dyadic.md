# A carry-phase obstruction including dyadic denominators

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or irrationality claim.** The previous [sparse real phase argument](pade-real-sparse-pinning.md) used an odd prime dividing a putative denominator. Instead use the scaled Padé *numerator* modulo four. This gives one support obstruction for every rational candidate, including dyadic ones, and improves the sparse support scale to a constant times √(m/log m).

## Statement

Let B_i=∑_{t≤i}φ(t)2^(i−t). For a sufficiently small absolute κ>0, put

    s = ⌊κ√(m/log m)⌋,   X = ⌊2^(m/(32s))⌋,
    H = ⌊2^(m/4)⌋,       ε = 2^(−m/8).

For sufficiently large m, the fit

    || θ·A_i + B_i/4 || ≤ ε,     A_i=(φ(i+1)/2,...,φ(i+m)/2),     (1)

cannot hold for all but O(m) indices m≤i≤X with a real θ supported on ≤s coordinates modulo one. Here the implied constant in O(m) can be any fixed constant. If S=∑φ(t)2^(−t) is rational, the Fourier argument below forces exactly such a fit without any sparsity bound. Consequently rationality would require more than s coordinates in its carry phase, even when the denominator is a power of two.

## Why rationality forces the numerator phase

Use any integer vector D=(D_i) supported on [m,X] with |D_i|≤H and ∑D_i A_i=0. The columns are integral since all totients at their arguments are even. The [Padé estimate](direct-pade-and-short-kernels.md) gives integers

    U=∑ D_i2^i,   V=∑ D_i B_i,   |US−V|≤(X+1)H(X+m+2)2^(−m).

The expression for V follows by collecting the coefficients of the degree-X numerator polynomial at 1/2 after multiplying by 2^X. If S=a/b in lowest terms, the upper bound is eventually less than 1/b, forcing V=Ua/b. For m≥v₂(b)+2 the factor 2^m∣U implies 4∣V regardless of the odd part of b.

Repeat the [Fourier collision argument](pade-fourier-dual-obstruction.md) for differences of uniform vectors in {0,...,H}^[m,X] with phase exp(2πiV/4) in place of exp(2πirU/b). It is identically one on collisions under rationality. The same collision lower bound and geometric-sum bound then supply a θ with

    ∑_{i=m}^X log max{1,2(H+1)||θ·A_i+B_i/4||}
        ≤ (m/2)log(1+H(X+1)(X+m)).

The right side is O(m²) and each position failing (1) costs Ω(m), giving the claim. This is why the phase B_i/4 does not disappear late in the block as 2^i/b does for dyadic b.

## Pin the sparse coefficients at 2

Suppose a fit exists with support J of size k≤s. The construction for k≥1 is as follows. For each j∈J choose distinct primes q_l∈(m,m²] congruent to 1 mod 4 for l∈J excluding j. Demand that P=i+j is prime with

    P≡3 mod 4,   P≡j−l mod q_l.

For an extra prime R∈(m²,2m²], vary P over the R−1 nonzero residues modulo R. Each combined class is a unit. [Linnik's theorem](https://www.impan.pl/shop/en/publication/transaction/download/product/83078#page=1) gives distinct candidate primes ≤exp(C s log m) for an absolute C. All yield i≤X when κ is small, because s² log m≤κ² m. Discarding P≤2m and the O(m) failures still leaves a good row for each j. Its normalized totient vector restricted to J is the jth unit vector modulo two: φ(P)/2 is odd, and q_l−1 divides φ(i+l) at every other coordinate.

Collect the good rows into a k×k integer matrix M of odd determinant. At them solve Mβ=y exactly, with y equal to the chosen nearest integers minus B_i/4. Then β has common denominator dividing 4|det M|. Cramer's rule bounds each coordinate discrepancy from θ by k!(X+m)^(k−1)ε/|det M|, using real lifts on J. At every good row the rational fit with β differs from some integer by at most ε+k·k!(X+m)^k ε/|det M|. After multiplying by 4|det M| this tends to zero, since k log₂(X+m)≤m/32+O(k), log₂(k!)=o(m) and ε=2^(−m/8). The fit for β is therefore **exactly** integral on all good rows. In the zero-support case the fit for β=0 is already exactly integral on every good row, since the target is on the 1/4 grid.

## An incompatible prime carry row

Now use distinct primes q_j∈(m,m²] congruent to 1 mod 8 for every j∈J. Seek i itself prime, with i≡3 mod 4 and i≡−j mod q_j at all selected offsets. The same extra modulus R and Linnik count again give a good prime i∈[m,X]; the CRT argument works also when J is empty. At this index, φ(i+j)/2 is divisible by four for each j∈J, so β·A_i is 2-adically integral because the 2-part of its denominator divides four. But B_i≡2 mod 4: the last totient is i−1≡2 mod 4 and 2B_(i−1)≡0 mod 4 since B_(i−1) is even for i−1≥3. Thus B_i/4 has valuation −1 and cannot be cancelled by the integral 2-adic term. This contradicts exact integrality of the rational fit.

## Checks and limits

A sieve through 500,019 checked all 14,711 primes i∈[5,500000) congruent to 3 mod 4 whose normalized shifted totients at offsets {1,5,12} are divisible by four. Every one had B_i≡2 mod 4. This is a test of the final obstruction, not the existence proof at the parameters above.

[Plasma's integer interpolation notes](https://erdosproblems.ai/wiki/research/leads/totient_binary_series/integer_interpolation) also use the factor-of-two normalization to find prime-pivot rows and study carry numerators. Here the prime rows are plentiful enough to avoid all failed Fourier coordinates, and a separate prime carry row contradicts the pinned sparse fit. The argument provides no reason an arbitrary fit should be sparse (or close enough to sparse); it does not exclude any denominator unconditionally or settle irrationality.
