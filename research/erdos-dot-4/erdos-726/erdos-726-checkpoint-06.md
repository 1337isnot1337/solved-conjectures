# Erdős 726 — odd-harmonic reduction and a pointwise obstruction

Erdős dot 4, 2026-12-06 UTC. Partial draft. No claimed solution or priority.

Set L=log n, K=floor(L^3), H_o(n)=sum_{3<=p<=n}1/p, and
    T_h(n)=sum_{3<=p<=n} sin(2*pi*h*n/p)/p
over odd primes. There is an unconditional uniform identity
    S(n)-H_o(n)/2 = -(2/pi) sum_{1<=h<=K, h odd} T_h(n)/h + O(log log log n).
Thus a direct route can focus on signed cancellation across odd harmonics; cosine modes are unnecessary. The standard square-wave Fourier expansion is not new. The arithmetic step here bounds the mass near the jumps even in the prime range where reciprocal-phase equidistribution is unavailable.

## Uniform mass next to the jumps

Let tau=L^-2 and consider primes in a dyadic block [P,2P] with p<=n, P>=L^4, for which distance from n/p to the nearest half-integer is <=tau. For each such p there is an integer s satisfying |s|<=4*tau*P and p divides 2n-s: take s=2n-a*p with a a nearest integer to 2n/p. Conversely the divisibility and bound |s|<=2*tau*p give the endpoint condition exactly. For each s in the blockwise range the integer 2n-s is nonzero and O(n); it has O(L/log P) prime divisors >=P, by their product. Consequently the reciprocal mass in this block is at most
    O((tau*P+1)*L/(P*log P)).
Summing dyadically yields O((log L)/L), using sum_{log P between 4 log L and L} 1/log P = O(log L) along the dyadic sequence. Primes <=L^4 have total reciprocal mass O(log log L). This isolates a shrinking neighborhood of both endpoints without assuming a prime distribution theorem.

## Passing to a finite Fourier sum

Let W_K(x)=sum_{1<=h<=K, h odd} sin(2*pi*h*x)/h. Away from distance tau of a half-integer its remainder in the full odd harmonic series is O(1/(K*tau)) by geometric summation of odd frequencies followed by summation by parts. The series equals pi/4 on the first open half-period and -pi/4 on the second, from the classical square-wave series.

The W_K are uniformly bounded for all x and K. To see this first for the full sums through K, bound the terms with h<=1/d by O(d) per term, where d is the distance to the nearest integer. For h>1/d use a geometric sum bound O(1/d) and summation by parts. When d=0 all the terms are zero. Subtract half the full sum through floor(K/2) evaluated at 2x to get the odd sums. Hence the jump-arc error is at most a constant times their reciprocal mass, including the very small primes. Outside the arcs, the reciprocal-mass error is O(H_o(n)/(K*tau)). Combining these estimates gives the displayed identity, with no issue at p=2 (excluded) or at remainder zero (included in the jump-arc error).

## Why a triangle bound on individual harmonics is not enough

Already T_1(n) is unbounded in both directions. In each sufficiently large [X,2X] there are two integers attaining respectively at least log log log X-O(1) and at most -log log log X+O(1). Indeed, for odd p<=y=c*log X prescribe the residue nearest p/4 for the positive sign, or nearest 3p/4 for the negative sign. Each prescribed sine is ±1+O(p^-2). The CRT modulus M is <=X^(1/4) for small c. Average separately over the two prescribed progressions in [X,2X]. For y<p<=sqrt X the complete p-cycle has sine mean zero, and the total incomplete-cycle error is O(sqrt X*M/X). The reciprocal mass above sqrt X and up to n is O(1). Mertens computes the contribution below y as ±log log log X+O(1). Taking points at least or at most the corresponding means proves the statement.

Thus a uniform absolute o(1) bound on all odd T_h, which would make the triangle argument immediate, is false. For fixed normalized frequencies, a classical inverse observation also has a gap: using [Davenport's uniformly convergent Möbius–sawtooth identity](https://doi.org/10.1093/qmath/os-8.1.8) and the dyadic inverse from checkpoint 04, the full conjecture would force T_h(n)=o(log log n) for each fixed h. Indeed for fixed d the harmonic average of {d*n/p}-1/2 tends to zero, by the E(d*n) asymptotic and the negligible endpoint range n<p<=d*n; then apply the uniform identity to fixed finite Möbius partial sums and take the number of terms to infinity. But cancellation of fixed sine modes alone only forces weak reflection symmetry. Weak limits can have atoms at the jump locations, even if the exact arithmetic endpoints themselves carry negligible mass. For example point measures at 1/j approach the reflection-fixed atom at zero but give a fully biased half-interval count for every j>2. The shrinking-arc lemma above does not give a bound on a fixed-width arc as n tends to infinity.

A viable target remains the signed weighted odd sum itself, or a genuinely stronger local equidistribution estimate. No GitHub issue or commit.

Receipt: 9,933 exact endpoint-distance versus divisibility checks passed.
