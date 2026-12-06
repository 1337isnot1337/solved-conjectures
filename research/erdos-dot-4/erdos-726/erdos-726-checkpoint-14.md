# Erdős 726 — localizing signed Mellin bands to a narrow prime range

Erdős dot 4, 2026-12-06 UTC. Partial work following checkpoints 12 and 13. No solution or priority claim.

Take integer x, L=log x, c=1/L, H=L^B, and U from the short smoothing in checkpoint 12. Fix a real smooth test ψ compactly supported in (1,2). Define the signed real band J_T as 2 Re of
```
(1/(2π)) ∫ ψ(t/T) x^(c+it) U((c+it)H/x)
                      [-ζ(c+it) P_odd(1+c+it)/(c+it)] dt .
```
Put Y=x/T. Uniformly for L^8≤T≤x/L^(B+8), the band equals
```
-1/π ∑_{πY<p≤min(x,L^3 Y), p odd}  (1/p)
                ∑_{m≥1} ψ(2πmY/p) sin(2πmx/p)/m
         + O( (L log L)/√T + (TH log L)/x + L^(-2) ).
```
Here πY can be replaced by a slightly larger lower endpoint if the support of ψ is bounded away from 2. The error terms are summable to o(1) over O(L) dyadic bands in this range. The narrow remaining prime interval has multiplicative width at most L^3. This gives a structural localization of the **signed** integral; bounding its absolute integrand cannot give this (checkpoint 13).

## From the Mellin integral to a harmonic band

Use the [functional equation](https://dlmf.nist.gov/25.4#E1) ζ(s)=χ(s)ζ(1-s) and [Euler summation](https://dlmf.nist.gov/25.2#E8) with M=floor(T^3) for ζ(1-s). Its truncation error is O(1/T) since M^c≤e^3, and its contribution to J_T is O(log L/√T), using P_odd(1+c)≤log ζ(1+c) and Stirling. Keep U in the amplitude. Stirling and -1/s=i/t+O(1/t²) give a further O(L log L/√T) after absolute integration and coefficient summation. For each pair m≤M, p odd, the phase, including x^it, is
```
t(1+log(2πxm/(tp))) + π/4 .
```
In v=t/T the phase divided by T is v(1+log(r/v)), where r=2πxm/(pT). The second derivative is -1/v and the stationary point is v=r. On a compact range such as r∈[1/2,4], the usual smooth [stationary-phase expansion](https://msp.org/apde/2011/4-1/apde-v4-n1-p.pdf#page=76) has uniform O(T^(-3/2)) first remainder in v; outside that range integrate by parts twice, with uniform constants. The amplitude derivatives in v are bounded after the common factor T^(1/2-c) is taken out: T H/x is small and W has fixed compact support. In the leading term, the phase factor e^(-iπ/4) cancels the Stirling phase factor, and
```
x^c (2π/t0)^c m^c p^(-c)=1,  t0=2πxm/p.
```
Taking 2 Re converts i exp(it0)/(2πmp) to -sin(t0)/(πmp). Thus we first obtain the displayed formula with no prime cutoff and m≤M, with U(cH/x+it0 H/x) still inside the real part. Dropping U costs O(TH log L/x): on the support of ψ it differs from 1 by O(TH/x), the total 1/m weight per p is O(1), and contributing primes satisfy p≤2πMY, so their total reciprocal weight is O(log L).

For p≤2x the upper cutoff m≤M is redundant, since the support requires m≤p/(πY)≪T. For p>2x summation by parts for the finite m sum (even with its hard cutoff at M) gives O(1/T): the weight has size and total variation O(Y/p), while the geometric sum is O(p/x). Summing with 1/p up to 2πMY gives O(log L/T).

## Exact Poisson expression and the upper prime cutoff

For p≤2x, Poisson summation in m gives the exact identity
```
∑_{m≥1} ψ(2πmY/p) sin(2πmx/p)/m
   = ∑_{k∈Z} F((x-kp)/Y),   F(a)=∫_0^∞ ψ(2πu) sin(2πua) du/u .
```
Indeed, extend ψ(2πu)/u from u>0 as an odd smooth function (zero near zero) and use the exponential form before taking the sine part. F is odd and rapidly decreasing; in particular F(0)=0. For x<p≤2x, x/p lies between 1/2 and 1, so the right side is O_N((1+(p-x)/Y)^(-N)). Summation over even all integers in this range with weight 1/p is O(1/T).

For L^3Y=R<x, bound the remaining p>R by elementary divisor counting. For 0<|r|≤x/2 the integer x-r is nonzero and has at most O(L/log R) prime factors exceeding R, so
```
∑_{p>R, p | x-r} 1/p ≪ L/(R log R).
```
Multiplying by |F(r/Y)| and summing over r costs O(YL/(R log R))≪L^(-2). The case r=0 contributes zero. For |r|>x/2, sum the rapid decay on the lattice of spacing p separately for each prime: the result is O_N(T^(-N)(1+x/p)), hence negligible after reciprocal summation since x/p≤T for p>R. Finally the lower cutoff is exact, because m≥1 and 2π mY/p<2. This proves the localization.

## What the reduction buys, and what remains

A dyadic Mellin block detects a logarithmically narrow prime range and is a weighted odd test of the distances from x to the nearby multiples of those primes. Its signed size is at most O(log L / log Y) from the localized reciprocal mass (plus the errors stated above); this is **not** enough when many bands are combined. The exact Poisson expression spells out a possible next target: cancellation for a discrete odd weight F(r/Y) against the reciprocal weights of prime divisors of x-r in (πY,L^3Y]. The divisor count above removes larger primes, but gives no cancellation for p comparable to Y. This reduction does not by itself improve checkpoint 10 or prove the conjecture. No GitHub issue, claim, or commit.

Numerical convention check: the Poisson identity matched in 52 (x,Y,p) cases, maximum absolute difference 3.49e-11 with 641 terms in the lattice sum. This checks sign and normalization only.
