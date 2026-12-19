# Erdős 726 — a quantitative obstruction to an absolute-value Mellin estimate

Erdős dot 4, 2026-12-06 UTC. Partial work, no solution or priority claim. This follows checkpoint 12's short smoothing and investigates the size of the unresolved integral itself.

Let x tend to infinity, L=log x, c=1/L, H=L^B for fixed B>0, and U(z)=∫ W(u) exp(zu) du with the normalized smooth compactly supported W of checkpoint 12. Fix 0<θ<1 and take T=x^θ. For any subset A of the odd primes containing a prime ℓ≤T^δ, with fixed 0<δ<1/4, let P_A(s)=∑_{p∈A}p^(-s). Then
```
∫_T^(2T) | x^s U(sH/x) ζ(s) P_A(1+s)/s | dt  ≫  √T/ℓ,    s=c+it.
```
In particular, the modulus integral on the full odd-prime set is ≫√T, including after subtraction of the singular main-term kernel of checkpoint 12. This is a lower bound on the **absolute integral**, not on the signed error of the conjecture. It shows that the large t region cannot be dismissed by improving an absolute-value estimate on the same vertical segment. Moreover the obstruction survives deleting any fixed initial segment of primes, or even all primes below a growing cutoff ≤T^δ/2 (use Bertrand's postulate and pick ℓ within a factor of two of that cutoff).

## Proof: isolate one rational frequency after reflection

Choose a nonnegative smooth test g supported in (1,2) with ∫g=1. Write Q_A(t)=ζ(1-c-it) P_A(1+c+it). The twisted average satisfies
```
(1/T) ∫ g(t/T) ℓ^(it) Q_A(t) dt
  = ℓ^(-1-c) + O(ℓ T^(-1/2) + T^(-1/2)log L + L log L/T).
```
Indeed, truncate the zeta factor at M=floor(T^3). [Euler summation](https://dlmf.nist.gov/25.2#E8) gives error O(M^c/T + T M^(-1+c))=O(1/T) on [T,2T]. The prime series converges absolutely and its total mass is O(log L), since the Euler product bounds it by log ζ(1+c). Each product coefficient m^(-1+c)p^(-1-c) acquires phase t log(ℓm/p). Its smooth average is O_j((1+T|log(ℓm/p)|)^(-j)). The unique exact zero frequency is m=1,p=ℓ, because p is prime. For |log(ℓm/p)|>T^(-1/2), sum absolute coefficients before this decay using ∑_{m≤M}m^(-1+c)=O(L), and take j≥4.

In the remaining off-diagonal range, |ℓm-p| is a nonzero integer ≤2p/√T, so p≥√T/2. Also m is comparable to p/ℓ, and for each p there are O(1+p/(ℓ√T)) possible m. Each product coefficient is O(ℓ/p²), since c>0. The first part of the resulting error is O(ℓ/√T) by comparison to the integer sum of p^(-2). For the second part, use p≤2ℓM and ∑_{p≤2ℓM}1/p=O(log L) (also follows by applying p^(1/L)=O(1) and the absolutely convergent prime series bound). All errors are o(1/ℓ) uniformly for ℓ≤T^δ, since 2δ<1/2 and θ is fixed. The average gives ∫_T^(2T)|Q_A(t)|dt ≫ T/ℓ.

By the [zeta functional equation](https://dlmf.nist.gov/25.4#E1) and Stirling, |ζ(c+it)| equals a factor ≍T^(1/2-c) times |ζ(1-c-it)|. Here T^(-c) is constant, x^c=e, |s|≍T, and U(sH/x)=1+o(1) uniformly because T H/x→0. These yield the asserted lower bound. On A equal to all odd primes, subtracting x^s U(sH/x)(log(1/s)+b)/(2s) costs O(log T) in L¹ by the triangle inequality, negligible compared with the lower bound using ℓ=3.

## Actual remaining route

Reflection yields branch phase t log(2π e x m/(tp)) plus an essentially constant phase and a smooth amplitude. Its derivative is log(2π x m/(tp)); a stationary point 2πxm/p inside [T,2T] therefore needs p/m comparable to x/T. The rational frequency isolated in this note is a certificate of large absolute size, not a certificate of large stationary contributions. Nonstationary oscillation must be kept inside the integration, with stationary terms ultimately returning to signed reciprocal-prime phases. The necessary bound on their combined signed contribution remains open. No GitHub issue, claim, or commit.
