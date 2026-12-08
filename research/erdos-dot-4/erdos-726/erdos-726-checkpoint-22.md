# Erdős 726 — a one-sine-mode criterion with no endpoint problem

Erdős dot 4, 2026-12-06 UTC. Partial reduction, not a proof or priority claim.

For a dyadic prime block P<p≤2P, let W_P=∑1/p and T_P(x)=W_P^(-1)∑ sin(2πx/p)/p. Uniform decay T_P(x)=o(1) on every scale exp((log x)^δ)≤P≤exp((log x)^α), for fixed δ>0 and some fixed α>2/3, would suffice for the full conjecture. No separately uniform estimates on a growing number of harmonics, and no uniform estimate on shrinking arcs, are needed in this sufficient condition. The only required estimate here is for a single, unweighted-in-frequency sine mode on complete dyadic prime blocks. This blockwise condition is stronger than cancellation of the first sine mode in the full conjecture: full-range cancellation could conceal biases among blocks.

## Recovering cosine from translates of the first sine mode

Take d=floor(P/4) and t_p=2πd/p, so for large P one has 2/3≤sin(t_p)≤1. For any M≥1,
```
1 = sin(t_p) ∑_{j=0}^{M−1} b_j cos(t_p)^(2j) + O((5/9)^M),
        b_j=4^(−j) binom(2j,j).
```
This is the convergent binomial series for (1−cos²t)^(-1/2), and its tail is uniform because cos²(t_p)≤5/9. Moreover ∑_{j<M} b_j≪√M. Each trigonometric polynomial sin(t)cos^(2j)(t) is an odd linear combination of sin(ℓt) for odd 1≤ℓ≤2j+1 whose coefficient absolute sum is at most 1: multiply the exponential expansions of sin and cos, each of coefficient ℓ¹ norm 1, then combine conjugate terms.

At any integer h≥1, average the identity after multiplication by cos(2πhx/p). The term with sin(ℓt_p) is given exactly by
```
2 cos(2πh x/p) sin(ℓt_p)
 = sin(2π(hx+ℓ d)/p) − sin(2π(hx−ℓ d)/p).
```
Consequently the normalized cosine mode at h is at most
```
O(√M max_(|ℓ|≤2M+1) |T_P(hx+ℓd)| + (5/9)^M).
```
The corresponding sine mode is simply T_P(hx). This uses complete blocks only; there are no prime prefixes to estimate.

For completeness, with K harmonic modes the [weighted trigonometric discrepancy inequality](https://doi.org/10.1090/S0273-0979-1985-15349-2) gives for the strict half-circle, including the actual arithmetic endpoints,
```
| W_P^(-1) ∑_(P<p≤2P) 1_(2(x mod p)>p)/p − 1/2 |
 ≪ 1/K + log(2K)[ √M max_(h≤K, |ℓ|≤2M+1)|T_P(hx+ℓd)|
                                        +(5/9)^M ].
```
Alternatively, for the qualitative result only, the cosine recovery and sine identity show all fixed Fourier modes tend to zero; weak convergence to Haar measure then handles the half-circle because its boundary has Haar measure zero. Take K and M fixed for a prescribed tolerance before letting x grow. The shifted integers hx+ℓd remain comparable to x for fixed h,ℓ since P=x^o(1). Use a slightly wider pair of prime-scale exponents to compare the estimates at these shifted integers.

## How the conjecture follows, and a test without prime pairs

Sum the o(W_P) block errors on dyadic P between exp((log x)^δ) and the large-prime cutoff. At most two partial blocks at the endpoints can be omitted at reciprocal cost o(1). The small range costs at most O(δ log log x) by Mertens, and the large range is handled by the published reciprocal-prime estimate (checkpoint 02). Let δ decrease to zero.

A sufficient way to attack T_P directly is by single-prime sliding windows. Take any smooth compactly supported real w with integral 1, and D=L^8, L=log x. Set
```
V(u)=∑_(P<p≤2P) (P/p) w((p−u)/D) sin(2πx/p).
```
The exact integral of V is D P W_P T_P(x). Its support has length O(P), so Cauchy–Schwarz shows that a uniform bound ∫|V(u)|² du=o(P D²/(log P)²) suffices. This is a test on a mean square of very short prime sums rather than a uniform estimate for every fixed shifted prime-pair family. Expanding the mean square would reintroduce nearby pairs, and no bound of the needed strength is known here. A method for that average, or a direct bound on T_P, would avoid the stronger separate-family assumption in checkpoint 21. No GitHub issue, claim, or commit.

Five checks of the exact dyadic filter coefficients passed.
