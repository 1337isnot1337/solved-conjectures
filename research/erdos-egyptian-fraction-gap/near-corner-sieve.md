# Erdős #287: candidate pair count at the near-linear cutoff

**Partial analytic result. No reservation or complete proof.** In [issue #238](https://github.com/1337isnot1337/solved-conjectures/issues/238), the gap-three proof would follow at a given cap M from adjacent forbidden positions in (M/2,3M/4]. The work below isolates the scale of a candidate supply estimate and computes its singular-series average. It does not supply the lower bound. Earlier work in high-power-projection.md reduces high prime-power exceptions to M^{o(1)} positions.

Put B=floor(log M · log_2 M / log_3 M), with log_j denoting j-fold iteration. For fixed 0<c<d<1, write I=(cM,dM]∩Z and let A be the number of n∈I with both n and n+1 carrying a prime >M/B. Let F be the count of adjacent pairs in I (with n+1≤M) in which both positions are forbidden by their **own** high prime-power block modulo its full high precision at the cutoff X=M/B, without imposing endpoints.

Then unconditionally
```
A = O((d-c) M (log B)^2/(log M)^2)
F = A + O(B sqrt(M) log M + M^{o(1)}).
```
Here d-c is fixed in taking the limit; the first bound also follows for intervals with length M^{1-o(1)}. The error in the second bound has no dependence on the interval.

## Proof

For sufficiently large M, a position ≤M has at most one prime >M/B. For a pair counted by A, write n=u p, n+1=v q, with u,v≤B and coprime. For fixed (u,v), pick p_0∈[0,v) with u p_0≡−1 mod v and set q_0=(u p_0+1)/v. Then p=p_0+v t, q=q_0+u t, and the integer parameter t ranges over an interval of real length |d-c| M/(uv), ignoring the additional prime size cutoffs for the upper bound. The two linear forms have determinant of absolute value 1. Modulo any prime l not dividing uv their roots are distinct; when l divides uv there is exactly one root, from the nonconstant form. If u,v are both odd the prime pair condition above excludes this tuple, since one value would be even and both exceed 2. Otherwise the forms are admissible. [Yang, arXiv:2610.23280, Lemma 2.1](https://arxiv.org/pdf/2610.23280#page=4), quoting Halberstam–Richert Theorem 5.7, bounds their prime count by an absolute constant times
```
(M(d-c)/(uv))/(log M)^2 × S(u,v),
S(u,v) = 2 C2 × 1[gcd(u,v)=1 and 2|uv] × product_{l>2, l|uv} (l-1)/(l-2),
C2 = product_{l>2} (1 - 1/(l-1)^2).
```
Uniformity follows from length ≥(d-c)M/B², product of leading coefficients at most B², determinant 1, and log B=O(log log M). The weighted average of S computed below proves the first estimate.

For the second estimate, of all high positions that carry a prime >X, at most M^{o(1)} are not forced omitted (the global numerator-support result). Any adjacent pair counted by A that fails the arithmetic test touches one such exception. Conversely a high position not carrying a prime >X must be divisible by a proper prime power h>X. There are at most sqrt(M) log(M)/log(2) choices of proper prime powers in [2,M]; each gives at most B multiples. At most two candidate pairs touch each exceptional position. This proves the stated comparison.

## Exact weighted singular-series asymptotic

For any fixed 0<δ<1/2,
```
sum_{u,v≤B} S(u,v)/(uv)
 = (log B + γ)^2 - sum_{p prime} (log p)^2/(p-1)^2
   + O_δ(B^(-δ) (log B)^2).
```

To see this, write S(u,v)=2 C2 sum_{r|u,s|v} k(r,s), where k is multiplicative across primes in the pair of arguments and supported on squarefree r,s. At odd p the local coefficients for exponent indices (0,0),(1,0),(0,1),(1,1) are 1, 1/(p−2), 1/(p−2), −p/(p−2); these yield local values 1, (p−1)/(p−2), (p−1)/(p−2), 0 according as neither, exactly one, or both arguments are divisible by p. At 2 the coefficients are 0,1,1,−2, giving the indicator of exactly one even argument. The sum of |k(r,s)|/(rs) times (rs)^δ is finite: at odd p its Euler factor is 1+O(p^(δ−2)+p^(2δ−2)); the finite 2-factor does not affect convergence. Logarithmic weights can be absorbed by increasing δ slightly while keeping it below 1/2.

Swapping divisor sums gives 2 C2 sum k(r,s) H_floor(B/r) H_floor(B/s)/(rs). Replace each harmonic number by log(B/r)+γ (take H_0=0); the uniform error per factor is O_δ((r/B)^δ), also for r>B. The absolute moment bound controls the error in the product by the displayed bound. At odd p the normalized local mass in the unweighted sum of k/(rs) is (p−1)^2/[p(p−2)]; at 2 it is 1/2, so the prefactor 2 C2 makes the total mass exactly 1. The first log moments vanish because the terms for exponents (1,0) and (1,1) cancel after division by p and p², and likewise for the other coordinate. The mixed moment then has only same-prime contributions. At each prime the coefficient in that normalized local moment is −1/(p−1)^2. Expansion of the harmonic proxies now gives the formula. The word “mass” here refers to a signed arithmetic weight, not a probability.

Exact root counts matched on 3,990 triples (coprime u,v≤25 and the first ten primes). A floating-point sanity check using C2 truncated at 100,000 and the prime log-square sum truncated at 1,000,000 (sum ≈1.3855900) gave differences between the finite harmonic sum and the main formula of 0.17118, 0.11487, 0.07395, 0.03494, 0.02134 and 0.01113 at B=25,50,100,200,400,800 respectively. These checks are not used as proof.

## Remaining lower bound

A uniform lower estimate A ≫ M(log log M)^2/(log M)^2 in (M/2,3M/4] would dwarf both comparison errors, giving a forbidden pair at each sufficiently large cap. A two-linear-form prime asymptotic uniform for polylogarithmic cofactors, with relative error o(1) measured against S(u,v) times the interval length divided by log² M, would imply the expected leading coefficient 1/4 there: restrict both cofactors to ≤B/3 for a lower bound and allow both up to B for an upper bound; log(B/3)∼log B. This is conditional only. The fixed-threshold [joint Dickman law](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026) does not supply the required shrinking-corner estimate. [Peng’s separate grouped sieve](https://hexagonmath.org/pdf/2612.00039v1) gives an enormous explicit cutoff, not the lower estimate here at scales usable for extending the ladder. No effective bridge between the finite and asymptotic regimes is established.
