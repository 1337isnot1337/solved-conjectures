# The global excess denominator must satisfy endpoint and residue tests

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This combines the [first-gap coefficient lemma](four-prime-asymmetric-gap-prime-denominators.md) with the real endpoint and centered exclusions for the (1,2,2,2) polynomial branch. It does not exclude arbitrary first gaps.

Let d be the first gap, and take an even PPN seed t0 admitting the proposed specialization by distinct primes p=t0+d and q_1(t0),q_2(t0),q_3(t0), none dividing t0. Let A_i be the least positive common denominator of the coefficients of q_i and P_i=A_i*q_i in Z[t]. Define the excess denominator
```
M = A_1 A_2 A_3 / d.
```
The polynomial identity at t=0 and -d gives
```
product P_i(0) = product P_i(-d) = M.
```
All factors are positive integers by [real-root confinement](four-prime-centered-even-obstruction.md) and positive leading coefficients. In particular M is a positive integer. At a prime dividing t0(t0+d), each specialized q_i is a unit and d is a unit, so the [Gauss integrality argument](four-prime-asymmetric-two-adic.md) gives no coefficient denominators. Hence gcd(M,t0(t0+d))=1, in particular M is odd. In addition P_i(0)!=P_i(-d) for each i: equality for one quadratic gives a centered slope, which was [ruled out at even seeds](four-prime-centered-even-obstruction.md). These endpoint allocations exclude M=1 and M prime. If M is a pure power l^m with l^e exactly dividing d, then each endpoint factor for each index is a power of l with different exponents, and their difference is divisible by l^e (integer polynomial values at 0 and -d). Therefore the smaller exponent for every index is at least e. Since two triples of nonnegative integers with equal sum and no matching coordinate cannot have sum 0 or 1, subtracting e in each coordinate yields m>=3e+2.

## No simple prime in M is a gap prime

Suppose l^e exactly divides d and v_l(M)=1. Apply the denominator lemma to the Gauss exponents (a,b,b), b<e. If b=0, the previous proof rules out a=e+1, which v_l(M)=1 would require. Otherwise all three polynomials have a denominator. Put F_i=l^(a_i)*q_i, where a_i are the exponents, so F_i are integral and primitive at l. At t=0 we know v_l(product F_i(0))=1. Exactly one index has F_i(0) divisible by l, and its reduction also vanishes at nonzero t0 mod l because q_i(t0) is integral. Degree at most two then forces a simple root at 0. Consequently (product F_i)'(0) is a unit. But differentiating the cleared identity at t=0 (where D'=d), and dividing by d, gives
```
(product F_i)'(0) = sum_i(l^(a_i) product_{j!=i} F_j(0)),
```
whose right side is divisible by l since b>0. This is a contradiction.

## A residue condition for every simple prime of M

Now let v_l(M)=1, so l does not divide d or D0=t0(t0+d). Exactly one A_i is divisible by l, of exponent one. Write F=l*q_1 and G=q_2,H=q_3 after relabeling; these are polynomials integral at l, and F is primitive. Reduction of the cleared identity gives
```
d GH = D(G+H) (mod l)
```
as a polynomial congruence, since the reduction of F can be canceled. The original identity at t0, using integrality of q_1(t0), now gives
```
G(t0)*H(t0) = -1/D0,   G(t0)+H(t0) = -d/D0²  (mod l).
```
Thus d²+4D0³ must be a square modulo l, including a possible zero square, since it equals [D0²(G(t0)-H(t0))]² modulo l. This constrains every simple prime factor of the global excess denominator, not only a tested list.

The polynomial congruence gives a stronger shape check at these simple primes. It factors as (dG-D)(dH-D)=D² over F_l[t], and D=t(t+d) has distinct roots. Each factor has degree at most two; hence both have degree two. The option that both factors are scalar multiples of D makes both G(0),H(0) zero modulo l and contradicts v_l(product F_i(0))=1. Therefore, up to swapping,
```
dG-D = kappa*t²,   dH-D = kappa^(-1)*(t+d)²  over F_l[t],
```
where kappa is nonzero. At t0 this gives D0*GH = D0²*(t0+d+kappa*t0)²/(d²*kappa)=-1. In particular -kappa is a nonzero square. The endpoint allocations are complementary at 0 and -d for G,H and the single bad polynomial must be a unit at both endpoints.

None of these arithmetic conditions is asserted to be sufficient. The remaining possibility of large excess with admissible prime powers is not bounded by this proof, so the asymmetric branch and full infinitude question remain open.
