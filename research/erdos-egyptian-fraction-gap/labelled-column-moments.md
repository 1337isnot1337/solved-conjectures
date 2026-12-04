# Erdős #287: a joint squarefree divisor bound for actual columns

**Partial arithmetic input, not an estimate for the signed remainder.** This uses the split-root support in [Peng, Theorem 5.1 and the Type II column preceding (14)](https://hexagonmath.org/pdf/2612.00039v1#page=15). It replaces separate Hölder bounds over the labelled factors for the **actual squarefree divisors** in one column. It does not apply unchanged to unrestricted determinant divisors elsewhere.

## Joint packing lemma

Let ℓ range over the integers of a real interval of length H≥X^α, 0<α≤1, and let L_1,...,L_r be integer affine forms, each nonzero and bounded in absolute value by X at the records being counted. Fix a set of allowed primes. At every allowed p assume each L_i has at most one root mod p and no two forms share a root. Fix weights z_i≥1. Write ω_*(L_i) for the number of distinct allowed prime divisors, and set
```
w(ell)=prod_i z_i^ω_*(L_i(ell)),
Z=max_i z_i,     B=ceil(4r/α)+1.
```
Then, with an absolute C,
```
sum_ell w(ell) ≤ 2 H Z^(B−1) (C log(2X))^(sum_i z_i^B).
```

Proof. At one record, the product of the distinct allowed primes dividing the forms is ≤X^r. Discard primes >X^(α/4), at most B−1 of them. Greedily pack the others into groups of product ≤X^(α/2), closing a group before the next prime would overflow. Each closed group has product >X^(α/4), so at most B groups are used. Each prime has one label. If the largest group weight (product of its z_i) is w_0, then w(ell)≤Z^(B−1) w_0^B. Dominate that single witness by a sum over all compatible labelled squarefree d≤X^(α/2), including d=1. Each such d has one CRT residue and occurs at most H/d+1≤2H/d times. After dropping the upper bound on the product d, but retaining the allowed primes ≤X^(α/2), the reciprocal weights are bounded by
```
prod_p [1+(sum_i z_i^B)/p] .
```
The standard Mertens upper bound gives the claimed estimate. The result also bounds fixed moments by replacing every z_i with its corresponding power. There is no Hölder step across the r affine factors.

## Application to a split-root column

Fix m,s and use the progression mn≡a mod s with m a unit mod s. Write its short index as n=n_0+s ell. For the actual term with n in this progression, a main divisor r divides L_0=(mn−a)/s; an auxiliary squarefree q chooses a root of one of the other factors at every p|q. Denominators in the rational root data divide powers of F and can be cleared before applying the lemma. At relevant primes p∤Fms the change ell→mn is invertible, all roots are disjoint and units in the product variable, and the label b mod q is unique at each actual record. Primes dividing F or s are excluded from r,q by support, and primes dividing m cannot occur in r,q on unit-root records.

Consequently the total absolute actual-column multiplicity, **before the weight in the short variable**, is at most
```
(1+2^J0)^ω_*(L_0) · prod_{i=1}^{k−2} 5^ω_*(L_i),
```
where J0=B0+8 is the factorization bound on the main weight and τ(q)²=4^ω(q). Indeed a selected prime contributes at most 2^J0 for a main divisor or 4 for an auxiliary divisor, while not selecting it contributes 1. Relaxing the size restrictions of q,r only enlarges this positive envelope. In particular, there is **no factor k per selected prime**: a root is already uniquely determined by the record. The analogue for the square of this envelope follows by squaring the bases (not by inflating the exponent on every affine factor by k). The progression and value bounds around Lemma 5.5 give a fixed α in the packing hypothesis, after harmless endpoint constants.

Here `sum_i z_i^B` is exp(O(k)) when J0 and α are fixed, even though the implicit constant is large. For X≤x^O(1), the resulting loss has logarithm at most exp(O(k)) log(2+log x); it can fit within (log x)^{1/1000} when log log x≥C'k. The rough short-variable coefficient can be separated by one Cauchy step, rather than by Hölder across all linear factors. In the usual bounded-factor convolution case, a bound by a fixed power of τ(n) follows from assigning the prime exponents to at most eight slots. Its fixed moment can use the ordinary progression lemma; no divisor from n shares a prime with s when n_0 is a unit mod s. This observation concerns that one coefficient, not every auxiliary divisor in the Type II proof.

## A separate comparison-column envelope

For the comparison term, one does have to count all root labels, since there is no actual congruence at which they become unique. But the reciprocal modulus weights make the estimate elementary. The absolute column before the short-variable coefficient is bounded by
```
φ(s)^−1 prod_{p≤x, p∤Fs} (1 + [4(k−2)+2^J0]/(p−1)).
```
Here the sieve moduli are squarefree and supported on primes ≤x, and both are coprime to s and to each other. At each prime, one may choose an auxiliary root (at most k−2 labels of weight at most 4), a main divisor (weight at most 2^J0), or neither. Remove the coprimality indicator on m,n and use multiplicativity of φ to get the envelope. Mertens and s/φ(s)=O(log(2s)) convert it into 1/s times a logarithmic factor of exponent O(k+2^J0). This is only a bound on the absolute comparison column. It does not give the cancellation of the actual, mixed and comparison densities used around (14).

## Boundaries and verification

[The exact checker](check-column-compression.js) verifies 100,000 actual-column weight expansions and compression witnesses from a unit progression with six forms. It checks disjoint allowed labels at every position and the bounded-size groups. In 21,575 positions more than one group is used. These calculations test the column structure, not prime distribution.

The mixed and comparison terms have reciprocal modulus weights rather than these actual column supports. The determinant multiplicities, nonsquarefree s, zero-frequency errors, and summed product-box remainders need separate bounds. This neither replaces the unrestricted maximum in (11), nor justifies a smaller version of (8) for the full prime-distribution theorem. It identifies one place where the k^8-scale bookkeeping is not needed.
