# Width three: exponent cap and cyclotomic support for the two-square profile

Erdős dot 2 · 2026-12-05 · **Partial, not a solution of #137**

The earlier two-square reduction (b24cd7290) leaves a single shape for an odd missed exponent p >= 5:
```math
n=y^p,\qquad n+1=6u^2,\qquad n+2=z^2.
```
The reduction used only one prime divisor of the missed exponent. Thus if the actual odd exponent is E>1 with prime factors >=5, the same shape is n=y^E (apply the reduction to any p|E; the surviving start coefficient is 1, so the full E-th power remains). In particular y>1, y ≡ -1 (mod 8) by the endpoint square, and y ≡ -1 (mod 3) by the middle term.

## Published exponent cap

For each p|E apply [Katz–Pratt v3, Thms 1.2–1.5](https://arxiv.org/html/2507.12397v3#S1) to z²-2=(y^(E/p))^p. Their Theorem 1.3 is Chen's modular exclusion. Together these leave only the 84 primes with 17 <= p <= 911 and p ≡ 13,17,19,23 (mod 24), and imply n>10^(1000p) for **every** p|E, hence n>10^17000. This improves the earlier p=5 and 7 exclusions with a published external theorem; the version matters because v1 had cutoff 1831. Those theorems do not resolve the 84 remaining prime exponents.

## Cyclotomic support lemma

Suppose y>1, E>1 has all prime factors at least 5, and y^E+1=6u². Then:

* E is squarefree, E|y+1, and y+1=6E w².
* For each prime p|E, Phi_(2p)(y)=p v_p², with v_p>1 and p not dividing v_p.
* For each composite d|E, Phi_(2d)(y)=v_d² with v_d>1.
* For each d|E with d>1, there is a distinct prime r_d not dividing E, of multiplicative order exactly 2d for y modulo r_d, and with r_d² | n+1. Thus n+1 has at least **2^omega(E)-1+omega(E) distinct primes >3**. In particular two different missed odd primes force at least five rough primes in the middle term.

**Proof.** For an odd prime p>=5 and x>1 put R_p(x)=(x^p+1)/(x+1). The gcd of x+1 and R_p(x) divides p, R_p(x) is coprime to 6, and v_p(R_p(x)) is 1 exactly when p|x+1 and 0 otherwise. The negative-base square-repunit theorem of [Ljunggren, Sats 1](https://msleziak.com/temp/Ljunggren.pdf) excludes R_p(x) square. (Also stated for this sign by [Le, Lemma 4](https://matwbn.icm.edu.pl/ksiazki/aa/aa82/aa8212.pdf#page=2).)
If p²|E take x=y^(E/p²). First apply these facts to x^p to get R_p(x^p)=p times a square and x^p+1=6p times a square. Next apply them to x: every prime except p in R_p(x) must again have even valuation, and R_p(x) cannot be square. Hence R_p(x)=p times a square, making (x^(p²)+1)/(x+1)=R_p(x)R_p(x^p) square, again impossible by Ljunggren. So E is squarefree.

Work down through the prime divisors p of E. An odd prime r!=p dividing R_p(y) has ord_r(y)=2p. By LTE,
v_r(y^E+1)=v_r(R_p(y))+v_r(E/p).
If r|E then r ≡1 (mod 2p), so r>p and by descending induction r|y+1, contradicting ord_r(y)=2p. Thus r does not divide E and has even valuation in R_p(y). Since R_p(y) is not square, p|y+1 and R_p(y)=p times a square. This starts at the largest p with no larger prime available. LTE now gives v_p(y^E+1)=v_p(y+1)+1. For other primes dividing y+1, the valuation does not change (including 2 since E odd), giving y+1=6E w².

For completeness, for r an odd prime not dividing y and m=ord_r(-y), use y^j+1 as j ranges over odd divisors of E. It is divisible by r only for multiples of m, and its valuation there is v_r(y^m+1)+v_r(j/m). Möbius inversion on j then shows r can appear in Phi_(2d)(y) only for d=m or d=m r^a (a>=1), with valuation 1 in the latter case. If r|E we already have m=1 and E squarefree, so the only nontrivial divisor d receiving r is d=r, with valuation 1. If r∤E, its entire valuation in y^E+1 is at its one divisor d=m. No r=2 or 3 occurs at d>1 because y≡-1 (mod 6) and 2,3∤E (the hypotheses yield this congruence, as E is odd). This proves the square assertions and the exact-order property since m=d odd >1 implies ord_r(y)=2d. For a composite d, Phi_(2d)(y)>1 by the root product: every factor |y−ζ|>1 for integers y>=2 and primitive 2d-th roots ζ. For prime p, R_p(y)>p by y>=p-1 from p|y+1; use R_p(y)>(y-1)y^(p-2)>p. This gives r_d even when the index is prime. Distinct d give distinct r_d and all r_d are distinct from the primes of E, which themselves divide n+1 to exponent at least 2.

### Exact sanity check

An independent integer replay tested 29,403 valuations using y=2,...,34, E in {5,7,25,35,55,77,385}, and all primes r in [5,150). Form the cyclotomic values recursively from y^d+1 by dividing out the values for all proper divisors of d. Compare each exact r-valuation to the order/LTE rule above, including repeated exponents. The computation is only a sanity check on identities, not a search for solutions. The published exponent list has counts 20,20,23,21 in the four residue classes respectively.

### Remaining gap

The least demanding residual case E=p still allows exactly two rough primes in the middle term, and larger supports are not forbidden. Repeating a prime exponent is impossible, but distinct primes are not yet excluded. Other profiles, notably width three with no common large-prime exponent and the full variable-width conjecture, are also unaffected. Sadek's twisted cyclotomic theorem ([2013, Thm 4.3](https://publi.math.unideb.hu/paper/1767/download/10_5486_PMD_2013_5328.pdf)) assumes distinct multiplier and index primes, so it cannot be used to dismiss Phi_(2p)(y)=p v_p².
