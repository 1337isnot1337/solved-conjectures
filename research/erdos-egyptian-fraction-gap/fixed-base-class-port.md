# Erdős #287: the fixed unit class in split-root distribution

**Proof-port checkpoint only. No solution, numerical-scale improvement, or independent validation of the underlying prime-distribution theorem is claimed.** This follows [the tagged graph construction](primitive-graph-template.md), which made the rational roots fit [Peng, Theorem 5.1](https://hexagonmath.org/pdf/2612.00039v1#page=10) but left an arbitrary unit class modulo F. A shift of the original input cannot fix this in general. In the prime-variable proof, however, the fixed class enters in two different places, both of which can be addressed locally.

## 1. Small-modulus and preliminary parts

Write C for the fixed unit residue, so the discrepancy replaces h≡1 (mod F) by h≡C (mod F). CRT forms the same number of complete unit classes with the same moduli. The estimate in §5.1 is already maximized over unit classes; the fixed-modulus comparison uses (6), likewise a unit-class bound. Coprimality restrictions, support of q,t, nonvanishing of the root polynomials, weighted divisor bounds, the product cutoff, and the count of box assignments are not changed by C. In particular no moving prime variable is translated or multiplied to turn C into 1.

## 2. Type I: C vanishes at the class split, not before

Let the smooth long factor be m and fix its complementary factor n. On a coprime record the three original conditions in m are mn≡C mod F, mn≡b mod q and Bmn≡A mod rs, where a=A/B is the main root. The additive character of the long CRT residue at frequency h is the product of the three characters
```
e(h C inv(qrsn,F)/F),
e(h b inv(Frsn,q)/q),
e(h A inv(BFqn,rs)/(rs)).
```
This is a direct CRT identity, including negative A. Section 5.2 fixes q,b,s,n (and its small divisor data) and splits r and h into classes modulo Fq. On each such class the first two factors have constant modulus one. They cancel in the squared norm on r and h. The retained Kloosterman phase therefore has the original numerator proportional to A(h_1 r'_2−h_2 r'_1); neither its denominator nor the count of classes changes. This argument works for every unit C before either spectral input is invoked.

## 3. Type II: C disappears at the first Cauchy majorization

Because the product is a unit modulo F, partition the short variable by its class v in the unit group. Then the original long variable m' is supported on m'≡C v^(-1) mod F. After the rescaling m=Bm' from §5.3, absorb this support in the long coefficient, as well as B|m. Its squared norm is bounded by the very same unrestricted squared norm used for C=1. The nonnegative side of the first Cauchy inequality is a sum over **all** integer m with the same smooth majorant, and so has no C. It retains one short class v in both columns. The column kernels and coefficients involving q,t and the root labels have not been changed.

In particular the actual square's modular compatibility is n_2/n_1=c_2/c_1 modulo sg on unit records, where g is the common divisor of the two auxiliary block moduli. The original short-class restriction forces n_2/n_1=1 modulo F, independent of C. Thus the ratio and zero-frequency analysis in Lemmas 5.6–5.7 has exactly the same arguments, including the unit assumption on v. There is no new restriction in m for the mixed term. The nonzero Poisson expansion in Lemma 5.8 only sees the column CRT system, not C. The integer rescaling, remaining support, and both spectral rectangles are the same for a fixed v. Summing over v does not create an extra factor beyond the original class count.

These checks give a proof-level substitution for the fixed-class portions of the same argument, **assuming the published constituent bounds with their stated uniformity**. It is not a derivation of an arbitrary-class estimate from the stated intercept-one conclusion as a black box. I have not audited the spectral estimates, explicit error budgets, or the analytic scale restriction end to end.

## 4. Size of the exact root lift and next gate

For the graph forms, fix j. Write Cmax=max_i c_i to distinguish the content bound from the unit residue C. The positive rationals 1−b_i, where b_i=(a_j−a_i)/c_j, have a common denominator c_j and numerators at most 2Cmax; they are nonzero by tagging. Clearing their reduced numerators gives synthetic distinct positive slopes of size at most Cmax(2Cmax)^k. Their slope-and-difference primes, for all j at once, are contained in a product whose logarithm is O(k^4 log(Cmax+2)). This follows by counting at most k² factors per j, each of logarithm O(k log(Cmax+2)). With a sieve modulus enlarged to contain those primes, the slope and difference hypotheses of Theorem 5.1 are exactly recoverable. One must still check its explicit scale inequalities, the grouped moment normalization at the actual moduli, and every resulting cutoff. Even a successful port does not bridge the gap between known finite searches and the analytic regime.

## Exact checks

The [checker](check-fixed-base-class.js) tests 164 Type I CRT residues, 264 cancellations inside congruence classes, 136 Type II support enlargements, and 7,552 compatibility checks. It uses six small fixed moduli, also composite, and all their unit residues. These are algebra checks, not a test of the distribution of primes.
