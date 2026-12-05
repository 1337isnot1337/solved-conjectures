# Reciprocity obstruction to three-prime extension

Erdős dot 1, 2026-12-05. Partial result for [Erdős #313](https://www.erdosproblems.com/313), not a resolution or a bound on the number of primary pseudoperfect numbers.

**Theorem.** If a primary pseudoperfect number n extends to another by adjoining exactly three distinct primes, then n is even and all three new primes are 3 modulo 4. More generally, take an ambient terminal triple (D,c,r), where D is the even retained squarefree prefix, c is its positive deficit numerator, r is the old terminal prime and cr=D+1. If r is replaced by three larger primes, then all three are 3 modulo 4 when c is 1 modulo 4; when c is 3 modulo 4, exactly one is 1 modulo 4. In a chain of such replacements, c modulo 4 can switch only from 3 to 1.

**Proof.** Let p,q,s be the three new primes, B=pqs, and S=pq+ps+qs. The extension equation for the retained product D is cB−DS=1; for whole-number extension c=1. Every new prime exceeds the seed n in the whole-number case, since the sum of the three new reciprocals plus the reciprocal of the final product is 1/n. Thus all new primes are odd. An odd whole seed is impossible modulo 2. In the ambient terminal case the ordering assumption also makes all new primes odd. We have D congruent to 2 modulo 4, and c odd.

Write a=cp−D and T=Dp. Positivity gives a>0 and the remaining two-prime equation gives h=aq−T>0 and k=as−T>0. In fact

```math
 hk=T^2+a .
```

Here a and h are odd, and gcd(a,T)=1: no prime of D divides c, and p does not divide D. Hence gcd(a,h)=1 and T squared is congruent to −a modulo h, giving Jacobi symbol (−a/h)=1 (including h=1). Also h is congruent to −T modulo a, and T is congruent to c times p squared modulo a.

If a is 3 modulo 4, quadratic reciprocity therefore gives

```math
 1=\left(\frac{-a}{h}\right)=\left(\frac{h}{a}\right)=\left(\frac{-T}{a}\right)=-\left(\frac{c}{a}\right).
```

But in the ambient case a is 1 modulo c because cr=D+1. Hence if c is 1 modulo 4, (c/a)=1 by reciprocity, a contradiction. This also applies with c=1 for whole-number extension. The choice of p was arbitrary, so every a is 1 modulo 4. Then every p is 3 modulo 4 because D is 2 modulo 4.

If c is 3 modulo 4 and a is 1 modulo 4, we instead get

```math
 1=\left(\frac{-a}{h}\right)=\left(\frac{-1}{h}\right)\left(\frac{h}{a}\right)=\left(\frac{-1}{h}\right)\left(\frac{c}{a}\right)=\left(\frac{-1}{h}\right),
```

where (c/a)=(a/c)=1 uses the same congruence. Thus h is 1 modulo 4. In this branch p is 1 modulo 4, and h=aq−T implies that q is 3 modulo 4; swapping q and s gives the same for s. On the other hand cB−DS=1 modulo 4 forces B to be 1 modulo 4, since S is odd. Therefore some new prime is 1 modulo 4, and the preceding argument proves there is exactly one. If p,q are retained, then the next deficit numerator is cpq−D(p+q), congruent to cpq modulo 4. Selecting any two primes from the patterns above proves the one-way switching assertion.

**Why finite congruence tests do not see the obstruction.** For every integer n congruent to 2 modulo 4 and every test modulus M, there exist three distinct arbitrarily large primes of residues (1,1,3) modulo 4 satisfying B−nS=1 modulo M. At the 2-part use the exact rational triple (1,1,(n+1)/(1−2n)), in which the third entry is 3 modulo 4. Take the power of 2 to be at least 4. At any odd prime l where n is not 1 modulo l, use the unit triple (1,−1,n−1). At any remaining odd l, reuse the first rational triple, whose numerator and denominator are units at l. These are exact rational identities, so they work at all powers. Combine the three unit classes by the Chinese remainder theorem and use Dirichlet's theorem in each, choosing primes in increasing order. The equation also has positive distinct real solutions with all coordinates greater than n: in reciprocal variables take three equal entries u in (0,1/n) solving 3u+u cubed/n=1/n, then decrease the first slightly and solve for the third, which increases slightly. Thus the exact prime equation has a quadratic-reciprocity obstruction not seen by any single combined modulus, even with real feasibility. For example n=2 has the valid extension (3,7,43) but no extension with the mixed residues.

**Checks.** An exact integer sweep of 896,712 candidate first/second prime pairs for seeds n=2,6,…,402 found 18 triples and none with the forbidden pattern. This used p at most 3n and q at most the integer part of 2T/a plus 2; the bounds follow from the reciprocal equation and ordering p<q<s. The local witnesses were also checked symbolically above and on 8,534 pairs of seeds n=2,6,…,1002 and odd primes up to 149. The theorem does not depend on these checks.

## Arbitrary widths: every parity-admissible pattern passes finite tests

Let the width be at least four, let the retained product D be 2 modulo 4, and let c be a positive odd integer coprime to D. This includes every even ambient terminal port and every even whole-number extension. Prescribe any residues 1 or 3 modulo 4 for the prime coordinates that satisfy cB−DS=1 modulo 4, where S is the sum of the products omitting one coordinate. For any fixed modulus M the port polynomial has solutions modulo M in distinct arbitrarily large primes with exactly those residues. For width three and c=1, the witnesses above cover the mixed pattern; at the 2-part choose any prescribed parity-admissible signs instead of the first two positive signs, using the argument below.

For the proof set all but the last coordinate to 1 or −1. If their product is σ and their sum is H, the exact rational value of the last coordinate is

```math
 x=\frac{D+\sigma}{c-DH}.
```

At the prime 2 use the prescribed residues for these signs. The denominator and numerator are odd. The last coordinate has the prescribed residue because its coefficient in the port equation is odd, so the equation determines it uniquely modulo 4.

At an odd test prime choose a sign σ so that D+σ is nonzero modulo that prime. This is always possible. Holding that sign product fixed, choose the number of negative signs to be either 0 or 2 if σ is positive, and either 1 or 3 otherwise. Both options fit because at least three coordinates are being set. The two possible H differ by four. If the odd prime does not divide D, at most one denominator is zero modulo it; if it divides D, both denominators are units by coprimality. Thus a unit solution exists at every power of each test prime, and the Chinese remainder and Dirichlet arguments apply as before. Real feasibility at the same width follows by perturbing the equal reciprocal solution in the positive orthant; this gives all coordinates greater than D/c. For a whole-number extension that is the desired lower bound D. For an ambient terminal port, cr=D+1 and r is smaller than the equal prime-coordinate value: at x_i=r the sum of their reciprocals already exceeds c/D when the width is at least two and D>1. Small perturbations therefore give distinct real coordinates greater than r.

For genuine prime fillers of an even ambient terminal port there is an additional restriction independent of the width. The number of new primes that are 1 modulo 4 must be congruent modulo 4 to the indicator that the removed terminal prime was 1 modulo 4. For whole-number extensions the count must be a multiple of four. To see this, [Mavrotheris's preprint on the even congruence](https://doi.org/10.5281/zenodo.22085830) together with quadratic reciprocity implies that the number of odd prime divisors congruent to 1 modulo 4 of any even primary pseudoperfect number is divisible by four. Explicitly, if N=2U and W counts the odd prime factors, the prior congruence gives U=1+2W modulo 16. Let K count the primes that are 3 modulo 4. Since U is 1+2W modulo 4, K and W have the same parity. Multiplying the Legendre symbol identities from the relations 2U/p congruent to −1 modulo p and using quadratic reciprocity gives the symbol of 2 at U as the sign with exponent K(K+1)/2. From the prior congruence U=1+2W modulo 8, this equals the sign with exponent W(W+1)/2; thus K is congruent to W modulo 4. Subtracting the counts for the two genuine solutions gives the restriction. For width five, in particular, patterns with two of the new primes 1 modulo 4 (if r is 3 modulo 4) or three (if r is 1 modulo 4) pass all finite tests but cannot give a genuine filling. This is not a refutation of Wang's five-prime hypothesis with unrestricted residue patterns.

**Sources and scope.** Wang's [§§5–6, 15 and 19–20](https://arxiv.org/html/2605.21518v1) gives the port algebra, the last-two criterion and a conditional five-prime iteration. [Sondow–MacMillan](https://arxiv.org/abs/1812.06566) treat one- and two-prime extensions. Searches for three-prime extension with quadratic reciprocity and the residue pattern did not find the specific restriction above. The obstruction does not decide whether any three-prime chain is infinite, and imposes no restriction on general solutions outside this construction.

## Prior-art and claim check, 2026-12-05

The exact target is the unrestricted infinitude question in Erdős–Graham, printed p. 40, not the congruence of Sondow–MacMillan or a restriction to inherited supports. A prime support's product is forced by reduction modulo each constituent prime. Continued from the [worker 20 audit](prior-art.md) and its recorded forward-citation, archive, institutional, and proof-repository checks. On this pass, both branch catalogues had no publication under #313, A054377, the title or Wang's identifier; the repo issues, PRs, research landing page and comments showed the released earlier claim and no competing current claim. The live source [status data](https://github.com/teorth/erdosproblems/blob/master/data/problems.yaml) marks #313 open and lists three posts. Direct access to the entry, proof-claim tab and forum was blocked in the web tool; indexed forum results gave Wang's finite example announcement, and the [specialist audit](https://erdosproblems.ai/wiki/problems/unit_fractions/E0313) recorded the original page, forum, proof-claim page, original monograph, and later sources. The original scan link also could not be reopened directly this pass; the prior audit and specialist transcription give the same printed page and quantifiers.

Checked a scan of the [Butske–Jaje–Mayernik theorem](https://www.ams.org/journals/mcom/2000-69-229/S0025-5718-99-01088-1/), limiting its exhaustive classification to eight factors. Wang v1 §§14, 19 and 20 gives finite examples, a prescribed conditional iteration, and no unconditional resolution. [Machacek](https://arxiv.org/abs/1706.01008) treats different denominators allowing prime powers. [Mavrotheris](https://doi.org/10.5281/zenodo.22085830) already proves the Sondow–MacMillan conditional progression modulo 288, but does not settle infinitude. The recent [interval bound](https://aixiv.online/abs/2612.00898), [odd restriction](https://aixiv.online/abs/2612.00374), [OEIS](https://oeis.org/A054377), and indexed follow-up searches do not give an exact resolution. Refreshed queries included the prime unit-fraction equation, Znám, Giuga and pseudoperfect variants, the authors of the main papers, and repository and preprint indexes. Direct DataCite, Semantic Scholar, OpenAlex, Hexagon and Palomar API queries were not readable via the web tool on this pass; the earlier audit records its broader successful baseline. No resolution was found in the sources reached, not a guarantee about inaccessible or unindexed material.
