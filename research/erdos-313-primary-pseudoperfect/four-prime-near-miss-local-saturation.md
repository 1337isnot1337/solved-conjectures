# Local saturation of the terminal-defect sieve

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). Work at the [near-miss port](four-prime-near-miss-three-prime-divisor-inversion.md), with V=437643206742, h=1889. This gives a complete local compatibility test at a single prime, and extends a bounded exclusion, not the whole three-prime branch.

For given c, put U=Va, j=ha−V and write b=(U+c)/j, s=(Ub+1)/c when those denominators are nonzero locally. Seek three local units a,b,s with integral intermediate values and the exact port identities. In the statements below p-adic compatibility does not assert that the local choices at different primes come from the same integer a.

## A prime not dividing c

If p divides V then h is a unit and every unit c works: take a=1, solve for the unit b and then the unit s. If p does not divide V, the prohibited a residues for the simple construction are roots of

    a,  ha−V,  Va+c,  V²a²+(Vc+h)a−V.

The sum of the degrees is five and the last leading coefficient is a unit. For p≥7 at least one residue remains; lift it arbitrarily and compute b,s by unit division. So for any prime p≥7 **no additional unit residue c can be excluded at any p-adic precision** by existence of a,b,s. The conclusion includes p|h, where ha−V is constant modulo p and nonzero.

At this port p=3 divides V and imposes no extra unit restriction. At 5 we have V=2,h=4 modulo 5. Directly checking a=1,2,3,4 in jb=Va+c and cs=Vab+1 with all a,b,s units excludes c=2 mod 5; c=1,3,4 have witnesses with j a unit (respectively a=1,2,1), so lift at every precision. The case c=0 at 5 already fails the discriminant test (Δ=3 mod 5). At 2 unit c is locally allowed by the p|V case; the independent global Jacobi argument still requires c≡1 mod 4.

## A prime dividing c

A prime dividing V is impossible. Otherwise p is odd and let e=v_p(c)>0, μ=c/p^e, Δ=h²+4V³, and v=v_p(Δ). The earlier square criterion for Δ mod p^e is necessary. Except for one class below, it is also sufficient for choosing local units a,b,s, rather than just a square root.

Indeed put w=2V²a+h and G=V²a²+ha−V, so 4V²G=w²−Δ. When G=0 mod p, a is a unit (since p does not divide V), and j=−U² mod p is a unit. Then b is a unit and s is a unit exactly when

    (w²−Δ)/p^e ≠ −4V² μ U (mod p).

When p does not divide Δ, any root modulo p^e lifts with one freely adjustable next digit of w, so it can avoid the one forbidden value. If p divides Δ, then w=0 mod p, h is a unit, and the right side equals 2Vhμ mod p. This is nonzero.
- For e<v, choose w=0, making the left side zero mod p.
- For e=v even, choose w=0 or w=p^(e/2); these give different left-hand residues, so one works.
- For e>v allowed by the square criterion, the criterion lifts to a square root of Δ in Z_p, giving quotient zero.
- For e=v odd, every allowed w is divisible by p^((e+1)/2), so the left-hand residue is forced to be −Δ/p^e. Thus precisely the class −Δ/p^e = 2Vhμ mod p must be excluded.

For c≤400,001, the only prime factor of Δ in range is 523, of valuation one (trial divisions). The exceptional class then requires c/523≡344 mod 523 at valuation one. No c in the scanned range lies in that class while satisfying c≡1 mod 4. Hence no extra exclusions from this last branch are needed for the bounded test.

## Bounded search with these filters

The [earlier certified scan](four-prime-near-miss-terminal-discriminant-sieve.md) was extended to c≤400,001, with the additional filter c≠2 mod 5. Of 55,788 choices in the original gcd and mod-4 classes, 10,548 passed the two filters. Certified full factorizations of V²+h c for those choices give 199,988 divisor checks; 57 satisfy the j bound and first congruence, and only one passes the second divisibility. It is the same c=1 composite-first-candidate case from the earlier scan.

The hosted computation used exact integer arithmetic with trial division, Brent's factor search and recursively checked Pocklington certificates, certifying 43,719 distinct nontrivial primes including dependency primes. To reproduce using the prior code, set the terminal bound to 400,001, skip c=2 mod 5 after the gcd check, and use the same square-supported test and certified factorization. The final assertion on the hits is unchanged; the three counters after sieving should be [10548,199988,57].

This larger exclusion and the local saturation lemma do not resolve the unbounded integer compatibility of the different prime conditions.
