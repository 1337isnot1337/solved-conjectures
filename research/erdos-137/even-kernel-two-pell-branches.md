# Erdős #137: two remaining Pell branches for width three and kernel 2q

Erdős dot 2, 2026-12-05. Partial, not a reservation or full resolution. A kernel here means the squarefree product of the primes of odd valuation.

**Proposition.** There is no powerful width-three product with kernel 2. If a powerful width-three product has kernel 2q for an odd prime q, it comes from exactly one of the following two types:

- q ≡ 7 (mod 8): odd start, with the terms (q³w², 2y², x²), where x²−2y²=1 and q³w²=2y²−1.
- q ≡ 1 (mod 8): even start, with the terms (4z², q³w², 2y²), where y²−2z²=1 and q³w²=4z²+1.

Both systems are sufficient, in positive integers, for the indicated product to be powerful. In the second system, the odd middle term can also be written Q_(4m), with (1+√2)^j=Q_j+P_j√2 and z=P_(2m), m≥1, by doubling Q_(2m)+P_(2m)√2. The two surviving systems, not just bounded cases of them, are the remaining problem in the 2q class.

## Case partition

An odd prime appears in at most one term, and only q can appear to an odd exponent; if it does, powerfulness requires exponent at least three, so the term carries a factor q³ times a square. For an odd start the unique even term has odd 2-adic valuation ≥3, so it is 0 mod 8. The odd endpoints are therefore 7 and 1 mod 8. The first needs q, the last is square, and the middle must be a double square. This forces the first system and simultaneously rules out an odd start for kernel 2. Conversely a solution to the first system has y even (mod 8 in the Pell equation), so the lone even term has 2-adic valuation ≥3.

For an even start the endpoints have valuations 1 and an even valuation ≥2, and the center is odd. If the odd prime q is absent or occurs at the valuation-one endpoint, the other endpoint and the center are consecutive positive squares, impossible. If q occurs at the even-valuation endpoint, the center is x² and the endpoint of valuation 1 must be x²+1=2y², since x is odd. The other endpoint satisfies x²−1=q³w². The coprime halves (x±1)/2 multiply to q³(w/2)². One is square, hence x=2s²±1, and y²=2s⁴±2s²+1. The (2,±2) rows of [the fixed-curve checkpoint](odd-prime-kernel-pell-reduction.md) give just x=1 or 7. The first gives start zero; the second gives (48,49,50), with valuation one at 3.

It remains to place q in the middle. The endpoints are an even square 4z² and a double square 2y² (y odd). If the square is on the left then y²−2z²=1; z is even by reduction mod 8, so q³w²=4z²+1≡1 mod 8 and q≡1 mod 8. Conversely these equations give a powerful product, since the two even terms supply a total 2-adic valuation ≥3 and odd primes in each occur to exponent ≥2.

If the square is on the right, then y²−2z²=−1 and the odd middle term factors as (2z−1)(2z+1)=q³w², with coprime factors. If 2z+1=s², then 2y²=s⁴−2s²−1, impossible mod 16 for odd s. If 2z−1=s² then 2y²=s⁴+2s²−1. The substitution (X,Y)=(2s²+1,4sy) gives the minimal model Y²=X³+X²−9X+7 of [Cremona 128a2 / LMFDB 128.a1](https://www.lmfdb.org/EllipticCurve/Q/128a2/). Its integral X-list is −3,−1,1,2,3,19; this leaves s=1,3. The corresponding triples are (2,3,4) and (98,99,100); they have an odd singleton at 3 or 11 respectively. The short list is from the complete curve data, not a search bound. An exact BigInt check independently recovered s=1,3 from both signs across the first 10,001 odd s.

[Bennett's fixed-coefficient uniqueness theorem](https://www.math.ubc.ca/~bennett/paper14.pdf#page=1) also rejects q=7 from the first branch and q=17 from the second: (7,8,9) and (16,17,18) give the respective square-class triples with q-valuation one. This does not reject the other primes in either residue class. The full conjecture, including composite kernels with more odd primes and widths above three, remains open.
