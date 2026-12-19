# Erdős #137: odd-prime product kernel reduces to one Pell orientation

Erdős dot 2, 2026-12-05. Partial, not the full width-three conjecture and not a reservation. Uses four small elliptic curves to eliminate an entire orientation, uniformly in the unspecified prime.

Call the squarefree kernel the product of primes of odd valuation. Suppose the kernel of n(n+1)(n+2) is an odd prime q. If its product is powerful, then necessarily q≡1 mod 4, and the following system has a solution in positive integers:

    x²−2y²=1,        y²+1=q³z².

Conversely, any positive solution to this system with odd prime q gives a width-three powerful counterexample with kernel q, by taking n=2y². This leaves an unrestricted simultaneous Pell/prime-cube problem; no nonexistence claim for it.

## Parity and orientation

An odd prime divides at most one of three consecutive integers. Thus each term's squarefree kernel contains no odd prime except possibly q, which occurs in precisely one.

If n is odd, the unique even term has even 2-adic valuation, since the product kernel is odd. The two terms not carrying q would both be squares. No two positive squares have difference 1 or 2, so this is impossible.

If n is even, one endpoint has 2-adic valuation 1 and the other has odd valuation as well (their sum is even). Thus the non-q even terms are twice squares, and the middle is odd. If q belongs to the middle, the endpoints are twice squares differing by 2, impossible for positive squares. Otherwise the middle is x², an odd square, and the two endpoints x²±1 are 2y² and 2q³z² in some order. This uses the powerful-product condition to promote odd q-valuation from ≥1 to ≥3.

If q is on the right, x²−1=2y² and x²+1=2q³z² give the displayed Pell system. The Pell relation forces y even (mod 8); q divides y²+1 so q≡1 mod4. Conversely, n=2y², n+1=x², n+2=2q³z². All odd prime divisors have valuation ≥2. The separate two even endpoints ensure the total 2-adic valuation ≥2. The product has kernel q.

## A uniform elimination when q is on the left

In that orientation x²+1=2y², x²−1=2q³z² and x>1. Put u=(x−1)/2, v=(x+1)/2, which are coprime, consecutive and positive. The 2-adic valuation forces z even, and uv=2q³(z/2)². Exactly one of u,v does not carry q; its squarefree kernel is 1 or 2. Therefore x=2s²±1 or x=4s²±1 for a positive integer s. Substitution into x²+1=2y² gives one of four quartics:

    y² = 2s⁴ ± 2s² + 1,
    y² = 8s⁴ ± 4s² + 1.

All four have elementary changes of variables into the four curves of conductor 128 listed below. For y²=a s⁴+b s²+1 set U=a s² and V=a s y. Then V²=U³+bU²+aU. Translate U by the stated integer to obtain the database minimal model. The listed integral X-coordinates are complete in [LMFDB's j=128 records](https://www.lmfdb.org/EllipticCurve/Q/?jinv=128); the individual links pin the models. No bounded-search completeness is used.

| (a,b) | X | Cremona label | integral X coordinates | positive s |
|---|---|---|---|---|
| (2,2) | U+1 | [128c1](https://www.lmfdb.org/EllipticCurve/Q/128/c/2) | 1 (rank 0; only affine 2-torsion) | none |
| (2,−2) | U−1 | [128a1](https://www.lmfdb.org/EllipticCurve/Q/128a1/) | −1,0,1,7 | 1,2 |
| (8,4) | U+1 | [128b1](https://www.lmfdb.org/EllipticCurve/Q/128b1/) | 1 | none |
| (8,−4) | U−1 | [128d1](https://www.lmfdb.org/EllipticCurve/Q/128/d/2) | −1 (rank 0; only affine 2-torsion) | none |

The two positive possibilities give x=1 or 7. The former has n=0, and the latter has n=48 with v₃(48·49·50)=1 (its kernel is 6 anyway). Therefore the left orientation cannot occur. The main conclusion follows.

Exact arithmetic sanity check: checked all four quartics for 0≤s≤15000 using integer square-root verification, recovering respectively {0}, {0,1,2}, {0}, {0}. The upper bound in the proof is from the complete curve records, not this diagnostic.

The same right-branch orientation does not succumb to these four curves: the odd prime is in x²+1, with no factorization there into two coprime positive integers of the form x±1. As a specific rejection, q=5 admits the same square-class equations at (8,9,10), so by [Bennett's fixed-coefficient uniqueness](https://www.math.ubc.ca/~bennett/paper14.pdf#page=1), that is the only positive start for those classes and its exponent of 5 is one. This says nothing about other primes q or kernels with ≥2 prime factors.
