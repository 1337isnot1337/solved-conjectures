# A finite gap sieve for two quartic terminal candidates

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This treats the degree pattern (1,2,4,4) of the [rational-function extension route](four-prime-rational-shape.md), at an even seed. It is not a result about infinitude.

Let the first polynomial be t+d, write D=t(t+d), and let q=(D+h)/d be the unique quadratic, with rational polynomials r,s of degree four as the other candidates. Assume there is an even positive integer seed t at which the four candidates are distinct odd primes coprime to t. Then d,h are positive odd integers, gcd(t,d)=1, and gcd(D,h)=1 at the seed, because h=dq−D and q is coprime to D. In particular gcd(d,h)=1 and h≡−t² (mod d). The normalized identity gives

    (hr−D(D+h))(hs−D(D+h))=D²(D+h)²+hd².

Thus the degree-eight polynomial on the right must be reducible over Q: its two displayed factors have degree at most four and neither can be constant. Put K=Q(sqrt(−h)), X=2t+d. For a root of the conjugate factor D(D+h)+d sqrt(−h), its field over Q contains K, since D(D+h) evaluated at that root recovers −d sqrt(−h). Therefore reducibility over Q of the degree-eight norm requires reducibility over K of the monic even quartic

    X⁴+(4h−2d²)X²+d²(d²−4h)+16d sqrt(−h).

There are two ways it can split: factors quadratic in X with no linear terms, or a pair (X²+AX+B)(X²−AX+B), A≠0. In fact any linear factor pairs with its reflected root, since zero is not a root, so a quadratic times quadratic factorization is always available. If their linear terms are nonzero, the vanished cubic and linear coefficients force the displayed pair.

## Factors with no linear terms are impossible

In this case the quadratic in D splits over K; the norm of its discriminant requires h⁴+16hd² to be an integer square. Here is the parity and coprimality obstruction (also applicable to the quadratic factor in the degree pattern (1,2,4,6)). The two odd factors h and h³+16d² are coprime, so h=l² and h³+16d²=L². The coprime positive integers (L+l³)/2 and (L−l³)/2 have product 4d², hence they are squares v² and w². Then (v+w)(v−w)=l³. The two factors are odd and coprime, so v+w=f³ and v−w=g³ for coprime odd positive f,g. Thus f²+fg+g² and f²−fg+g² respectively divide 2v and 2w. One is 3 (mod 4), so some p≡3 (mod 4) divides vw=2d. But h=l² and h≡−t² (mod d) with t and h units modulo p rule this out.

## The other split forces a square first gap

Write B=y+z sqrt(−h). Comparing the constant term gives yz=8d and

    y²(d⁴−y²)=4d²h(y²−16).

Here y² is rational and solves a monic integer quadratic, so y is an integer (and nonzero). For p dividing the odd d, write e=v_p(d) and s=v_p(y). First p divides y from the equation mod p. Then y²−16 is a unit, so the right side has valuation 2e. If s≥2e the left side has valuation at least 8e, impossible. Otherwise its valuation is 4s. Hence s=e/2. Consequently d=a², y=aY, gcd(Y,d)=1. Dividing the identity by d² gives Y⁴≡64h (mod p) for every p|d. Together with h≡−t² this requires all prime factors of a to be 1 (mod 4).

The equation becomes

    h=Y²(d³−Y²)/(4(dY²−16)).

The denominator cannot vanish: then y²=16 forces d⁴=16, impossible for odd d. If Y is odd, d is an odd square and d³−Y²≡0 (mod 8); the displayed h cannot be odd. If v2(Y)=1, the right side has negative valuation −2; if v2(Y)=2, its numerator has valuation 4 and its denominator has valuation at least 9. If v2(Y)≥3, its valuation is 2v2(Y)−6. Thus Y=8u up to sign for a positive odd u. We obtain

    h=u² H,    H=(d³−64u²)/(4du²−1),    4du²−1 | d⁴−16.

Indeed 4du²−1 is coprime to u and d, and multiplying the numerator defining H by d gives residue d⁴−16. Positivity requires 64u²<d³. This also eliminates d=1. One further necessary check: since A²=2B+2d²−4h, its norm must be a square, so (±8au+d²−2h)²+dH must be a square for at least one choice of sign. This norm check is not claimed sufficient.

## Exact bounded test

For odd a≤1500, restricted to prime factors 1 (mod 4), all 180 eligible a>1 were tested. The 230,508 nontrivial divisors of d⁴−16 in total gave **no** candidate u satisfying the necessary shape, before the extra norm check. The following reproduces this finite test with integer arithmetic:

~~~python
from collections import Counter
from math import isqrt

def factor(n):
    out = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] += 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out[n] += 1
    return out

counts = [0, 0, 0]
for a in range(5, 1501, 2):
    if any(p % 4 != 1 for p in factor(a)):
        continue
    counts[0] += 1
    d = a*a
    factors = sum((factor(x) for x in
                   (d-2, d+2, d-2*a+2, d+2*a+2)), Counter())
    ds = [1]
    for p, e in factors.items():
        ds = [v*p**j for v in ds for j in range(e+1)]
    for v in ds:
        if v == 1:
            continue
        counts[1] += 1
        w = isqrt(v+1)
        if w*w != v+1 or w % (2*a):
            continue
        u = w//(2*a)
        if u % 2 and 64*u*u < d**3:
            assert (d**3-64*u*u) % v == 0
            counts[2] += 1
assert counts == [180, 230508, 0]
~~~

The divisor factorization used is (a²−2)(a²+2)(a²−2a+2)(a²+2a+2). This rules out this polynomial degree pattern for even coprime prime specializations with d≤2,250,000. The divisor condition at unbounded a is unresolved; even finding a candidate would leave the square-in-K, rational scaling, primality, and global iteration checks. It does not rule out extensions at isolated seeds outside this rational identity shape.
