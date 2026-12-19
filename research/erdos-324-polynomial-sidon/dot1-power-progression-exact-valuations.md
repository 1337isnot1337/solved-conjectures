# Exact mixed-difference valuations in power progressions

Partial for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). This revisits the pure-power construction from the [progression criterion](README.md). It replaces the earlier lower bound on collision height by exact valuations at primes dividing the progression modulus (apart from the shallow 2-adic case). It does not produce a modulus that avoids all collisions.

Let a<b<c<d be the primitive positive bases of a collision a^e+d^e=b^e+c^e with e≥2. Set h=b−a, l=c−a, and δ=b+c−a−d. Strict convexity gives 0<δ<h. Put s=a+h+l=d+δ and G=gcd(h,l,d−a). Then a is a unit at all primes dividing G, and all three of h,l,δ are multiples of G.

**Exact constraint.** If p|G and g=v_p(G), and either p is odd or g≥2, then

    v_p(δ) = v_p(h)+v_p(l)+v_p(e−1),
    aδ / ((e−1)hl) ≡ 1 (mod p^(g−1_{p=2})).

The quotient in the second line is a p-adic unit. In particular the valuation at an odd prime dividing the exponent e does not lose a factor of p, unlike the earlier Taylor bound.

## Proof

By the collision equation the mixed difference equals a first difference:

    f(s)−f(a+h)−f(a+l)+f(a) = f(s)−f(s−δ),   f(t)=t^e.

On the left the leading mixed term is e(e−1)a^(e−2)hl. Relative to this term, the term in h^j l^k, j,k≥1 and j+k≥3, has p-adic valuation at least

    (j+k−2)g − v_p(j!k!).

For odd p this is at least g: the degree-three term has unit factorial denominators, and at total degree m≥4, v_p(j!k!)≤(m−2)/(p−1)≤(m−2)/2. For p=2 it is at least g−1. Thus the mixed difference equals its leading term times a unit congruent to 1 to the displayed precision.

The first difference on the right has leading term e s^(e−1)δ. Using binom(e,j)/e = binom(e−1,j−1)/j, the relative valuation of a higher term is at least (j−1)v_p(δ)−v_p(j), which is at least g at odd p and g−1 for p=2. Here v_p(δ)≥g before any comparison. The valuations therefore agree exactly with those of the leading terms. On dividing the leading terms and using s≡a mod p^g one gets the second assertion.

## Consequences for the shape of any possible collision

Let M be any divisor of G that is odd or divisible by 4, and let n_M denote the part of an integer n supported on primes dividing M. Then

    δ_M = (hl(e−1))_M,   h/h_M > (l(e−1))_M.

Indeed δ≥δ_M and δ<h. Consequently no such collision has smallest adjacent outer gap h supported only on the primes of M (when M>1); the factors outside the modulus must also be large. For odd prime-power moduli p^g, this gives h>p^(2g+v_p(e−1)) even before including any extra p-powers in h and l.

Also, if q divides both h and l but not G, then q cannot divide a by primitivity and equality of powers. The ratio d/a mod q is a nontrivial e-th root of unity, so gcd(e,q−1)>1. For prime e this forces q≡1 mod e. This restricts the common factors of the two gaps even when they are not part of the progression modulus.

The companion script checked 79,560 exact leading-term congruences for constructed mixed and first differences. It makes no assertion about the existence of power collisions satisfying the new constraints.
