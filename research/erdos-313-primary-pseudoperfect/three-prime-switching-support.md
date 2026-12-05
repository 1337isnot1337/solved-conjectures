# Switching the denominator prime in first-gap-five recipes

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313). Write T=t(t+5), V_h=T(T+h)/5 and G_h=V_h(V_h+1)/h for the [exact three-prime recipes](three-prime-rational-recipes.md). This extends the [fixed-denominator-prime checkpoint](three-prime-adaptive-prime-powers.md) to some menus in which the denominator prime can change.

There are infinite increasing lists of primes p_i, all 1 modulo 20, with the following properties.

1. Let h at each step be any finite product of powers of the listed primes, including 1. In an integral orbit, the least prime dividing h is nondecreasing, with h=1 interpreted as having least prime infinity. In particular no positive step can follow the first h=1 step in such an orbit.
2. If h is required to be either 1 or a power of one prime from any fixed finite sublist, the starting integers permitting infinite integral/unit iteration have natural density zero. The choices of prime and of exponent are adaptive and the exponents are unbounded.
3. One may prescribe any positive integers N_i and arrange that a phase using p_i as the least prime of h, with total p_i exponent at least N_i, starts in at most 2 times 3^(N_i−1) residue classes mod p_i^(N_i). This last assertion permits arbitrary products involving the later primes, not just prime powers, and applies even for the infinite list.

All claims refer to the restricted recipes. They do not settle the infinitude of primary pseudoperfect numbers.

## Building the list

Let A(t)=T squared plus 5, and let C(t)=A(G_1(t)). In the preceding note a Frobenius conjugacy class in the splitting field K of A, C and the twentieth cyclotomic polynomial gives positive-density primes p for which A has exactly two simple roots and C has no root modulo p. These primes are 1 modulo 20 and unramified in K. Having chosen a finite initial list of such primes, let M be the product of their prescribed powers p_i^(N_i). The intersection of K and the field of M-th roots of unity is rational: the latter extension is unramified away from primes dividing M, whereas K is unramified at every prime dividing M. More concretely, the inertia groups at these primes generate the cyclotomic Galois group, so every subfield of the cyclotomic field unramified at all of them lies in their joint fixed field. These two Galois fields are thus linearly disjoint. Apply the [same Chebotarev theorem](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf) to the old conjugacy class on K and the identity on the new cyclotomic field. This chooses the next prime arbitrarily large and 1 modulo all prescribed powers. Iterating gives the required list. For the simplest congruence N_1=1, a concrete first pair is 9941 and 596461; the latter is 1 modulo 20 times 9941, A has roots 88902 and 507554, and C has no root there.

## Why the least denominator prime cannot decrease

If a step uses parameter h divisible by p_i, integrality demands A(t)=0 modulo p_i, since the numerator requires V_h=−1 rather than zero in order to make s=(V_h+1)/h integral. If the previous parameter has only primes later in the list, or is 1, it is 1 modulo p_i. Its successor is G_1(t_previous) modulo p_i, which cannot be an A-root because C has no root. Apply this to any putative descent of the least-prime index. No assumption on the largest prime or the number of distinct primes in one parameter is required.

## Uniform thinning of a mixed-support phase

Fix p=p_i and N=N_i. Write h=p^e u with e positive in the phase and with u composed of later primes. Since u=1 modulo p^N, the numerator V_h(V_h+1) agrees modulo p^(e+N) with the same numerator for h=p^e. Dividing by p^e and then by the unit u shows that the two maps agree modulo p^N wherever integral at p, and have identical integrality domains there. For the local inverse count at precision at most N, therefore, one may replace every parameter by p^e. For a fixed present exponent e below the remaining precision j, specifying a successor mod p^(j−e) leaves at most one input class mod p^j on each of the two simple A-roots. All exponents e at least j share the same two divisibility classes modulo p^j, because the numerator reduces to its h=0 version. Starting at j=1 and applying the recursion in the preceding note gives 2 times 3^(N−1) classes that cover all phase starts attaining total exponent N. These bounds hold jointly over every possible choice of later-prime factors. This does not give a limit as N goes to infinity for one fixed list: changing the prescribed N generally changes the later primes.

## Zero density for a finite menu of prime powers

For a fixed finite sublist, the phase for each prime p, if present, uses only powers of that prime (not products), and phases follow the increasing prime order. For any threshold n, those phases whose total exponent reaches n have input seeds in at most 2 times 3^(n−1) residue classes mod p^n. Here n is unrestricted, since the phase has no other-prime factors.

To pass this cover backward through a fixed finite itinerary F at earlier primes, observe that F is a nonconstant polynomial over the p-adic integers: its denominators use only 5 and primes preceding p. The inverse images of congruence unions whose p-adic measures tend to zero also have measures tending to zero. Indeed F' has finitely many roots. Outside neighborhoods of those roots of total measure arbitrarily small, compactness gives finitely many balls on which F is a bijection to its image ball and scales normalized measure by a fixed nonzero factor. For a ball written x+p^n times the p-adic integers, take n larger than the valuation v of F'(x). Factoring p^(n+v) from the nonconstant terms gives a polynomial in the ball coordinate with unit linear coefficient and all higher coefficients divisible by p; lifting one digit at a time proves the assertion. Intersecting with integer seeds, every finite congruence cover and its polynomial inverse image have natural density equal to their corresponding normalized measures.

Given a positive density budget delta, handle phases in order. At every branch with a fixed earlier itinerary, choose its threshold n large enough that the pullback of the high-exponent cover consumes only its assigned share of the budget. If a phase stays below n, it has finitely many possible exponent lists, including the empty list; recurse on the finitely many resulting fixed prefixes, assigning budgets to keep their total at most delta. There are only finitely many support primes, so the process has finite depth and ends with finitely many full finite prefixes followed by h=1 forever. Each of these prescribed itineraries has O(X^alpha) starting seeds, alpha=log 2/log 5, by the mod-5 inverse count in the preceding note: all parameters are 1 modulo 5, so that argument applies directly to the integer seed, including the entire prefix. The result has upper density at most delta, and delta was arbitrary. This density proof does not extend by taking a union over growing finite sublists, since the thresholds and bounds are not uniform.

## Finite verification

```python
from math import isqrt

for p, roots in [(9941, [2328, 7608]), (596461, [88902, 507554])]:
    assert p % 20 == 1 and all(p % d for d in range(2, isqrt(p)+1))
    inv5 = pow(5, -1, p)
    def T(t):
        return t * (t + 5) % p
    def A(t):
        return (T(t)**2 + 5) % p
    def G(t):
        s = T(t)
        v = s * (s+1) * inv5 % p
        return v * (v+1) % p
    assert [t for t in range(p) if A(t) == 0] == roots
    assert all((2*t+5) % p for t in roots)
    assert not any(A(G(t)) == 0 for t in range(p))
assert 596461 % 9941 == 1
```

The remaining problem even for these recipes is to control arbitrary mixed supports at all depths, or produce one genuinely prime orbit. In the original question neither the first gap nor this form of extension is imposed.
