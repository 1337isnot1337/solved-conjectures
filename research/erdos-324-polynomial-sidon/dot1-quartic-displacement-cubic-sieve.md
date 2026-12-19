# Exact cubic-congruence sieve on the signed displacement

Partial for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). For every fixed reduced cube gap ratio of the quartic f(x)=x⁴+2x, positive signed displacements k of genuine collisions lie in an explicitly described multiplicative set of size asymptotic to c(u,v) H/(log H)^(1/3) up to H. The asymptotic counts the sieve survivors, not collisions.

## Exact local sieve for the divisor condition

Use [the signed complement](dot1-quartic-signed-complement.md), kT=2(Qz³−CD²). Write A₀=2Q and B₀=2CD². Define k as admissible in this note if A₀z³≡B₀ mod k has an integer solution; this discards a candidate before testing square scale or midpoint integrality. By CRT it suffices to determine the largest allowed exponent L_p at each prime, including L_p=∞. Let α=v_p(A₀), β=v_p(B₀), a=A₀/p^α, b=B₀/p^β.

- If α>β then L_p=β, by comparing valuations.
- If α≤β, every t≤β is possible (choose z=0). For t>β, the condition forces 3v_p(z)=β−α, so L_p=β if 3∤β−α. Otherwise write z=p^((β−α)/3)y: the remaining condition is a y³≡b mod p^(t−β).
- For p≠3, a unit root modulo p lifts by the derivative; hence L_p is ∞ if b/a is a cube modulo p, and β otherwise.
- For p=3 in the last unit case, every unit is a cube mod 3, and the unit cubes mod 9 are ±1. These classes lift to every power: once y³ matches mod 3^j, j≥2, incrementing y by c·3^(j−1) permits each correction mod 3^(j+1). Thus L_3=∞ if b≡±a mod 9 and β+1 otherwise.

## The fraction CD²/Q is never a rational cube

Substitution and the difference-of-powers factorization give

    CD²/Q = 4D³/H₀,
    H₀ = (u³+v³)(u⁶+v⁶)(u¹²+v¹²).

If u,v have opposite parities then H₀/4 has 2-adic valuation −2 and is not a cube. Otherwise they are both odd. The odd part of u¹²+v¹² is coprime to both preceding factors: a common odd prime would give u¹²=v¹² and u¹²=−v¹² modulo that prime, impossible for coprime u,v. Also v₂(u¹²+v¹²)=1. If H₀/4 were a rational cube it would follow that (u¹²+v¹²)/2 is an integer cube. This is a nontrivial positive solution to x³+y³=2w³ with x=u⁴ and y=v⁴, excluded by Euler's classical theorem (see [Darmon–Granville, §2.1](https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/pub12.pdf#page=8)).

## Density of the sieve survivors

For primes p∤6QCD the sole restriction is that X³−CD²/Q have a root modulo p. The cubic is irreducible by the preceding argument and has nonsquare discriminant −27(CD²/Q)², so its Galois group is S₃. Outside the finite set of primes dividing 6QCD, the bad primes are exactly those of 3-cycle Frobenius, a class of size 2 in S₃. Their prime density is 1/3 by Chebotarev. Let

    M = lim_(H→∞) (log H)^(1/3) ∏_(p≤H, good-reduction bad prime) (1−1/p).

This exists and is positive by the [Mertens theorem for Chebotarev sets](https://arxiv.org/abs/2103.14747). The indicator of congruence admissibility is multiplicative, is in [0,1], and has prime mean 2/3 by Chebotarev. [Wirsing's mean-value theorem](https://projecteuclid.org/journals/functiones-et-approximatio-commentarii-mathematici/volume-35/issue-none/On-some-arithmetical-multiplicative-functions/10.7169/facm/1229442625.pdf#page=1) now gives the stated asymptotic, with

    c(u,v) = e^(γ/3) M / Γ(2/3) · ∏_(p|6QCD, L_p finite) (1−p^(−L_p−1)).

Indeed the full Euler product of factors (1−1/p)^−1 contributes e^γ log H; deletion of the 3-cycle factors and truncation of the finitely many bad-reduction factors give the displayed constant.

The companion script matched the cutoffs against 4,360 directly enumerated congruences. For k≤1,000,000 the exact survivor counts for (u,v)=(3,1),(5,3),(7,1) were 451,191, 473,000 and 465,654. The asymptotic has a fixed-ratio constant; it is not a sieve uniform in u,v.
