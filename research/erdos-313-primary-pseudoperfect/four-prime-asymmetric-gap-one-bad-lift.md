# One bad denominator at a gap prime: exact endpoint allocations

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This extends the [gap-prime denominator argument](four-prime-asymmetric-gap-prime-denominators.md) and the [split lift away from d](four-prime-asymmetric-balanced-split-lift.md). No infinitude conclusion is claimed.

Let l be an odd prime with e=v_l(d)>0. Suppose just one least coefficient denominator has l-part l^a. Write F=l^a q_1, G=q_2, H=q_3, D=t(t+d), and d=l^e delta. As in the earlier argument,
```
G+H = 0 mod l^e,
dGH-D(G+H) = 0 mod l^a,
F*[dGH-D(G+H)] = l^a*(1+DGH).
```
Evaluating the exact equation after dividing by l^a at either endpoint 0,-d proves F is a unit there. Consequently v_l(G)+v_l(H)=a-e at each endpoint, and a>=e.

If a-e<2e, at least one of the two valuations is below e and the sum congruence forces both to be equal. If a-e=2e, neither valuation can be below e for the same reason, so both are e. Thus **for a<=3e the two good endpoint valuations are both (a-e)/2**, and in particular a-e must be even.

## Blow up the two endpoints when a>3e

At 0, both G and H have constants divisible by l^e: if either valuation were below e they would both equal it, contradicting a-e>2e. Replace t by l^e z and put g=G(l^e z)/l^e, h=H(l^e z)/l^e, and Z=z(z+delta). Both g and h are integral coefficientwise at l; their quadratic coefficients vanish modulo l. Dividing the bracket congruence by l^(3e), with u=a-3e>0, gives
```
(delta*g-Z)*(delta*h-Z) = Z² mod l^u.
```
At each rescaled endpoint 0,-delta, the sum of the valuations of g,h is exactly u. The two factors are monic up to units and have degree two modulo l, each with leading coefficient -1. Their product is z²(z+delta)² in the residue field.

- If the reductions are complementary, they must be -z² and -(z+delta)² in some order. Hence g=z and h=-z-delta modulo l, or the swapped pair. At each endpoint one is a unit, so the other has valuation exactly u. The original endpoint valuations of G,H are **(a-2e,e) at one endpoint and (e,a-2e) at the other**.
- Otherwise both factors reduce to -Z. Over Z/l^u Z, factor each into two monic linear factors, keeping the roots near 0 separate from those near -delta. The product in each class is exactly z² or (z+delta)² by uniqueness of coprime monic factor lifting. Thus the two offsets in each class are opposites whose squares vanish modulo l^u. Evaluating at either endpoint gives valuation at least ceil(u/2) for each of g,h. Their sum is exactly u, so u is even and both have valuation u/2. Hence at both original endpoints the valuations are **((a-e)/2,(a-e)/2)**.

This gives a cutoff-free dichotomy for every gap prime appearing in exactly one coefficient denominator. If its exponent in the excess M is odd, the allocation can only be complementary and that exponent must exceed 2e. For v_l(M)=2 it recovers the balanced split, but the argument also covers all higher exponents. A complementary allocation is only a necessary local shape; none is claimed realizable in an even-seed rational template.
