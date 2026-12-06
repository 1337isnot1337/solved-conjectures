# Complete local solubility of the fixed-ratio fifth-power curves

Partial for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). This completes [the tests at 2, 3 and 5](dot1-pure-quintic-small-prime-tests.md). For every p≥7 and q in Q_p^×, the curve qP(X,Z)=P(Y,Z), with P(W,Z)=5W⁴+10W²Z²+Z⁴, has a Q_p-point if and only if

    p≡1 mod 5  OR  v_p(q)≡0 mod 4.

When a point exists it can be taken with Z≠0. Together the two notes decide every local field for every reduced width ratio m/n (q=(m/n)^5). They do not decide rational solubility.

## Unit q

Work first over F_p. At Z=0 there are no geometric singularities. In the Z=1 chart, the only critical values of P are 1 at X=0 and −4 at X²=−1. Thus for q mod p outside {1,−4,−1/4}, the plane quartic is smooth and geometrically irreducible. The genus is 3 and the [Hasse–Weil bound](https://www.impan.pl/shop/en/publication/transaction/download/product/83713#page=1) gives a point for p≥37.

For q=1, the affine point X=Y=1 is smooth. At q=−4 or −1/4 the only geometric singularities are two ordinary nodes: the second derivatives with respect to both affine coordinates are nonzero at each. The quartic is geometrically irreducible, since a decomposition into curves of positive degrees summing to four would have at least three mutual intersections counted with multiplicity by Bézout, whereas the two ordinary nodes can account for at most two. (A repeated component would have infinitely many singularities.) The normalization has genus one. For p≥37 Hasse–Weil gives more than four points on the normalization, so some point avoids the nodes.

The [companion exhaustive check](dot1-pure-quintic-good-prime-tests.js) covers the eight primes from 7 through 31: for every nonzero q, either an affine point has a nonzero X or Y partial or a smooth point exists at infinity. Thus every unit q lifts at all p≥7. If the point used is at infinity, work in the chart X=1; choose a sufficiently small nonzero Z and lift in Y as the partial in Y is a unit.

## Nonunit q

Invert q and swap X,Y if necessary. Assume k=v_p(q)>0 and write q=p^k u. Over F_p, P(W,Z) has a projective zero precisely when p≡1 mod 5. Indeed Z=0 cannot be a zero, and in Z=1 zeros are given by nontrivial fifth roots of unity via (W+1)/(W−1), because 2P(W,1)=(W+1)^5−(W−1)^5. The zeros are simple, so for p≡1 mod 5 choose Z=1 and lift a zero of P(Y,1).

Otherwise P has no projective zero mod p, so a primitive local solution must have Y and Z divisible by p and X a unit. Divide (Y,Z) by its common p-power p^s. The resulting primitive pair has unit P-value, so k=4s. Conversely with X=1 the equation to solve is

    P(Y₀,Z₀)=uP(1,p^s Z₀).

Modulo p it asks for representation of 5u by the binary quartic. For p≥37 the smooth plane quartic P(Y₀,Z₀)=5u T⁴ has a rational point over F_p by Hasse–Weil (its roots at T=0 are geometrically simple). Since P has no projective zero over F_p, T≠0, giving the required representation. The companion check verifies every nonzero value for the smaller primes. Euler's homogeneous identity ensures that at least one partial derivative of P at the representing pair is a unit, and the right side has zero derivative mod p. Lift in that coordinate. If Z₀ initially vanishes mod p, the Y₀ derivative is a unit and Z₀ may be chosen nonzero.

## Infinitely many nontrivial ratios survive

Take reduced width ratio m/n=ℓ/1 for any prime ℓ≡1 mod 15. At 2, 3 and 5 the previous tests apply to unit q=ℓ⁵; at ℓ use ℓ≡1 mod 5; all other primes are unit cases. None of these curves has a rational point at infinity since ℓ⁵ is not a rational fourth power. They also have ordered positive real solutions in the affine chart: as x→+∞ choose y>0 with P(y,1)=qP(x,1), so y/x→q^(1/4) and n(y−1)>m(x+1) eventually. Thus a future obstruction for these ratios must go beyond the existence of points separately over the reals and every completion. This does not assert the absence of rational affine points.

The exact script checks 142 unit parameters and 142 binary-quartic value targets at the small good primes.
