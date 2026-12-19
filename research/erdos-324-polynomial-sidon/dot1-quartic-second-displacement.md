# A strict improvement over the quartic B^(3/2) bound

Partial work for [Erdős #324](https://www.erdosproblems.com/324), [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202). For f(x)=x⁴+2x and any fixed cube gap ratio (u/v)³, the doubled smaller midpoint of a collision is **o(B^(3/2))** as the common scale B tends to infinity. In particular no sequence can saturate the exponent bound up to a fixed positive constant. This is not a uniform quantitative saving and does not exclude all collisions.

## The bounded second displacement

Use the [prior cube-ratio notation](dot1-quartic-cube-ratio-divisor.md): U=uX, z=vY−uX>0, D=u⁸−v⁸, S=u⁸+v⁸, Q=u¹⁶+u⁸v⁸+v¹⁶, and C=4(u³−v³). As a quadratic equation for U the collision is

```math
3zU^2+(3z^2-DB^2)U+z^3+B^2v^8z-C=0.
```

Its discriminant is the integer square W², where W is the absolute value of 6zU+3z²−DB², and satisfies

```math
W^2=D^2B^4-6SB^2z^2-3z^4+12Cz.
```

Suppose X≥ε B^(3/2) on a sequence with B→∞. The earlier bounds X≪z³ and z≪B²/X imply z is bounded above and below by positive multiples of B^(1/2). Put A=D²B²−3Sz². The exact factorization is

```math
(A-DW)(A+DW)=12z(Qz^3-CD^2).
```

For large B the right side is positive and A≍B². Thus k=A−DW is a positive bounded integer, since k≤12z(Qz³−CD²)/A. After passing to a subsequence with fixed k the equality becomes

```math
2D^2 k B^2=G_k(z),\quad
G_k(z)=12Qz^4+6Skz^2-12CD^2z+k^2.
```

It suffices to prove that G_k is squarefree for every positive integer k. Its smooth affine model then has genus one and Siegel's theorem gives finitely many integral pairs (z,B), contrary to the sequence.

## The quartic is squarefree

At a repeated root z₀, one has z₀≠0 and CD²=4Qz₀³+Skz₀. Substitution into G_k(z₀)=0, with t=k/z₀², gives

```math
t^2-6St-36Q=0,\qquad
(CD^2)^2/k^3=(4Q+St)^2/t^3.
```

If the quadratic is irreducible over Q, its two roots are real with opposite signs. Conjugation would make the same positive rational number on the left equal a nonpositive number on the right. Thus a repeated root requires S²+4Q=4S²+D² to be a rational square. This last possibility is excluded below.

## Rank-zero certificate for the radical obstruction

Put r=(u/v)^4. The square condition would give a rational point on w²=5r⁴+6r²+5. The substitutions x=5r² and y=5rw give a point on

```math
E:y^2=x^3+6x^2+25x
```

with x>5. We show that no such rational point exists. In standard 2-isogeny descent at (0,0), the isogenous model is E': y²=x³−12x²−64x and the rank is determined by 2^(rank+2)=|im α| |im α'| (e.g. [descent formulas (2.2)–(2.4)](https://arxiv.org/abs/2611.31473)). The possible squarefree classes on E are ±1,±5; its quadratic factor is strictly positive, so only 1 and 5 occur, both realized (the latter at x=5). The possible classes on E' are ±1,±2; both ±1 occur because α'(0,0)=−64 modulo squares. To exclude either d=±2, the corresponding homogeneous quartic is

```math
N^2=d M^4-12M^2 e^2-(64/d)e^4,\quad \gcd(M,e)=1.
```

If M is odd, the right side is nonsquare modulo 16 for both possible parities of e and either sign of d. If 4|M, e is odd and the right side has 2-adic valuation 5. Otherwise put M=2M₀ with M₀,e odd, and divide by 16; the remaining right side is 5 modulo 8 for either sign, again impossible. Thus both descent images have size two and E has rank zero.

The numbers of points at the good primes 3,7,11 are 4,12,8, respectively, by direct enumeration. Prime-to-p torsion injects into reduction at p, so the torsion order divides four. The rational point (5,20) doubles to (0,0), giving order four; this exhausts E(Q). The only affine x-coordinates are 0 and 5, neither greater than 5. This proves the radical is not a square and finishes the asymptotic claim.
