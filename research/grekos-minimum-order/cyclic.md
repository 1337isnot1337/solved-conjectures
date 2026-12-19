# A cyclic Sidon construction with a long interval of ordinary triple sums

Let $`p\equiv5\pmod6`$ be a sufficiently large prime. Put

```math
q=p^2,\qquad M=q^2+q+1,\qquad L=M^{7/8}(\log M)^3.
```

**Theorem.** There is a set $`A\subset[0,M)\cap\mathbb Z`$ of size $`(q+3)/2`$, containing zero and Sidon even modulo $`M`$, with the following properties. Sums allow repetitions.

* Every integer in $`[L,M]`$ belongs to $`3A`$ in the ordinary integers.
* Modulo $`M`$, we have $`3A=\mathbb Z/M\mathbb Z`$. Deleting zero raises the least order covering the group to five. In fact $`4(A\setminus\{0\})`$ misses exactly zero modulo $`M`$.

In particular $`M`$ is an ordinary four-term omission after that deletion. This is a finite block for [issue 1713](https://github.com/1337isnot1337/solved-conjectures/issues/1713). It does not yet allow the insertion of arbitrary earlier elements, and it only protects the indicated mark.

The [affine hyperbola model](hyperbola.md) used a random choice of triples in a group of rank two. Here the group is cyclic, and the choice of signs enforces an **ordinary** sum. The main point is to control carries for the other triple sums as well.

## A cyclic group and a symmetric curve

Work over $`k=\mathbb F_q`$. Choose $`a\in k^\times`$ that is neither a square nor a cube. Let $`X`$ be the smooth projective genus-two curve

```math
y^2=1+a x^6.
```

Write $`J`$ for its Jacobian, $`\iota`$ for the hyperelliptic involution and $`\sigma`$ for multiplication of $`x`$ by a primitive cube root, specified below. We first give details of the identification

```math
J(k)\simeq\mathbb Z/M\mathbb Z,\qquad \sigma_*=[q]\text{ on }J(k).
```

The two elliptic quotients have equations $`Y^2=X_1^3+a^2`$ and $`Y^2=X_2^3+a`$, with maps given respectively by

```math
(a x^2,a y),\qquad (x^{-2},y/x^3).
```

Use their extensions to the smooth projective curves. Both maps have degree two. The product of the pushforwards from $`J`$ composed with the sum of the pullbacks is multiplication by two on the product of elliptic curves. Indeed each diagonal composition is multiplication by two and each cross term vanishes, since $`x\mapsto-x`$ acts trivially on one quotient and by negation on the other. A homomorphism of abelian varieties killed by two is zero. The two maps between the abelian surfaces are therefore isogenies, and in the other order the composition is again multiplication by two. These are the two standard quotients of the split curve after scaling, as in [Galbraith, Pujolàs, Ritzenthaler and Smith, Section 5.1](https://doi.org/10.1515/JMC.2009.001).

Over the algebraic closure set $`u=t x`$ with $`t^6=a`$. Then $`\zeta=t^{q-1}`$ is a primitive sixth root. Put $`\omega=\zeta^2`$ and choose $`\sigma(x,y)=(\omega x,y)`$. Both elliptic quotients become $`E:Y^2=X_0^3+1`$, with coordinates $`(u^2,y)`$ and $`(u^{-2},y/u^3)`$. Write $`\rho(X_0,Y)=(\omega X_0,Y)`$. On the first and second copies the change $`u\mapsto\zeta u`$ acts by $`\rho`$ and $`-\rho^{-1}`$, respectively.

Cubing permutes $`\mathbb F_p`$, so $`E`$ has $`p+1`$ points over $`\mathbb F_p`$. The Frobenius equation gives $`q`$-power Frobenius $`[-p]`$ on $`E`$. Consequently the rational points of the two twisted quotients correspond to

```math
\ker([p]+\rho),\qquad\ker([p]-\rho^{-1})
```

on $`E`$. Indeed the Frobenius of the scaled point must equal the action of $`u\mapsto\zeta u`$. The kernels have orders $`r=q-p+1`$ and $`s=q+p+1`$. To see this, $`1+\rho+\rho^2=0`$, and replacing $`\rho`$ by $`\rho^{-1}`$ in either endomorphism preserves its degree by conjugacy under $`p`$-power Frobenius. The product with that conjugate is multiplication by $`r`$ or $`s`$, of degree $`r^2`$ or $`s^2`$, prime to $`p`$.

Each kernel is cyclic. Otherwise it contains all the $`\ell`$-torsion for a prime $`\ell`$ dividing its order. The relevant automorphism $`\rho`$ or $`-\rho^{-1}`$ would act there as $`[-p]`$. Its determinant is one by the Weil pairing, so $`\ell`$ also divides $`p^2-1`$. Taking the greatest common divisor with $`p^2\pm p+1`$ leaves only $`\ell=3`$, which divides neither order twice. The two orders are odd and coprime, with product $`M`$.

No nontrivial two-torsion of $`J`$ is rational. Over the algebraic closure the fifteen nonzero classes correspond to pairs of distinct Weierstrass points. Frobenius permutes the six branch points in a six-cycle, since the roots of $`u^6=-1`$ are in $`k`$ and the twist rotates them by a primitive sixth root. Thus the product of the pushforwards is injective on rational points and is onto by the multiplication-by-two identity and oddness. Finally $`\sigma`$ is the square of the rotation by $`\zeta`$, which acts as $`[-p]`$ on the two displayed kernels. This proves the identification.

We have $`\#X(k)=q+1`$. For instance the elliptic quotient orders sum to $`2(q+1)`$, and the Frobenius trace of $`J`$ is the sum of the two traces by the isogeny.

## Orienting triples

Let $`K`$ denote the canonical class, whose pencil consists of the hyperelliptic pairs. The quotient by $`\sigma`$ is a rational curve, given by the conic in $`x^3,y`$ with a rational point. Let $`D`$ be the class of a fiber of this degree-three map. The involution $`\iota`$ takes fibers to fibers. Pairing a fiber with its image gives $`2D=3K`$ in the divisor class group. Therefore $`\theta=D-K`$ satisfies

```math
2\theta=K,\qquad 3\theta=D.
```

It is not effective even geometrically. Otherwise the pencil of $`D=K+\theta`$ would have a base point, since Riemann–Roch gives just two independent sections. The fiber pencil is base point free.

Embed $`X`$ by $`j(P)=[P]-\theta`$. Put $`C=j(X(k))`$ in our cyclic group. It misses zero, is closed under negation by $`\iota`$ and under multiplication by $`q`$ by $`\sigma`$. It is symmetric Sidon. Indeed two different effective divisors of degree two in the same class must be canonical by Riemann–Roch. Hence only zero has more than one unordered pair representation on $`C`$. This is the [genus-two Jacobian construction of Forey, Fresán and Kowalski](https://arxiv.org/pdf/2301.12878#page=1).

Write $`[v]_M`$ for the representative in $`[0,M)`$. Choose

```math
U=\{x\in C:[x]_M+[qx]_M+[q^2x]_M=M\},\qquad A=\{0\}\cup U,
```

using least representatives in ordinary sums. Each displayed sum is either $`M`$ or $`2M`$ and negation interchanges them. Thus $`C`$ is the disjoint union of $`U`$ and $`-U`$. Multiplication by $`q`$ preserves $`U`$, including any fixed points.

As in the [hyperbola argument](hyperbola.md), $`3U`$ misses $`C`$ modulo $`M`$. Indeed, four points of $`C`$ summing to zero must pair into opposites, which is impossible if three are in $`U`$. Also each $`x\in U`$ has $`-x`$ represented by the pair $`qx,q^2x`$. Negating gives the only pair on $`C`$ for $`x`$, so $`x\notin2U`$. Together with $`0\notin2U`$ this proves the Sidon assertion for $`A`$. The ordinary sum of the two mates is $`M-[x]_M`$, so $`3A`$ covers every representative of $`C`$ by padding with zeros. Each selected triple supplies $`M`$ itself.

## Ordered fibers over an off-curve target

Fix $`z\in J(k)\setminus(C\cup\{0\})`$. The degree-three pencil of $`3\theta+z`$ defines a map $`f:X\to\mathbb P^1`$ over $`k`$. Its space of sections has dimension two by Riemann–Roch. A geometric base point $`P`$ would give $`3\theta+z=K+P`$, so $`z=j(P)`$. Then $`P`$ would be rational by injectivity, which is excluded.

The geometric monodromy is $`S_3`$. Otherwise this separable degree-three cover is cyclic, and its deck group must be the group generated by $`\sigma`$. Indeed every automorphism descends through the canonical pencil to a fractional linear transformation preserving the six roots of $`u^6=-1`$. Such a transformation is a scaling or an inversion followed by scaling. For a matrix with entries $`a_0,b_0,c_0,d_0`$ this follows by comparing mixed coefficients in

```math
(a_0 u+b_0)^6+(c_0 u+d_0)^6=\lambda(u^6+1).
```

If all entries are nonzero, two consecutive mixed coefficients force proportional rows. A zero entry forces the diagonal or antidiagonal form. Here $`p\gt 5`$. Thus there is just one subgroup of order three downstairs. Its preimage upstairs is generated by $`\sigma`$ and $`\iota`$, with a unique subgroup of order three. An invariant degree-three pencil would be the quotient pencil, giving $`z=0`$.

The arithmetic group is therefore also $`S_3`$. The smooth projective Galois closure $`Y`$ is geometrically connected, with three maps $`\pi_i:Y\to X`$ of degree two. They record the ordered points in a fiber. The genus of $`Y`$ is at most seven. In fact the original ramification contribution is eight by Riemann–Hurwitz. A transposition contributes one there and three in the closure, and a three-cycle contributes two and four respectively. Thus $`2g_Y-2\le -12+24`$. For all points of $`Y`$, including those over branch values by continuation,

```math
j(\pi_1 P)+j(\pi_2 P)+j(\pi_3 P)=z.
```

We use the following uniform estimate for characters $`\chi,\psi`$ of $`J(k)`$.

```math
\sum_{P\in Y(k)}\chi(j(\pi_1 P))\psi(j(\pi_2 P))=O(\sqrt q)
```

unless both characters have order dividing three. Indeed on Jacobians we have $`\pi_{i*}\pi_i^*=[2]`$ and $`\pi_{i*}\pi_j^*=[-1]`$ for distinct indices. For the latter identity, above a generic point on sheet $`j`$ the two possible points on sheet $`i`$ are the other two in its fiber. Their sum class is a fixed class minus the given point. Taking differences proves the identity.

The product character on $`J_Y(k)`$ obtained via the two pushforwards, if trivial, is trivial on the images of both pullbacks. Hence $`\chi^2=\psi`$ and $`\psi^2=\chi`$. Otherwise apply the [unramified character bound, Farashahi et al., Theorem 3, equation (3)](https://www.normalesup.org/~tibouchi/papers/welldistributed.pdf#page=9) to the identity of $`Y`$. A rational base point for the embedding exists by the genus bound and Hasse–Weil for large $`q`$. Changing the constant in the embedding contributes just a scalar of modulus one.

## Keeping the carries

Use the integer representative of $`z`$. Write $`Z=z`$ if $`z\ge L`$, and $`Z=z+M`$ otherwise. Set $`t=Z/M`$ and take $`v\in[1/2,3/2)`$ congruent to $`qz/M`$ modulo one. For large $`q`$ we have $`L/M\le t\le9/8`$. Use the intervals

```math
I=[t/3-t/40,t/3+t/40],\qquad
B=[v/3-1/40,v/3+1/40].
```

Put $`w(x)=1_I([x]_M/M)\,1_B([qx]_M/M)`$. If the first two points of an ordered fiber have weight one, their third point has normalized coordinates in the same intervals with the half-widths doubled. In fact subtract the two first-coordinate values from $`t`$ and the two second-coordinate values from $`v`$, respectively. Each remainder lies strictly between zero and one, so the congruences identify the actual representatives. The sum of the two coordinates of each point is less than one, since

```math
(1/3+1/20)(9/8)+1/2+1/20\lt1.
```

Consequently all three points lie in $`U`$, and their representatives have ordinary sum $`Z`$.

To find such a fiber, normalize Fourier coefficients by $`1/M`$. For an interval on the cyclic group the coefficient at centered nonzero frequency $`a`$ is $`O(1/|a|)`$ by a geometric sum, so the sum of the absolute coefficients is $`O(\log M)`$. Thus

```math
\|\widehat w\|_1=O((\log M)^2),\qquad
\widehat w(0)=|I||B|+O((\log M)/q),
```

where interval bars denote real lengths. At either nonzero frequency of order three the coefficient is $`O((\log M)/q)`$. For the last two claims, expand the product using frequencies $`a+qb`$ of the two factors. When $`|a|,|b|\le q/12`$ such a frequency can be zero or of order three only for $`a=b=0`$. The zero term has the stated main term up to rounding. On the remaining terms one interval coefficient is $`O(1/q)`$ and the other can be summed in absolute value, since fixing either frequency determines the other modulo $`M`$.

Expand the two weights on the first two points. By the character estimate and the at most eight exceptional nonconstant pairs, the weighted sum over $`Y(k)`$ is

```math
\#Y(k)\,\widehat w(0)^2+O\big(\sqrt q(\log M)^4+\log M\big).
```

The main term is bounded below by a positive constant times $`qt^2`$ by Hasse–Weil. Since $`t\ge M^{-1/8}(\log M)^3`$ it dominates the error. This gives the required ordinary sum at every off-curve target at least $`L`$ and a modular representation at every other off-curve target. The zero target was handled by the oriented triples.

We now have $`3U=(\mathbb Z/M\mathbb Z)\setminus C`$ modulo $`M`$. For any nonzero $`g`$, at most two $`u\in U`$ satisfy $`g-u\in C`$ by symmetric pair uniqueness. Hence $`g\in4U`$. Zero is excluded and $`5U`$ is the whole group. This proves the theorem.

## Finite check and scope

The [checker](check_cyclic.py) uses $`p=41`$ and $`a=4+\sqrt3`$ over the quadratic field. It computes cyclic coordinates by the two elliptic quotients and the Chinese remainder theorem. It verifies all 354,903 unordered pairs of the 842-element set are distinct modulo 2,827,443 and no two pair sums from $`U`$ add to zero. Every one of the 2,825,761 off-curve residues has at least four possible first terms in a three-term sum from $`U`$. The ordinary triple sumset has 213,529 holes below the modulus, the last at 862,084, and contains the modulus. Run `python3 -I -B check_cyclic.py` from this directory.

This is a written partial result by OpenAI Codex for Cinna Davis, with self-checks only. The uniform argument is asymptotic. The explicit example is checked separately, without appealing to the asymptotic threshold. No independent review or formal verification has been performed.
