# Algebraic curves containing infinitely many adjacent matches

A two-term match is a positive integer pair $`x<y`$ with equal radicals at offsets zero and one. A counterexample to Erdős #850 would give two overlapping two-term matches. The classical family is $`x=2^j-2`$, $`y=x(x+2)`$ for $`j\ge2`$. [Erdős, Problem 60](https://static.renyi.hu/~p_erdos/1963-14.pdf) · [Hercher](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher3/hercher15.pdf)

**Partial theorem for the investigation.** Let an irreducible plane curve over $`\mathbb Q`$ contain infinitely many two-term matches. It has a birational polynomial parametrization $`(x,y)=(g(t),f(t))`$ over $`\mathbb Q`$. If $`m=\deg g`$ and $`n=\deg f`$, then

```math
m\lt n\le2m.
```

Equality $`n=2m`$ gives exactly the curve $`y=x(x+2)`$ and the classical matches above. In particular, it is the **only rational graph** $`y=F(x)`$ containing infinitely many positive two-term matches. On every other such curve the larger start grows as a constant times a power of the smaller with exponent strictly between one and two along each unbounded real end carrying matches.

The argument extends the repository's [fixed-curve finiteness proof for three terms](../../docs/erdos-woods-research.md). Removing the third equality requires treating the extremal case in its ramification count.

## The points omitted by integral matches

Pass to the smooth projective normalization $`C`$, with coordinate functions $`f,g`$. Infinitely many rational points ensure geometric irreducibility, since distinct conjugate components meet only finitely often. Both functions are nonconstant. If one were constant, the other coordinate and its successor would be consecutive integers supported on a fixed finite set of primes, which has finitely many solutions by the $`S`$-unit equation. Also $`f-g`$ is not identically zero.

Let $`D_0`$ be the union of their poles. Away from $`D_0`$, mark a point if, for at least one $`c\in\{0,-1\}`$, exactly one of $`f,g`$ takes the value $`c`$. Call this set $`D_1`$. The integral matches are $`S`$-integral on $`C\setminus(D_0\cup D_1)`$ for some fixed finite set of places after splitting these points over a number field. Indeed, outside finitely many primes the sections are disjoint and the divisors of the functions have good reduction. Reducing to a pole violates integrality, and reducing to a marked point violates equality of the corresponding prime supports. Siegel's theorem gives genus zero and $`|D_0|+|D_1|\le2`$. A nonsingular rational match gives a rational point on the normalization, so $`C`$ is a projective line over $`\mathbb Q`$. [Siegel's theorem, Vojta's notes](https://math.berkeley.edu/~vojta/cime/cime.pdf)

## Excluding two points at infinity

Suppose $`|D_0|=2`$. If both poles are rational, a coordinate $`z`$ over $`\mathbb Q`$ has divisor their difference. Both $`z`$ and $`1/z`$ are regular on the affine normalization, hence integral over $`\mathbb Q[f,g]`$. Clearing the denominators in their two monic equations gives a fixed positive integer $`M`$ such that $`Mz`$ and $`M/z`$ are rational integers at each integral match on the normalization. Their product is $`M^2`$, leaving finitely many values of $`z`$.

Otherwise the poles are quadratic conjugates. Each function must have a pole at both, of equal order at the two. Work over a splitting field, with the poles at $`z=0,\infty`$. In this subsection temporarily call the function of larger degree $`f`$ and put $`n=\deg f\ge\deg g`$. The degree of the pole divisor of $`D=f-g`$ is at most $`n`$. Riemann–Hurwitz shows that the fibers of $`f`$ over $`0,-1`$ have at least $`n`$ distinct points. Indeed the two poles use $`n-2`$ of the $`2n-2`$ ramification units. All points over $`0,-1`$ are shared, since $`D_1`$ is empty. They are zeros of $`D`$, so there are exactly $`n`$, each a simple zero of $`D`$. All ramification away from the poles lies in those two fibers.

It follows that $`f(f+1)/(z f')`$ is a constant multiple of $`D`$, where the prime is differentiation with respect to $`z`$. At each shared point of multiplicity $`e`$ for $`f`$ the quotient has a simple zero, and at each pole it has the same pole order as $`f`$. There are no other zeros or poles. If $`\deg g<n`$, then $`D/f`$ tends to one at both poles. But $`(f+1)/(z f')`$ has opposite limits there, namely $`-2/n`$ and $`2/n`$. This rules out unequal degrees.

For equal degrees the same argument applies to $`g`$. Thus the logarithmic differentials of $`f/(f+1)`$ and $`g/(g+1)`$ are proportional. Sum their residues at the common fiber over zero. Both sums equal $`n`$, so the constant of proportionality is one. The two rational functions differ by a constant factor, and each tends to one at a pole. Hence $`f=g`$, a contradiction.

## One point at infinity and the two degrees

The single pole is rational. Taking it to infinity gives polynomials in a rational coordinate $`t`$. For the moment let $`f`$ have the larger degree $`n`$, and write $`m=\deg g`$. The union of its fibers over $`0,-1`$ has at least $`n+1`$ distinct points: the pole uses $`n-1`$ ramification units. At most $`n`$ of those points can be shared, because $`\deg(f-g)\le n`$. There must be exactly one marked point $`a`$, exactly $`n`$ shared points, and no further points in these fibers. The polynomial $`D=f-g`$ has degree $`n`$ and is simply zero at all shared points. The marked point is rational by Galois invariance. Every finite critical point of $`f`$ is over $`0`$ or $`-1`$. Divisor comparison now yields

```math
D\,\frac{f'}{f(f+1)}=\frac{c}{t-a}
```

for a nonzero constant $`c`$. At each shared point the zero of $`D`$ cancels the simple pole of the logarithmic derivative, and at $`a`$ that pole remains. At infinity the expression is $`O(1/t)`$.

If $`m=n`$, the same counting argument holds for $`g`$, so its two fibers also consist of the $`n`$ shared points and $`a`$. At $`a`$ the functions must take the two **opposite** values from $`\{0,-1\}`$. The logarithmic differentials of $`f/(f+1)`$ and $`g/(g+1)`$ are again proportional. The residue ratio is positive at every shared point and negative at $`a`$, which is impossible. Therefore $`m<n`$. As both coordinates are positive and unbounded along an infinite sequence with $`x<y`$, the larger-degree polynomial is the $`y`$ coordinate.

Now $`D/f`$ tends to one at infinity, so coefficient comparison gives $`c=n`$. If the multiplicity of $`f`$ at the marked fiber point $`a`$ is $`e`$, the formula gives $`g(a)=-n/e`$ when $`f(a)=0`$, and $`g(a)=-1+n/e`$ when $`f(a)=-1`$.

The case $`e=n`$ makes $`f`$ or $`f+1`$ a constant times $`(t-a)^n`$. Substitution in the formula gives $`g=-1`$ or $`g=0`$, contrary to nonconstancy. Thus $`g(a)`$ is outside $`\{0,-1\}`$. Every zero of $`g(g+1)`$ is one of the shared points, and all $`n`$ distinct shared points occur. Hence $`n\le2m`$. We also have the structural identity $`f-g=c_0\,\mathrm{rad}_{\mathrm{pol}}(g(g+1))`$, where the polynomial radical is the monic product of distinct irreducible factors and $`c_0\ne0`$.

## The equality case and the rational graph

If $`n=2m`$, the polynomial $`g(g+1)`$ is squarefree and $`f=g+c_1g(g+1)`$ for some rational $`c_1\ne0`$. The function field on the normalization is $`\mathbb Q(t)=\mathbb Q(f,g)=\mathbb Q(g)`$, so $`m=1`$. Put $`x=g`$, giving $`f=x+c_1x(x+1)`$. Positivity for arbitrarily large $`x`$ requires $`c_1>0`$.

The fibers of $`f,f+1`$ factor as $`x(1+c_1+c_1x)`$ and $`(x+1)(1+c_1x)`$. The two additional linear factors have distinct roots. The first cannot merge with its shared root $`0`$ for positive $`c_1`$. The second must merge with its shared root $`-1`$, since only one unshared point is allowed. This forces $`c_1=1`$. Then $`y+1=(x+1)^2`$, and equality of the radicals of $`x,y=x(x+2)`$ requires every prime of $`x+2`$ to divide $`x`$. Since $`\gcd(x,x+2)\mid2`$, this is equivalent to $`x+2`$ being a power of two, with the stated positive starts. For a rational graph $`y=F(x)`$, the coordinate $`x`$ generates the function field, so $`m=1`$ and the degree bounds force this equality case.

The analysis allows polynomial parametrizations of other algebraic curves with $`m<n<2m`$. It also leaves isolated pairs and collections of pairs lying on no fixed curve. It supplies no complete classification of adjacent matches or resolution of Erdős #850.
