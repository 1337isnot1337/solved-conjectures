# Degree and prime restrictions on adjacent families

A three-term match gives an adjacent match at each end. Suppose an irreducible plane curve over $`\mathbb Q`$ carries infinitely many positive adjacent matches $`x<y`$. Use its [birational polynomial parametrization](adjacent-curves.md) $`(x,y)=(g(t),f(t))`$. Write $`m=\deg g`$, $`n=\deg f`$, $`d=n-m>0`$. The two fibers of $`f`$ over $`0,-1`$ have $`n`$ distinct points shared with the corresponding fibers of $`g`$ and one further point $`a\in\mathbb Q`$. Let $`e`$ be the multiplicity at $`a`$. Then

```math
5n+3e\le34d,\qquad 1\le e\lt n.
```

In particular every such family has growth exponent $`n/m>34/29`$. For each fixed upper bound on the degree difference $`d`$ there are only finitely many candidate plane curves, even when their coefficients are unrestricted. They can be enumerated effectively. The classical Erdős family is the only one with $`d=1`$.

The number of distinct adjacent matches on the curve with $`x\le X`$ satisfies

```math
\asymp_C (\log X)^{\omega(n/\gcd(n,e))}.
```

Here $`\omega`$ counts distinct prime factors. The integer parameters giving these matches admit an effective description by congruences and prime exponents. Combining the finite list of curves at bounded $`d`$ with the [three-term test](rational-curve-test.md) gives a finite computable list of all full triples on such families. The original problem also allows isolated adjacent matches and families of unbounded degree difference. [Erdős #850](https://www.erdosproblems.com/850)

## Multiplicities in the two fibers

Set $`D=f-g`$. Its $`n`$ zeros are simple and are exactly the shared points. The identities for $`f`$ and the support of $`g(g+1)`$ give

```math
D\frac{f'}{f(f+1)}=\frac{n}{t-a},\qquad
H=D\frac{g'}{g(g+1)}\in\mathbb Q[t].
```

Indeed the logarithmic derivative for $`g/(g+1)`$ has simple poles only at the shared points. Multiplication by $`D`$ cancels them, and the degree of $`H`$ is $`n-m-1`$ by its behavior at infinity. Thus $`P=(t-a)H/n`$ has degree $`d`$. At a shared point $`r`$, the ratio of the two logarithmic derivatives, by their residues, is

```math
P(r)=e_g(r)/e_f(r),
```

where $`e_f(r),e_g(r)`$ are the positive fiber multiplicities. Their minimum is one since $`D`$ has a simple zero. Any particular value of $`P(r)`$ can occur at most $`d`$ times. There are therefore at most $`d`$ points with both multiplicities one. Among the points with $`e_f>1`$, each positive cost $`e_f-1`$ occurs at most $`d`$ times, since it prescribes $`P(r)=1/e_f`$. The same holds for costs $`e_g-1>0`$, where $`P(r)=e_g`$.

Let $`N_f,N_g`$ count the points with the respective positive costs. The total costs are $`n-e`$ and $`2m-n=n-2d`$, by summing multiplicities over both fibers. In $`4N_f-(n-e)`$ only the costs $`1,2,3`$ give a positive contribution, at most $`3d+2d+d=6d`$. Likewise $`3N_g-(n-2d)\le 2d+d`$. Consequently

```math
n\le d+N_f+N_g
 \le d+\frac{n-e+6d}{4}+\frac{n-2d+3d}{3}.
```

This gives the asserted degree bound.

## The limit of degree difference one

When $`d=1`$, $`P(t)`$ is a nonzero rational constant times $`t-a`$. Since $`P(r)=e_g(r)/e_f(r)>0`$, all $`n`$ shared points are rational and lie on the same side of $`a`$. The $`n+1`$ points of the two fibers of $`f`$ are therefore all real, with $`a`$ an endpoint. In their real order the two fiber values alternate. Otherwise Rolle's theorem would produce an intermediate critical point; all finite critical points of $`f`$ already belong to these two fibers. At an interior point the values of $`f-f(r)`$ on its two neighboring open intervals have the same sign, by continuity and alternation. Its multiplicity is therefore at least two. The total multiplicity is $`2n`$, so all interior points have multiplicity two and both endpoints have multiplicity one.

If the endpoints are $`L,R`$, comparison of zeros and leading coefficients gives $`n^2f(f+1)=(t-L)(t-R) f'^2`$. Rescale $`[L,R]`$ rationally to $`[-1,1]`$, and put $`F=2f+1`$ in the new variable $`u`$. Differentiation gives $`(u^2-1)F''+uF'-n^2F=0`$. Its polynomial solutions of degree $`n`$ are multiples of the Chebyshev polynomial $`T_n`$ by coefficient comparison, and the endpoint values give $`F=\pm T_n`$. In particular $`\cos(\pi/n)`$ is a rational point of the rescaled fibers. Twice this number is the sum of a root of unity and its inverse, hence is a rational algebraic integer. For $`n\ge4`$ it lies strictly between one and two. This leaves $`n=2,3`$.

For $`n=3`$, the three shared points have distances from the marked endpoint in ratio $`1:3:4`$ and $`f`$-multiplicities $`2,2,1`$, using the two internal points $`\pm1/2`$. Since $`P`$ is proportional to the distance there, the corresponding $`g`$-multiplicities are proportional to $`2,6,4`$. They sum to $`2m=4`$, which fails to give integers. For $`n=2`$ one has $`m=1`$, and the [graph classification](adjacent-curves.md) gives $`y=x(x+2)`$.

Neither adjacent position in a full triple can belong to this last family. Put $`w=2^j`$ with $`j\ge2`$ and $`(z,z')=(w-2,w(w-2))`$. The following terms are $`w`$ and $`2(w^2/2-w+1)`$, whose second factor is odd and greater than one. The preceding terms $`z-1,z'-1`$ have gcd one, because $`z'`$ is $`z(z+2)`$ and $`z-1`$ is odd. The larger preceding term exceeds one. In both directions the aligned supports differ.

## Listing the candidate curves

The degree bound gives finitely many $`n`$ for each upper bound on $`d`$. For fixed $`n`$, the polynomials $`f`$ have finite critical values among $`0,-1`$ and a single pole at infinity. Up to affine change of the source there are only finitely many over $`\mathbb C`$. Indeed off the three branch values a connected degree-$`n`$ cover is determined by the permutations of its sheets along two generating loops. There are finitely many pairs of permutations. An isomorphism of these covers is locally holomorphic by inverse branches, extends across the finitely many punctures, and fixes the unique pole. Thus it gives an affine change of parameter. The marked point has at most $`n+1`$ choices and the displayed differential identity then determines $`g`$.

For an explicit algebraic enumeration, send $`a`$ to zero and any one shared point to one. Factor $`f`$ and $`f+1`$ formally with each of the possible lists of multiplicities summing to $`n`$ per fiber and totaling $`n+1`$ distinct roots. Equate coefficients in the difference of the two factorizations, requiring nonzero leading coefficient and distinct roots. The resulting normalized systems have finitely many solutions by the cover argument, so elimination lists them over the algebraic numbers. Recover $`g`$ by the identity, and keep the indicated fibers, degrees, birationality and rational plane curves. Rationality of the image can be tested on its implicit equation; a genus-zero rational plane curve with a nonsingular rational point can be parametrized over $`\mathbb Q`$ by the conic algorithm. A curve lacking such a point has no infinite family of rational matches. The arithmetic test below determines which of the remaining candidates have infinitely many positive matches.

## Which primes can vary on an actual family?

Choose rational coordinates with $`a`$ rational, and put $`w=N(t-a)`$ with a fixed positive integer $`N`$ that makes $`w`$ integral at every nonsingular integral pair. Such $`N`$ is effective: for integral $`g(t)`$ the rational root theorem applied to a denominator-cleared polynomial $`g(T)-g(t)`$ bounds the denominator of $`t`$ by a fixed leading coefficient. Include the denominator of $`a`$ in the choice of $`N`$. View $`f,g`$ now as rational-coefficient polynomials in $`w`$, and write $`c=f(0)\in\{0,-1\}`$. The [marked-point formula](adjacent-curves.md) gives $`g(0)-c=\pm n/e`$.

There is a computable finite prime set $`\Sigma`$ such that, for $`p\notin\Sigma`$, the two support tests at $`p`$ pass exactly when $`p\nmid w`$. Indeed the squarefree polynomial parts of $`f-c`$ and $`g-c`$ agree up to their extra linear factor $`w`$ on the $`f`$ side. For the other fiber the squarefree parts agree up to a constant. Exclude primes of denominators, leading coefficients, discriminants and resultants of distinct irreducible factors, and those needed to preserve the values at zero. These factor comparisons then remain valid in reduction. Enlarge $`\Sigma`$ to contain all primes of $`A=n/\gcd(n,e)`$.

For $`p\in\Sigma`$, integrality and both required equivalences modulo $`p`$ depend only on $`w\bmod p^{L_p}`$ for an effective $`L_p`$. For example take one plus the largest denominator valuation of any coefficient of $`f`$ or $`g`$, including zero in the maximum. At the residue $`w=0`$ this local test passes exactly when $`v_p(n/e)>0`$, equivalently $`p\mid A`$. Indeed $`f(0)=c`$, so $`g(0)`$ must be integral and congruent to $`c`$ modulo $`p`$; the other fiber condition then passes as well. Consequently every nonzero matching $`w`$ is a signed integer supported on $`\Sigma`$, with $`v_p(w)<L_p`$ for every $`p\in\Sigma`$ outside $`A`$. This supplies the upper counting bound since $`|w|\ll_C X^{1/m}`$ at positive starts $`g(w)\le X`$.

These tests give a decision procedure. Enumerate signs and bounded exponents outside $`A`$. For a prime $`p\mid A`$, its powers in the finite ring modulo $`\prod_{q\in\Sigma}q^{L_q}`$ are ultimately periodic, with computable preperiod and period. Thus one can list all allowed exponent vectors by specifying, for each coordinate, either an individual value or an arithmetic progression. The real signs of $`f,g`$ and $`f-g`$ are constant on each sufficiently distant real end and can be checked there, with the bounded range tested separately.

Finally take a matching $`w_0`$ on an unbounded end carrying positive matches. Multiply it by products of arbitrarily large powers of every prime of $`A`$. Take the extra exponents to be multiples of all the multiplicative orders of these primes modulo $`q^{L_q}`$ for $`q\in\Sigma`$ outside $`A`$. The local tests at those $`q`$ are unchanged. At each prime dividing $`A`$ the new parameter lies in the allowed zero residue when the exponents are sufficiently large. There are $`\gg_C(\log X)^{\omega(A)}`$ such products with $`|w|\ll_C X^{1/m}`$, with the implied size constant small enough that $`g(w)\le X`$. Positivity and $`g(w)<f(w)`$ hold on the chosen end. Birationality makes the resulting pairs distinct apart from finitely many singular fibers. This gives the lower bound and completes the count.
