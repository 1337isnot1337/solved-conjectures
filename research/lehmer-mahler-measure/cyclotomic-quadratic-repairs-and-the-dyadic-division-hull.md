# Cyclotomic quadratic repairs and the dyadic division hull

Let $`y`$ be a nontorsion algebraic unit with $`K=\mathbb Q(y)=\mathbb Q(y^j)`$ for every $`j\ge1`$. Consider the exceptional case
```math
          y=2c^2,\quad c\in K,\qquad b=-y^2=-4c^4,\qquad
          K\cap\mathbb Q(\mu_{2^\infty})=\mathbb Q.
```
Here $`\mu_{2^\infty}`$ denotes all roots of unity of two-power order. The field condition is equivalent to $`K`$ containing none of $`i,\sqrt2,\sqrt{-2}`$. Indeed every nontrivial finite subfield of the dyadic cyclotomic tower contains one of its three quadratic fields. The stable-degree assumption gives $`M(b)=M(y)^2`$. Both $`y`$ and $`-y`$ are nonsquares in $`K`$.

We characterize when this individual value can be preserved by first replacing $`b`$ by $`\xi y`$ in a quadratic cyclotomic extension. We also describe a field for which the obstruction persists throughout all dyadic radicals of this multiplicative line with arbitrary roots of unity. [Exact measures under repeated dyadic substitution](exact-mahler-measures-under-repeated-dyadic-substitution.md).

## When a quadratic twist suffices

There exists a root of unity $`\xi`$ such that $`[K(\xi):K]=2`$ and the minimal polynomial $`Q`$ of $`\xi y`$ has $`Q(X^{2^a})`$ irreducible for every $`a\ge1`$ if and only if **some odd-order root of unity** $`\eta`$ has $`[K(\eta):K]=2`$. Every such successful twist has $`M(\xi y)=M(b)`$. The degree test on $`\eta`$ is finite since $`\varphi(\mathrm{ord}(\eta))\le2[K:\mathbb Q]`$.

Indeed for any root-of-unity twist, raising it to the order of the torsion factor recovers a generator of $`K`$. Hence $`\mathbb Q(\xi y)=K(\xi)`$. A quadratic extension thus doubles the logarithmic Mahler measure since it preserves absolute logarithmic height. By the binomial irreducibility criterion, over $`E=K(\xi)`$ it suffices that $`\xi y`$ be a nonsquare outside $`-4E^4`$. An irreducible binomial over $`E`$ gives the claimed irreducible composition over $`\mathbb Q`$ by degrees. [Vahlen–Capelli criterion for binomials](https://pub.math.leidenuniv.nl/~stevenhagenp/GaloisTheory.pdf#page=43).

Given an odd-order $`\eta`$ generating a quadratic extension $`E/K`$, first suppose $`i\notin E`$. One of $`\eta y,-\eta y`$ is a nonsquare because their quotient is $`-1`$. Both twists generate $`E`$ over $`\mathbb Q`$. Their norm to $`K`$ is $`\nu y^2`$, where $`\nu=N_{E/K}\eta`$ has odd order and hence is a fourth power in $`K`$. If the chosen twist were $`-4v^4`$ then $`\nu y^2=16N_{E/K}(v)^4`$ would give $`y\in\pm K^2`$, a contradiction. If $`i\in E`$, one of $`\eta y,\rho\eta y`$ is a nonsquare for a generator $`\rho`$ of the two-primary roots of unity of $`E`$. Both torsion factors generate $`E/K`$ because their odd part $`\eta`$ can be recovered by powering. Here every member of $`-4E^4`$ is a square, so the nonsquare suffices.

Conversely, suppose there is no such odd-order root of unity. If $`E=K(\xi)`$ is quadratic, the odd part of $`\xi`$ must already lie in $`K`$. Its two-primary part must then have order four, since $`K`$ is disjoint from the dyadic cyclotomic tower over $`\mathbb Q`$. Thus $`E=K(i)`$ and $`\xi=\pm i\eta_0`$ with $`\eta_0\in K`$ of odd order. But $`\pm i y=((1\pm i)c)^2`$, and $`\eta_0`$ is a square. This prevents even the first quadratic lift.

## What dyadic radicals can represent

Consider all $`z`$ with $`z^{2^r}=\eta y^j`$, where $`r\ge0`$, $`j\ne0`$ and $`\eta`$ is a root of unity. Reduce the exponent fraction to lowest terms by absorbing roots of unity into $`\eta`$; when $`r>0`$ this makes $`j`$ odd. The family in which $`\eta`$ is two-primary is preserved by this operation. Inverting $`z`$ allows $`j>0`$ because $`z`$ is a unit and inversion preserves its measure.

If $`M(z)=M(b)`$, then
```math
       E=K(\eta)\subseteq\mathbb Q(z),\qquad
       [\mathbb Q(z):K]j=2^{r+1}.                                   \tag{1}
```
The field inclusion follows by raising to kill $`\eta`$ and using the stable-degree hypothesis. Equation (1) follows from the absolute height identity $`2^r h(z)=j h(y)`$. In particular $`r>0`$ forces $`j=1`$.

If $`\eta`$ is restricted to two-primary torsion, no $`z`$ with $`r>0`$ satisfies (1). For $`\eta=\pm1`$ its degree over $`K`$ is at most $`2^r`$. For $`\eta=\pm i`$ the radicand is square in $`E=K(i)`$, again giving absolute degree over $`K`$ at most $`2^r`$. At orders $`2^a\ge8`$, $`E`$ contains $`\sqrt2,i`$ and $`\eta`$ is a nonsquare there. Indeed $`E`$ has exactly the same two-primary roots of unity as $`\mathbb Q(\eta)`$ by disjointness. Thus $`\eta y`$ is a nonsquare, the binomial is irreducible over $`E`$, and the relative degree over $`K`$ is $`2^r[E:K]\ge4\cdot2^r`$. When $`r=0`$, (1) allows just $`\pm y^2`$ and $`\pm iy`$, and their inverses. Their fourth powers generate $`K`$ while their degrees over $`K`$ are at most two. Consequently none has irreducible minimal polynomial of the form $`Q(X^4)`$, which would require $`[\mathbb Q(z):\mathbb Q(z^4)]=4`$.

## A field in which arbitrary torsion still leaves the obstruction

Assume now $`K\cap\mathbb Q^{\mathrm{ab}}=\mathbb Q(\zeta_3)`$. For any $`\eta`$ of order $`m`$, write $`E=K(\eta)`$. Then
```math
              E\cap\mathbb Q^{\mathrm{ab}}
                        =\mathbb Q(\zeta_{\mathrm{lcm}(3,m)}).
```
Indeed the restriction of the Galois group of $`K\mathbb Q^{\mathrm{ab}}/K`$ identifies it with the group of $`\mathbb Q^{\mathrm{ab}}/\mathbb Q(\zeta_3)`$. The subgroup fixing $`\eta`$ gives the displayed equality. The odd component of $`\eta`$ is a $`2^r`$th power in $`E`$, so it can be removed when computing the binomial degree over $`E`$.

For two-primary component of order one or two, the displayed abelian subfield has odd conductor. In particular it contains neither $`\sqrt2`$ nor $`\sqrt{-2}`$. Thus the two possible radicands $`\pm y`$ are neither squares nor negatives of squares in $`E`$, giving full binomial degree $`2^r`$. Equation (1) with $`r>0`$ would require $`[E:K]=2`$. An odd conductor divisible by three cannot have totient four, so an odd-order root of unity cannot generate a quadratic extension of $`\mathbb Q(\zeta_3)`$.

At two-primary order at least eight, $`\sqrt2,i\in E`$ and the two-primary component of $`\eta`$ is a nonsquare by the exact cyclotomic subfield formula. The degree is again $`2^r[E:K]`$ with $`[E:K]\ge4`$. At two-primary order four the radicand $`\pm iy`$ is square but cannot be a fourth power in $`E`$. Otherwise $`y`$ would have a fourth root in $`K(\mu_\infty)`$, using a torsion fourth root of $`\pm i`$. This extension is abelian over $`K`$. Yet $`X^4-y`$ is irreducible over $`K`$ because $`\pm y`$ are nonsquares. If a fourth root generated an abelian extension of degree four, it would contain $`i`$ by normality, as well as $`\sqrt y`$. These two quadratic fields are distinct. The group would be the Klein four-group. An automorphism fixing $`i`$ and negating $`\sqrt y`$ must multiply the fourth root by $`\pm i`$ and therefore have order four, a contradiction.

Since $`i\in E`$ in this last case, both square roots of $`\pm iy`$ are nonsquares and give irreducible binomials in every dyadic degree. The degree of any $`z`$ over $`E`$ is then $`2^{r-1}`$ for $`r\ge1`$. Equation (1) would require $`[E:K]=4`$. Its actual degree is twice the relative cyclotomic degree of the odd component over $`\mathbb Q(\zeta_3)`$, by coprimality of the conductors. The latter degree cannot be two. Finally at $`r=0`$ equation (1) again leaves only degree at most two over $`K`$, and $`z^4`$ generates a field containing $`K`$ by power stability. This proves exclusion of $`Q(X^4)`$ throughout the dyadic radical family even with arbitrary torsion under the extra field hypothesis. Odd radical exponents and representatives on a different multiplicative line remain outside the conclusion.

For a concrete unit take $`a^4=-3`$, $`K=\mathbb Q(a)`$ and $`y=(1+a)^2/2`$. The polynomial of $`a`$ is Eisenstein at three. Its field contains $`\mathbb Q(\zeta_3)`$ and is nongalois by the same Klein four-group argument applied over $`\mathbb Q`$ to $`-3`$. Its maximal abelian subfield is consequently $`\mathbb Q(\zeta_3)`$. The four numbers $`(1+i^j a)^2/2`$, $`0\le j<4`$, are distinct. Equality between two of them would give two distinct fourth roots of $`-3`$ summing to $`-2`$, which would instead give fourth power $`-4`$ for a pair with quotient $`\pm i`$, and is impossible for opposite roots. Their polynomial is
```math
                      p=X^4-2X^3+3X^2+4X+1.
```
Thus $`y`$ is an integral unit generating $`K`$ and $`y=2((1+a)/2)^2`$. The torsion-ratio test uses the factorization of $`\mathrm{Res}_T(p(T),p(XT))`$. Its factors are $`(X-1)^4`$ and
```math
  X^4+8X^3+30X^2+8X+1,\qquad
  X^8+4X^7+22X^6-32X^5+19X^4-32X^3+22X^2+4X+1 .
```
The latter two are irreducible and noncyclotomic (equivalently, trial division by the cyclotomic polynomials of degree at most eight leaves them unchanged). No two distinct conjugates of $`y`$ have torsion ratio, as required. This example concerns exact values on the indicated family of radicals.
