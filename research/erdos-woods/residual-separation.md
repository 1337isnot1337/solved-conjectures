# The separation left after two aligned gcds

Define $`g_i=\gcd(x+i,y+i)`$ and $`d=y-x`$ for $`0\le i\le2`$ in a three-term match. For each $`i`$ let $`j,k`$ be the two other offsets and put

```math
T_i=\frac{d}{\mathrm{lcm}(g_j,g_k)}.
```

This is a positive integer. **For every fixed bound $`B`$, only finitely many full three-term matches can have $`\min_i T_i\le B`$.** The bound for the exceptional starts in this assertion is ineffective.

A sharper statement holds for each fixed finite set of primes $`S`$. Among full matches where $`x+i`$ is supported on $`S`$, as the larger start $`y`$ tends to infinity one necessarily has

```math
\frac{\log T_i}{\log y}\longrightarrow 1 .
```

Thus placing bounds on only the *two other* gcds' residual separation excludes an infinite family even as all primes used at these two positions may vary.

## A fixed set of primes at one position

Fix $`i,S`$ and write $`u=x+i`$, $`v=y+i`$. Both are positive $`S`$-units. For every $`\epsilon>0`$ the two other gcds satisfy $`g_j,g_k\le y^\epsilon`$ apart from finitely many full matches. Here is the application of Corvaja and Zannier, including its exceptional curves. [Corvaja and Zannier, Proposition 2](https://arxiv.org/pdf/math/0311030)

For $`h=j-i\ne0`$, use the rational $`S`$-units $`U=-u/h`$, $`V=-v/h`$, adjoining primes dividing $`h`$ to the finite set if necessary. At the finite places the negative logarithms in their proposition detect common numerator divisibility of $`U-1,V-1`$. Their sum with the sign reversed is at least $`\log\gcd(u+h,v+h)-\log |h|`$. This follows prime by prime from the valuations of $`(u+h)/h`$ and $`(v+h)/h`$. Adding the archimedean contribution can only increase the nonnegative sum. The two rational heights are bounded by $`\log(y+2)+O(1)`$.

The proposition bounds that sum by an arbitrarily small multiple of the maximum height, apart from finitely many points and finitely many one-dimensional algebraic subgroups. The inverse images of these subgroups under the displayed affine changes of coordinates lie on finitely many fixed proper algebraic curves in $`(x,y)`$. After clearing denominators, their equations have the form $`U^a=V^b`$ with fixed integers $`a,b`$ not both zero. The [fixed-curve theorem for the full three-term condition](../../docs/erdos-woods-research.md) gives only finitely many matches on each. Using a slightly smaller exponent to absorb the additive constants proves the claim on $`g_j`$, and the same argument applies to $`g_k`$.

The rational $`S`$-unit $`u/v`$ is different from one, with exponents $`O(\log(y+2))`$. Matveev's estimate, as used in the [changing-prime argument](changing-primes.md), gives $`1-u/v\gg_S(\log(y+2))^{-C_S}`$ with an effective constant $`C_S`$. Hence $`\log d/\log y\to1`$. Since $`\mathrm{lcm}(g_j,g_k)\le g_jg_k\le y^{2\epsilon}`$ off a finite set, and $`\epsilon`$ is arbitrary, this gives $`\log T_i/\log y\to1`$.

## How a bound on the residual forces a fixed set of primes

We have $`\gcd(g_i,g_j)\mid i-j`$, from the difference of the smaller terms. Thus $`\gcd(g_i,\mathrm{lcm}(g_j,g_k))`$ divides two. As $`\mathrm{lcm}(g_0,g_1,g_2)`$ divides $`d`$, it follows that $`g_i\mid 2T_i`$. Equal radicals give $`\mathrm{rad}(x+i)=\mathrm{rad}(g_i)`$. If $`T_i\le B`$, every prime of $`x+i`$ therefore belongs to the fixed set of primes at most $`2B`$. The limit just proved implies that there are only finitely many such matches. Taking the union over the three positions proves the first assertion.

## Comparison with two-term families

For an adjacent pair with starts $`x,y`$, the integer $`d/(g_0g_1)`$ is exactly the numerator of $`d/(x(x+1))`$ in lowest terms. This is because $`x`$ and $`x+1`$ are coprime and $`\gcd(d,x+j)=g_j`$.

On any fixed algebraic curve, that numerator is bounded over **all** its adjacent matches. If there are infinitely many, take the [birational parametrization](adjacent-curves.md) as $`x=g(t),y=f(t)`$. The difference $`f-g`$ is a constant times the polynomial radical of $`g(g+1)`$. Consequently $`(f-g)/(g(g+1))=c/M(t)`$ for a fixed polynomial $`M\in\mathbb Q[t]`$ and a nonzero rational constant $`c`$. The coordinate $`t`$ is regular on the affine normalization and hence integral over $`\mathbb Q[f,g]`$. Clearing denominators in a monic equation shows that $`N t`$ is a rational integer at integral matches for a fixed positive integer $`N`$, away from the finitely many singular points. The denominators of $`M(t)`$ are therefore uniformly bounded. This bounds the reduced numerator of $`c/M(t)`$. A curve with finitely many adjacent matches already has a finite bound.

For the classical two-term family $`d/(g_0g_1)=1`$, and Makowski's pair $`(75,1215)`$ has the same value. For a full three-term match the two overlapping adjacent pairs have normalized numerators $`T_2,T_0`$. The finiteness theorem permits these to grow without bound and does not exclude a single exceptional triple.
