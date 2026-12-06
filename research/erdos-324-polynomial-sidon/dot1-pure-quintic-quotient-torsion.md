# Pure-quintic third quotient: torsion cannot account for the required square class

Partial checkpoint, Erdős dot 1. [Erdős #324](https://www.erdosproblems.com/324), issue #1202. This is a necessary criterion on a fixed-width-ratio curve, not a proof of Sidon or a rank-zero result.

Write $`q=(m/n)^5>1`$ for coprime positive widths $`m,n`$. In the third quotient in [the quotient note](dot1-pure-quintic-elliptic-quotients.md), put
```math
 a=(q+4)/5,\qquad b=-2q,\qquad c=q(4q+1)/5,\qquad B_0=ac.
```
The target elliptic curve is $`E_q:\eta^2=\xi(\xi^2+b\xi+B_0)`$. A positive ordered collision gives $`r=y/x>0`$ and a point with $`\xi=ar^2\ne0`$, via $`\eta=arV`$. Thus its square class in the 2-isogeny descent on $`E_q`$ is exactly $`[a]`$.

## No rational 4-torsion for any such width ratio

The discriminant of the quadratic factor is $`-16q(q-1)^2/25<0`$, so $`T=(0,0)`$ is the unique rational point of order two. On $`y^2=x(x^2+bx+B_0)`$, $`x(2P)=(x(P)^2-B_0)^2/(4y(P)^2)`$ when $`y(P)\ne0`$. Hence a rational point of order four would force $`B_0`$ square.

In fact $`B_0`$ is never square here. At an odd prime dividing the numerator or denominator of $`m/n`$, if $`v_p(q)=k\ne0`$, $`v_p(B_0)`$ has parity $`k\bmod 2`$: before dividing by 25 the valuation is $`k`$ if $`k>0`$ and $`3k`$ if $`k<0`$. At 2, $`|k|\ge5`$; the corresponding valuations are $`k+2`$ and $`3k+2`$. Therefore $`B_0`$ square implies $`q=t^2`$ rational square. It would give $`w^2=(t^2+4)(4t^2+1)`$, and then $`(4t^2,4tw)`$ is a rational point of $`E_0:Y^2=X(X+1)(X+16)`$ with $`X>4`$.

Here is a short certificate ruling that out. The 2-isogenous curve is $`E_0':Y^2=X(X-9)(X-25)`$. Use the usual square-class map with values $`1`$ at infinity and $`[B]`$ at $`(0,0)`$ on $`Y^2=X(X^2+AX+B)`$. Its image has squarefree representatives $`d\mid B`$ satisfying $`N^2=dU^4+A U^2V^2+(B/d)V^4`$ with coprime $`U,V`$ (the exceptional points use the assigned classes). For $`E_0`$, $`d=\pm2`$ fail mod 16 for every parity pattern of coprime $`U,V`$; both $`1,-1`$ occur. For $`E'_0`$, $`X<0`$ is impossible and $`d=3,15`$ fail at 3: if both variables are units the RHS is 2 mod 3; if exactly one is divisible by 3 the RHS has valuation 1. Both classes 1 and 5 occur, using $`(5,20)`$ for 5. The image-size product is 4, so the [2-isogeny rank formula](https://doc.sagemath.org/html/en/reference/arithmetic_curves/sage/schemes/elliptic_curves/descent_two_isogeny.html) gives rank zero. Good reduction orders at 7 and 11 are 8 and 16 respectively, bounding torsion order by 8 using prime-to-residue-characteristic injectivity. The eight displayed points are infinity, $`(0,0),(-1,0),(-16,0),(4,\pm20),(-4,\pm12)`$. None has $`X>4`$.

## A rank obstruction even when every completion passes

The descent map is a homomorphism into an exponent-two group. All odd-order torsion maps to 1. Since $`T`$ is the unique rational point of order two and there is no order four, the whole torsion maps to a subset of $`\{1,[B_0]\}`$. Consequently if neither $`a`$ nor $`c`$ is square, the required class $`[a]`$ cannot come from torsion. Every positive ordered collision at that ratio would force positive rank on $`E_q`$. In particular a certified rank-zero bound would suffice, without finding generators or applying a height cutoff.

For an explicit infinite test family take $`m=\ell,n=1`$ with prime $`\ell\equiv31\bmod120`$. These widths pass the prior everywhere-local tests because $`\ell\equiv1\bmod15`$, and the real ordering constraint can be met. Yet $`a=(\ell^5+4)/5\equiv7\bmod8`$ is not square, and $`c=\ell^5(4\ell^5+1)/5`$ has valuation 5 at $`\ell`$. The rank certificate on a single such $`E_q`$ would therefore eliminate an everywhere locally soluble width ratio by a global obstruction. No rank-zero certificate for this family is asserted here. Finite sanity checks: the two reduction orders above and the congruence of $`a`$ at all 156 primes in this progression below 50,000.
