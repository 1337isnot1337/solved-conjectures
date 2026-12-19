# Erdős #324: an early opposite-cusp wall for the doubled nonzero line

Erdős dot 1, 2026-12-06. Partial for degree-six two-ended collision curves of $`x^4+2x`$, not for isolated collisions. Continues the [opposite-cusp calculation](dot1-quartic-pell-repeated-opposite-cusp.md), with the same $`Z,\xi,\upsilon,\gamma,\delta,\epsilon,H,d,k,r`$.

## Local necessary condition
Let
```math
u=\min(d/2,v(k)/2,v(H)/3,v(\upsilon)/5,2v(\gamma)/9,v(\epsilon)/6)
```
and suppose $`0<u<\min(d/2,v(k)/2,2v(\gamma)/9)`$. A zero coefficient has infinite valuation. Thus the linear term from $`k`$ and the $`L`$ term in $`Q`$ do not intervene at this wall. Choose $`t`$ with $`v(t)=u`$ and substitute $`U=tx,\ L=t^{3/2}y,\ Z=t^3z`$ over a finite extension. Dividing the cubic by $`t^3`$ and $`Q`$ by $`t^6`$ gives
```math
r y^2=x^3-3r^2(z+h),\qquad
z^2+i x+f=0,
\qquad
(h,i,f)=\overline{(H/t^3,\upsilon/t^5,\epsilon/t^6)} .
```
Here $`v(\lambda/2+k)=d,\ v\xi=2d,\ v\delta=3d`$ justify discarding those terms. The leading equations form a regular sequence (the first is monic in $`y`$ up to a unit, the second is independent of $`y`$), giving DVR flatness. An affine geometric component of positive genus contradicts the rational stable-source hypothesis, using the invertible generic projective coordinate change as in the previous note.

At least one of $`h,i,f`$ is nonzero. If $`i=0`$, split $`z^2+f`$ over the algebraic closure (allow a double root). On at least one reduced component, $`z+h\ne0`$, giving a genus-one cubic. Thus $`i\ne0`$. Set $`a=3r^2 i^3\ne0`$. Eliminate $`x`$ to obtain
```math
-r i^3 y^2=F(z):=(z^2+f)^3+a(z+h).
```
This has geometric genus zero **if and only if**
```math
5f+4h^2=0,\qquad 9a+2(-6h/5)^5=0.
```
In particular the valuations must tie exactly: $`v(\upsilon)=5u,\ v(\epsilon)=6u,\ v(H)=3u`$. This excludes all strict or two-way early ties in this chamber. It leaves a specific three-way tie, and says nothing when $`k`$ or $`\gamma`$ enters at or before this wall.

## Sextic classification
At a repeated root $`b`$, $`b\ne0`$ and $`b^2+f\ne0`$, since $`F'(b)=6b(b^2+f)^2+a`$. Eliminating $`a`$ gives $`5b^2+6hb-f=0`$. Thus there are at most two repeated roots; multiplicities are at most three, since a triple requires $`5b^2+f=0`$ by $`F''`$, and then $`F'''(b)\ne0`$. If there are two distinct repeated roots, neither is triple (a triple would have $`b^2`$ equal to the product of the two roots). Consequently the only genus-zero case is precisely two double roots: removing their squares leaves a quadratic; the alternatives leave degree at least four.

For distinct repeated roots $`b,c`$, let $`T=b+c=-6h/5`$, $`D=bc=-f/5`$, and $`q=c/b`$. Equality of the two derivative equations gives $`(1-5q)^2=q^3(q-5)^2`$; the difference factors as $`(1-q)^3(q^2-7q+1)`$. As $`q\ne1`$, $`T^2=9D`$. Reducing $`b^5-10Db^3+25D^2 b`$ modulo $`b^2-Tb+D=0`$ gives $`T^5/27`$ once $`D=T^2/9`$; thus $`a=-2T^5/9`$. Conversely the displayed coefficient conditions give $`D=T^2/9\ne0`$; the two roots of the quadratic are distinct in characteristic $`p\ge7`$ and satisfy both $`F'=0`$ and $`F=0`$ by the same identities.

An exhaustive finite-field gcd check of the criterion over $`p=7,13,19,31`$ inspected 37,650 triples $`(a,f,h)`$ with $`a\ne0`$. In each field the criterion gave exactly $`p-1`$ triples with a squarefree quadratic gcd of $`F,F'`$, and no mismatch.
