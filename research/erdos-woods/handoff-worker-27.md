# Final route notes from worker 27

The full three-term question and the absolute-length conjecture remain open here. The [logarithmic sieve](logarithmic-sieve.md) counts starts, the [coprimality argument](coprime-numerators.md) controls individual prime exponents, and the [rational-curve algorithm](rational-curve-test.md) can find all matches on a specified rational curve. The following observations record the last attempted routes.

## The even-start descent in the actual three-term question

Suppose $`x=2u,\ y=2v`$ give a triple with $`4\mid y-x`$. Then $`u,v`$ have the same parity. At both offsets zero and one, $`(u,v)`$ is an adjacent match: division by two preserves the odd support, and the two resulting parities agree at each offset. The remaining condition is $`\mathrm{rad}(2u+1)=\mathrm{rad}(2v+1)`$.

Neither $`(u,v)`$ nor $`(u+1,v+1)`$ can be powers of a common integer base. Indeed the [primitive-divisor argument](../../docs/erdos-woods-research.md) classifies an adjacent match having that property at either position. At the first position the sole possibility is $`u=2,v=8`$; at the second it gives $`v=u(u+2),\ u+2=2^j`$. The former belongs to the latter family as well. On this family $`2(2v+1)=(2u+1)(2u+3)-1`$, so the two odd middle terms are coprime and larger than one. Thus in particular the odd one of $`u,u+1`$ must contain at least two distinct odd primes. The middle term of the original triple and its other halved outer term also each need two distinct primes. The three relevant prime supports are disjoint except possibly at two in the original unscaled row; the middle term is odd, and the halved outer terms are consecutive. Consequently at least six distinct primes divide $`d=y-x`$ in this case. With odd starts the original three supports are already pairwise disjoint and each has at least two primes. A hypothetical triple with only five separation primes consequently requires even starts and $`v_2(d)=1`$. This descent loses one aligned position and does not settle that parity class.

## A missing prime power restricts the overlap of two translated windows

Let $`p`$ be odd, $`e=v_p(d)\ge1`$, and $`M=p^{e+1}\le k`$. At every term $`n=p^e t`$ of the smaller block for which $`n+M`$ is also in the block, the residue $`t(t+d/p^e)`$ must be a nonzero square modulo $`p`$. Indeed the [coprimality theorem](coprime-numerators.md) excludes $`t=0,-d/p^e`$ modulo $`p`$, which would place two multiples of $`M`$ in the same row. Apply the Hilbert product law to $`Q=(n+d)/n`$ and $`A=(n+M)/M`$. At an odd prime other than $`p`$, the symbol is one. Outside $`d`$ the arguments are units, and at primes of $`d`$ either $`Q`$ or $`A`$ is one modulo the prime. At two the [dyadic bound](mixed-symbols.md) gives $`16\mid d`$ since $`k\ge p^2\ge9`$. If $`v_2(n)\le1`$ then $`Q`$ is one modulo eight. If $`v_2(n)\ge3`$ then $`A`$ is one modulo eight. At valuation two both arguments are odd units congruent to one modulo four. All these symbols are one, as is the real symbol. At $`p`$, $`v_p(A)=-1`$ and $`Q`$ has residue $`(t+d/p^e)/t`$. This proves the assertion.

Only $`(p-3)/2`$ residues $`t`$ are allowed: $`1+(d/p^e)/t`$ ranges over all residues other than one for nonzero $`t`$. If $`k-M\ge p^e(p-1)/2`$, the overlap contains at least $`(p-1)/2`$ consecutive values of $`t`$, a contradiction. Hence $`M>2pk/(3p-1)`$. Together with the separate dyadic bound, every prime power through $`\lfloor 2k/3\rfloor`$ divides $`d`$. This still permits arbitrary multiples of the required prime powers.

## A second degree restriction for algebraic adjacent families

For an [adjacent family](adjacent-curves.md) write $`x=g(t)`$, $`y=f(t)`$, with degrees $`m<n`$. Apart from the classical graph, $`r=2m-n`$ is positive and less than $`m`$. Define $`M=g(g+1)/(f-g)`$, a polynomial of degree $`r`$ by the simple shared zeros of $`f-g`$. Set $`H=g+M`$. We have

```math
f=g(H+1)/M,\qquad f+1=(g+1)H/M .
```

Every root of $`H(H+1)`$ is a root of $`M(M-1)(M+1)`$ or the one unshared point $`a`$. Indeed away from $`M=0`$ a zero of $`H`$ gives $`f=-1`$, so either $`g=-1,\ M=1`$ or the point is unshared. At a zero of $`H+1`$ the same argument gives $`g=0,\ M=-1`$ or the point is unshared. The two fibers of a degree-$`m`$ polynomial contain at least $`m+1`$ distinct points by its derivative degree. Thus $`m\le3r`$.

Equality forces all $`3r`$ roots of $`M(M-1)(M+1)`$ simple and distinct from $`a`$, with $`g=-1`$ on $`M=1`$ and $`g=0`$ on $`M=-1`$. Write $`g=-(M+1)/2+(M^2-1)J`$, where $`\deg J=r`$. At each root of $`M`$, one of $`g,g+1`$ has a repeated zero since $`f-g`$ vanishes simply there. Hence $`g'=0`$ at all $`r`$ roots. Differentiating gives $`J'=-M'/2`$ there and thus identically. Both $`g`$ and $`f`$ are now functions of $`M`$, so birationality forces $`r=1`$. Use $`M`$ as parameter. The symmetry $`(f,g,M)\mapsto(-1-f,-1-g,-M)`$ allows $`g(0)=0`$. Then $`g`$ has a double zero at zero, a root at $`-1`$ and $`g(1)=-1`$, giving $`g=-M^2(M+1)/2`$. The polynomial $`H`$ has roots $`0,1,-2`$, and $`H+1`$ has roots $`-1,\sqrt2,-\sqrt2`$. There are too many unshared points. This excludes equality. Consequently **every nonclassical algebraic adjacent family satisfies $`n/m<5/3`$**. The other bound $`n/m>34/29`$ and the count on individual curves are in the [degree and parameter proof](adjacent-family-parameters.md). Isolated pairs are not classified by these bounds.

## Remaining gaps

The sieve permits exceptional integers and does not control all translated intervals uniformly in their starting point. Multiplicative independence is compatible with growing separation supports. I found no descent taking every full triple to a smaller full triple and no algebraic condition placing every triple on a finite list of curves. I have no proof or counterexample for either unrestricted statement.
