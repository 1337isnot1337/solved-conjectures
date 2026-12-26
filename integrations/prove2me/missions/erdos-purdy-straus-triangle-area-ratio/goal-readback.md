For any points $`p=(p_1,p_2)`$, $`q=(q_1,q_2)`$, and $`r=(r_1,r_2)`$ in $`\mathbb R^2`$, their triangle has unsigned real area
```math
 A(p,q,r)=\frac{\left|(q_1-p_1)(r_2-p_2)-(q_2-p_2)(r_1-p_1)\right|}{2}.
```
For any finite set $`S\subseteq\mathbb R^2`$, its set of positive areas is
```math
 P(S)=\{a\in\mathbb R\mid a>0\ \text{and there exist }p,q,r\in S
                       \text{ with }A(p,q,r)=a\}.
```
Each of the three points may be chosen independently, even repeatedly. Repetition or collinearity gives area zero, which is discarded. The order of the points does not affect the area, and equal areas give only one element of $`P(S)`$.

For any such $`S`$ and any real $`x`$, say that $`S`$ has area ratio $`x`$ if and only if there exist $`t,T\in\mathbb R`$ with
```math
 t,T\in P(S),\qquad
 t\le a\le T\ \text{for every }a\in P(S),\qquad
 x=T/t.
```
A set containing no noncollinear triple has no ratio, since neither extremum belongs to the empty set. This includes all sets of fewer than three points. Otherwise $`P(S)`$ is finite and nonempty, so $`0<t\le T`$ and the ratio is uniquely determined. A single distinct positive area gives ratio $`1`$. Collinear triples are allowed alongside positive-area triples.

For every natural number $`n\ge 6`$, let
```math
 R_n=\{x\in\mathbb R\mid
 \text{there exists a finite }S\subseteq\mathbb R^2
 \text{ with }|S|=n\text{ and area ratio }x\}.
```
Here $`|S|=n`$ counts exactly $`n`$ distinct points. Define
```math
 b_n=\left\lfloor\frac{n-1}{2}\right\rfloor .
```
Subtraction and division are performed in the natural numbers, with the remainder discarded, and the result is then regarded as a real number. Thus $`b_{2k}=k-1`$ and $`b_{2k+1}=k`$ for natural $`k\ge 3`$.

The assertion is that for every natural number $`n\ge 6`$, the least element of $`R_n`$ is $`b_n`$. Both of the following hold for each such $`n`$.

1. There exists a set of exactly $`n`$ points in the real plane with area ratio $`b_n`$.
2. For every real $`x`$, if there exists a set of exactly $`n`$ points in the real plane with area ratio $`x`$, then $`b_n\le x`$.

No assertion is made for $`n<6`$.
