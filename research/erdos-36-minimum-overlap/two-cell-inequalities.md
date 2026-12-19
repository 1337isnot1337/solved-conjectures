# The exact range of a pair of ordered overlap integrals

Two cells can contribute to adjacent signed lag bands. Let $`x,y:[0,1]\to[0,1]`$ have prescribed means $`a,b`$, respectively, and define
```math
X=\int_{u\lt v}x(u)(1-y(v))\,du\,dv,\qquad
Y=\int_{u\lt v}(1-x(u))y(v)\,du\,dv.
```
These integrals for a selected cell pair are defined even when its two means do not sum to one. Their attainable set is compact, convex and centrally symmetric. The following formula for its supporting lines gives sharp necessary constraints on every cell pair in the [lag-band problem](eight-bands.md).

## Nonnegative weights

For $`\alpha,\beta\ge0`$ with $`w=\alpha+\beta>0`$ put
```math
\delta=\lvert a+b-1\rvert,\qquad p=\max(a,1-b),\qquad q=\max(b,1-a),
\qquad H=\max(\alpha p,\beta q).
```
Let $`M_*`$ be $`H/w`$ clipped to the interval $`[\delta,\min(p,q)]`$. The sharp maximum at these means is
```math
\max(\alpha X+\beta Y)=
\frac{\alpha p^2+\beta q^2}{2}-\frac{wM_*^2}{2}+(M_*-\delta)H.
```

To prove it, use types $`U=00,V=11,S=10,T=01`$ with the pointwise densities in the [four-band proof](four-bands.md). Write the four masses as $`c,d,s,t`$ in that order. Take independent samples of the phase within the four types, denoted by the same capital letters, and let $`z=\Pr(V\lt U)`$. Empty types may again be assigned arbitrary atomless sampling distributions. For $`M=\max(c,d)`$ and $`m=\min(c,d)`$,
```math
d-c=a+b-1,\qquad m=M-\delta,\qquad s=p-M,\qquad t=q-M.
```
Exactly the values $`\delta\le M\le\min(p,q)`$ have four nonnegative masses with these means.

Expansion of $`X`$ by phase order gives
```math
X=s^2/2+cs\Pr(S\lt U)+ds\Pr(V\lt S)+cdz.
```
The two probabilities sum to at most $`1+z`$. Weight their sum by the smaller of $`c,d`$ and bound the remaining probability by one. The corresponding expansion of $`Y`$ uses $`\Pr(U\lt T),\Pr(T\lt V)`$, whose sum is at most $`2-z`$. This proves the simultaneous inequalities
```math
X\le(p^2-M^2)/2+mpz,\qquad
Y\le(q^2-M^2)/2+mq(1-z).
```
For any prescribed masses and $`0\le z\le1`$ the two right sides are attained together. If $`c\ge d`$ use consecutive blocks of types $`V,S,U,T,V`$ with the first $`V`$ block of mass $`dz`$. If $`d\ge c`$ use $`U,T,V,S,U`$ with the last $`U`$ block of mass $`cz`$. The other blocks have the indicated remaining masses. Empty blocks can be removed. When one of $`c,d`$ is zero the terms involving $`z`$ vanish. These are binary profiles and direct substitution gives both upper endpoints. Maximizing the weighted sum over $`z`$ produces $`(M-\delta)H`$. The remaining concave quadratic in $`M`$ attains its maximum at $`M_*`$, proving the formula.

## The other supporting lines

Reversing both profiles in phase maps the pair to
```math
\bigl(a(1-b)-X,\ (1-a)b-Y\bigr).
```
This gives central symmetry and the support in directions with two negative weights. For mixed directions, the largest $`X`$ and the smallest $`Y`$ are attained simultaneously by putting both colors $`x,y`$ on initial intervals of lengths $`a,b`$. With $`y`$ fixed the coefficient of $`x(u)`$ in $`X`$ is nonincreasing, and the coefficient in $`Y`$ is nondecreasing. After moving $`x`$ to the left, moving $`y`$ to the left improves the same two objectives since their coefficients in $`y`$ are respectively nonincreasing and nondecreasing. Integrating the two initial intervals gives
```math
X_{\max}=a(1-b)-(a-b)_+^2/2,\qquad Y_{\min}=(b-a)_+^2/2.
```
Phase reversal gives the opposite corner.

## Why every point of the convex range is attainable

The finite representation proof for two cells preserves their means and both of these outer triangle integrals. Its compactness argument works before imposing balance. Hence the attainable set is compact. It contains the center $`(a(1-b)/2,(1-a)b/2)`$ given by constant profiles. It also contains the whole segment from the center to each attainable point. Indeed, run the two profiles, rescaled in time, on a common initial interval of length $`\lambda`$. On the remainder take both profiles constant at their respective means. The within-block and cross-block triangle terms show that the displacement from the center becomes $`\lambda^2`$ times its original value. [Finite representation](lag-bands.md)

It suffices to show that every face on the boundary of the convex hull is attainable. For two strictly positive weights, the strict concavity in $`M`$ fixes $`M=M_*`$. Attaining the support requires equality in both upper inequalities. When $`m>0`$ and $`\alpha p\ne\beta q`$ this fixes $`z`$ at zero or one. When the weights tie, varying $`z`$ in the two block constructions fills the entire possible supporting segment. At $`m=0`$ the bounds are independent of $`z`$. The reflected argument covers two negative weights. With strict mixed weights the simultaneous corner already described is the only maximizing pair.

Consider the face at $`X=X_{\max}`$. If $`a\ge b`$, the maximizing $`M=\min(p,q)=q`$ forces $`t=0`$. Also $`z=1`$ whenever $`cd>0`$, so $`Y=0`$. If $`a\lt b`$, then $`M=p`$, $`s=0`$ and $`t=b-a`$. To attain the maximum put all $`V`$ before all $`U`$. The minimum $`Y=t^2/2`$ occurs by placing $`T`$ between them. The maximum on this face is $`t^2/2+tM`$, by the bound for $`Y`$ with $`z=1`$, or by the same bound independent of $`z`$ when $`cd=0`$. Moving any fraction of $`T`$ from the middle to before $`V`$ when $`d\ge c`$, or to after $`U`$ when $`c\ge d`$, interpolates linearly between those values. Thus the whole face is attained, including when a block is empty. Complementing both profiles interchanges $`X,Y`$ and covers the horizontal face. Reflection supplies the two opposite faces. All boundary points are accounted for, and the segments from the center fill the convex hull.

This range describes an isolated pair. For three or more cells the same cell can occur in several pairs. Shared means, first moments and compatible phase orders impose further constraints. [How the pairs enter the eight-band problem](eight-bands.md) · [Exact finite checks](check_bands.py)
