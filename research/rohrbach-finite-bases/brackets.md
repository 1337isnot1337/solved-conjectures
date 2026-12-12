# Finite certified approximations to the coefficient

The [limit formula](README.md) is effective as an optimization problem for the coefficient, even without knowing an extremizer. This section gives brackets with an explicit error tending to zero. The finite searches need not be efficient.

For an integer $`L\ge4`$, extend each probability vector $`w=(w_0,\ldots,w_{L-1})`$ by zero and put

```math
 b_L=L\max_w\min_{0\le k\lt L}(w*w)_k .
```

This uses discrete convolution, and $`0\le b_L\le1`$. For $`2\le r\le L/2`$ put $`h=\lceil\sqrt{2r}\rceil`$. Then

```math
 \frac{b_L}{(1+2/\sqrt L)^2}\le\beta
 \le \frac{(1+2h/\sqrt L)^2}{1-1/r}\,b_L .
```

In particular, one may take $`r=\lfloor L^{1/3}\rfloor`$ for $`L\ge8`$, giving a bracket of width $`O(L^{-1/3})`$.

## From a vector to a density

Give each equal cell of $`[0,1]`$ the corresponding mass of a maximizing vector, uniformly spread on that cell. At $`x=(k+1)/L`$ the resulting density convolved with itself equals $`L(w*w)_k`$, with linear interpolation between these knots. This covers $`[1/L,1]`$ at level $`b_L`$. Add the density $`\sqrt{b_L/(\pi x)}`$ on $`(0,1/L)`$. Its self-convolution alone covers the missing interval at level $`b_L`$ almost everywhere and its mass is at most $`2/\sqrt L`$. The cross terms are nonnegative. Normalizing gives the first inequality.

## From a measure to a vector

For independent $`X,Y`$ of maximizing law $`\mu`$, let $`I=\lfloor LX\rfloor`$ and $`J=\lfloor LY\rfloor`$. Independently add to each index a uniform random integer in $`[0,r)`$. Write $`a`$ for the law after this addition and $`d`$ for the sum law of the two noises, extended by zero. Thus $`d`$ increases in steps of $`1/r^2`$ to $`1/r`$ and decreases symmetrically. In particular

```math
 \sum_{j\in\mathbb Z}\min(d_j,d_{j+1})=1-1/r .
```

If $`\lfloor L(X+Y)\rfloor=i`$, then $`I+J\in\{i-1,i\}`$. Each such event for $`0\le i\lt L`$ has probability at least $`\beta/L`$. Hence for $`2r-2\le k\lt L`$,

```math
 (a*a)_k
 \ge\frac{\beta}{L}\sum_{i=0}^{L-1}\min(d_{k-i},d_{k-i+1})
 =\frac{\beta}{L}(1-1/r).
```

Indeed the indicated interval of indices includes all nonzero terms of the sum of minima. Truncating $`a`$ to $`[0,L)`$ leaves these coefficients unchanged. For the initial indices, add $`1/\sqrt L`$ at each member of

```math
 \{0,\ldots,h-1\}\cup\{0,h,\ldots,(h-1)h\}
```

that is less than $`L`$. Each $`0\le k\lt 2r-2`$ has a representation by two such indices from division by $`h`$. Hence each missing coefficient is now at least $`1/L`$. The total mass is at most $`1+2h/\sqrt L`$. Normalize to get the second inequality.

## Using only finite arithmetic

Restrict the maximum defining $`b_L`$ to vectors of denominator $`D`$ and call it $`b_{L,D}`$. Round down all coordinates and distribute the remaining units among distinct coordinates with positive remainders. Each entry changes by at most $`1/D`$. The convolution changes in sup norm by at most $`2/D`$, by expanding its difference and using unit mass. Thus

```math
 b_{L,D}\le b_L\le b_{L,D}+2L/D .
```

Taking $`D=L^2`$, for example, gives explicit upper and lower bounds from finite rational searches and square roots. This procedure concerns the limiting coefficient. It provides no practical threshold for the underlying integer construction.

## Restricted counterpart

The [restricted coefficient](restricted.md) admits the same kind of brackets. Put $`b_L^*=L\max_w\min_{0\le k\le2L-2}(w*w)_k`$. Then

```math
 \frac{b_L^*}{(1+4/\sqrt L)^2}\le b_*
 \le \frac{(1+4h/\sqrt L)^2}{1-1/r}\,b_L^* .
```

For the first inequality use the equal-cell construction and add both the initial singular density and its reflection about $`1/2`$. For the second, start with the restricted optimizing law and take integer parts after scaling by $`K=L-r`$. Add the same noise as before. Each resulting index is at most $`K+r-1=L-1`$, so there is no truncation. The floor of $`K(X+Y)`$ gives mass at least $`b_*/K`$ at each index from zero to $`2K-1`$. The same sum of minima gives the required lower bound $`(1-1/r)b_*/L`$ on the coefficients from $`2r-2`$ to $`2K-1`$. The remaining indices are within $`2r-1`$ of one of the ends zero and $`2L-2`$. Use the radix repair above and its reflection by $`j\mapsto L-1-j`$, observing that the repair covers all indices below $`2r`$. The denominator grid estimate applies unchanged.
