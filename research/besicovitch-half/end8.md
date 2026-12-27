# A support cannot end in an isolated arc above density 4/7

Work in the [measure model of Farag, Proposition 10](https://ems.press/content/serial-article-files/38009#page=6). Let $`X`$ be the support of a Radon measure $`\mu`$ in the plane such that for every $`x\in X`$, every $`r>0`$ and every bounded Borel set $`E`$,

```math
\mu(B(x,r))\ge cr,\qquad \mu(E)\le\operatorname{diam}E .
```

**Claim.** Suppose $`c>8/7`$. No injective rectifiable arc $`\gamma:[0,T]\longrightarrow X`$, $`T>0`$, can contain a relative neighbourhood in $`X`$ of its starting point. Here the parameter is arclength. The claim makes no assumption on tangents to the arc at that endpoint.

Write $`m=4/7`$, $`k=3/4`$, so $`m<c/2`$ and $`2mk=1-m(1-k)`$. Every compact subarc has mass at least $`c/2`$ times its length. This follows by differentiation of $`\mu`$ with respect to the length measure of that subarc and the almost everywhere unit density of the latter. In particular the diameter of any subarc of length $`v`$ is at least $`cv/2`$. It is at most half of $`v`$ plus half of the distance between its endpoints, by comparing the two routes after closing it by a segment.

## A growing diameter

Assume such an arc exists and set $`D(t)=\operatorname{diam}(\gamma[0,t])`$. There are arbitrarily small $`t>0`$ such that

```math
D(u)\ge D(t)+m(u-t)\qquad(t\le u\le T).
\tag{1}
```

Indeed minimize $`D(u)-mu`$ on $`[\varepsilon,T]`$. The minimizer is at most $`(1-m)\varepsilon/(c/2-m)`$ because $`cu/2\le D(u)\le u`$. Send $`\varepsilon`$ to zero.

For such $`t<T`$ there is $`x\in\gamma[0,t]`$ with $`|x-y|=D(t)`$ where $`y=\gamma(t)`$. To see this, take diametral pairs in the longer prefixes with $`u\downarrow t`$. By (1) a point of each pair lies beyond $`t`$ and hence tends to $`y`$. Use compactness for the other point.

## Forcing a return

For small enough $`t`$ the ball $`B(x,kD(t))`$ meets $`X`$ only in the given arc, since $`|x-\gamma(0)|\le t`$ and $`D(t)\le t`$. Measure lengths, parameters and mass in units of $`D(t)`$, so $`D(t)=1`$, $`|x-y|=1`$ and $`t\le1/m`$ from here on.

An independent reader of an earlier version suggested subtracting the last piece of the arc when estimating the mass inside this ball. Indeed the final piece of the prefix, of length $`1-k`$, stays outside $`B(x,k)`$ by the triangle inequality. The entire prefix has mass at most one, so its portion in the ball has mass at most $`1-m(1-k)=2mk`$. Since the ball has mass at least $`ck>2mk`$ there is a point

```math
w=\gamma(t+s),\qquad s>0,\qquad |w-x|<k .
```

By (1) the diameter of the enlarged prefix is at least $`1+ms`$. A pair realizing it cannot be in the old prefix. Nor can both points lie on the new piece. The diameter of that piece is at most $`(s+|w-y|)/2<(s+1+k)/2<1+ms`$. Therefore a realizing pair consists of $`z`$ in the old prefix and $`v=\gamma(t+\tau)`$ for some $`0<\tau\le s`$. In particular

```math
1+ms\le |z-v|,\qquad |v-y|\le\tau,\qquad |v-x|\le s+k-\tau .
\tag{2}
```

We have $`\tau\ge ms`$ since $`|z-y|\le1`$.

## The midpoint

Let $`P=(x+y)/2`$. Put $`a=|z-x|`$, $`b=|z-y|`$. Both are at most one, and $`a+b\le t`$. In fact if $`z`$ is between $`x,y`$ along the arc the bound follows from arclength. If it precedes $`x`$, the arc from $`z`$ to $`y`$ already has length at least $`a+1\ge a+b`$. Thus $`a+b\le7/4`$. The midpoint identity gives

```math
|z-P|^2=(a^2+b^2)/2-1/4
\le (1+(3/4)^2)/2-1/4=17/32<(73/100)^2 .
```

From (2) we must have $`|v-P|>27/100+ms`$. For $`s\ge3/2`$ this is impossible since

```math
|v-P|\le (|v-x|+|v-y|)/2\le (s+3/4)/2\le 27/100+4s/7 .
```

If $`0\le s\le3/2`$, the midpoint identity instead gives

```math
|v-P|^2\le \tfrac12\big((s+3/4-\tau)^2+\tau^2\big)-1/4 .
```

The right side is convex in $`\tau`$, so it is bounded by the greater of its values at $`\tau=s,ms`$. These are

```math
s^2/2+1/32,\qquad (25/98)s^2+(9/28)s+1/32.
```

Both are strictly below $`(27/100+4s/7)^2`$ on this interval. For the first comparison use $`s^2\le3s/2`$ on the negative quadratic term of the difference. For the second discard the positive quadratic term and use $`s\le3/2`$ on the negative linear term. This proves the claim.

The argument needs a neighbourhood contained in the arc. It leaves open a support with other components accumulating on the endpoint.
