# A1077 · Definitions read-back

Write $`\mathbb N=\{0,1,2,\ldots\}`$. All logarithms are natural. The notation $`\lfloor y\rfloor_+`$ means the integer floor truncated below at zero. In real expressions, natural numbers are read as reals where needed. Division by zero has value zero.

## Draws and walks

**1.** **Draw.** A draw $`\omega`$ is an infinite sequence indexed by $`\mathbb N`$, each entry in the closed real interval $`[0,1]`$.

**2.** **drawLaw.** The measure on draws is the countable product of Lebesgue measure on the unit interval, one factor per coordinate. Thus the coordinates are independent and uniform on $`[0,1]`$.

**3.** **walk.** For a draw $`\omega`$ and $`n\in\mathbb N`$, the integer $`S_n(\omega)`$ is the sum of the first $`n`$ steps, indexed from $`0`$ through $`n-1`$. Step $`i`$ is $`+1`$ if $`\omega(i)<1/2`$ and $`-1`$ if $`\omega(i)\ge 1/2`$. In particular $`S_0=0`$.

## Pieces of a walk

Fix a draw and suppress it in the notation.

**4.** **pieceEnds.** At a natural horizon $`n`$, form the finite set
```math
   E_n=\{b\in\mathbb N:1\le b\le n,\ S_b=0\ \text{or}\ b=n\}.
```
Every positive horizon is included once, even when the walk is away from zero there. $`E_0`$ is empty.

**5.** **pieceLength.** For any natural $`b`$, let $`a_b`$ be the largest $`a`$ with $`0\le a<b`$ and $`S_a=0`$, taking zero if the set is empty. The length is $`L_b=b-a_b`$ in natural numbers. The search excludes $`b`$ even when $`S_b=0`$. At $`b=0`$ the length is zero.

**6.** **coveredLength.** For natural $`n,k`$, the covered length is
```math
   C_{n,k}=\max_{A\subseteq E_n,\ |A|\le k}\ \sum_{b\in A} L_b.
```
The empty choice contributes zero. Each selected endpoint contributes separately, including when several endpoints have the same length.

## Real functions

**7.** **lowerTransform.** For every real $`t`$, let
```math
   H(t)=\int_{(0,1)} \exp(-t/u^2)\,du.
```

**8.** **tailTransform.** For every real $`s`$, let
```math
   T(s)=\int_{(1,\infty)} \bigl(\exp(s/v^2)-1\bigr)\,dv.
```
Both integrals are real-valued Lebesgue integrals over the indicated open sets. The integral is assigned zero when the integrand is not integrable there.

**9.** **rho.** For every real $`x`$, take the real infimum
```math
   \rho(x)=\inf\left\{\frac{H\bigl(s\cdot(x/(1-x))\bigr)}{1-T(s)}
                    :s\in\mathbb R,\ s>0,\ T(s)<1\right\}.
```
The real infimum convention gives zero for an empty set or a set unbounded below.

**10.** **rankWeight.** For real $`x`$ and natural $`k`$, the weight is $`w_x(k)=\rho(x)^k/\sqrt{k}`$, with the real square root. This includes $`w_x(0)=0`$.

## Indices for a function

Take any function $`f:\mathbb N\to\mathbb N`$.

**11.** **occupiedCells.** This is the set of pairs $`(k,j)\in\mathbb N^2`$ with $`k>0`$ for which at least one natural $`n>0`$ satisfies both $`f(n)=k`$ and $`\lfloor k\log n\rfloor_+=j`$. A pair occurs only once regardless of the number of witnesses. The second coordinate can be zero.

**12.** **blockMinimum.** At any natural $`j`$, take the infimum in $`\mathbb N`$ of
```math
    \{ f(n): n\in\mathbb N,\ n>0,\ \lfloor\log n\rfloor_+=j\}.
```
This is the least value occurring in the block, allowing zero. The natural-number infimum of an empty set is zero.
