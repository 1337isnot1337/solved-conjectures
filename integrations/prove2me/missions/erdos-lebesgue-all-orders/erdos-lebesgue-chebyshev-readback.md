# Comparison of two cosine levels

Fix any real $`c`$ with $`0<c<2/\pi`$. Define
```math
 t=\frac{\pi c}{2},\qquad a=\frac{1-t^2}{1+t^2},\qquad
 S=\frac4\pi\arcsin(\sqrt a),\qquad R=\frac4\pi\arccos t .
```
Here $`0<t<1`$ and $`0<a<1`$. The square root is nonnegative.
Angles are in radians, with principal arcsine in $`[-\pi/2,\pi/2]`$
and principal arccosine in $`[0,\pi]`$. The constants depend on $`c`$
alone. Both endpoints of the range for $`c`$ are excluded.

For each natural number $`n`$, including zero, put
$`I_n=\{i\in\mathbb N:i<n\}`$. A map $`X:I_n\to\mathbb R`$ is a row
if $`-1\le X_i\le1`$ for every $`i\in I_n`$ and $`X_i\ne X_j`$ for
all distinct $`i,j\in I_n`$. No order on the values is required.
For every real $`b`$ define a map by
```math
 X^{(n,b)}_i=
 \cos\!\left(\frac{i\pi+\arccos\bigl((-1)^i b\bigr)}{n}\right)
 \quad(i\in I_n).
```
The arccosine argument is $`b`$ at even indices and $`-b`$ at odd
indices. For an argument at least one its value is zero, and for an
argument at most $`-1`$ it is $`\pi`$. Thus the formula is defined
even when $`|b|\ge1`$, where coincident values are possible.
At $`b=0`$ the coordinates are $`\cos((2i+1)\pi/(2n))`$, the
first-kind Chebyshev roots for $`n>0`$.

For any map $`X:I_n\to\mathbb R`$, any real $`x`$ and any real $`u`$, put
```math
 \Lambda_X(x)=\sum_{i\in I_n}
 \left|\prod_{\substack{j\in I_n\\j\ne i}}\frac{x-X_j}{X_i-X_j}\right|,
 \qquad
 L_X(u)=\lambda\{x\in[-1,1]:\Lambda_X(x)>u\}.
```
The absolute value encloses each entire product. All quotients are
real, with division by zero defined to give zero even for $`0/0`$.
In particular the formulas make sense without assuming the row condition.
Here $`\lambda`$ is ordinary Lebesgue measure, expressed as a real
length in $`[0,2]`$ since the set lies in the closed interval.
Equality with the threshold is excluded. For $`b\in\mathbb R`$ and
$`n\in\mathbb N`$ write
```math
 F_b(n)=L_{X^{(n,b)}}(c\log n),
```
using the real natural logarithm and interpreting $`n`$ and the
indices as reals in the real arithmetic. At zero the logarithm is
defined to be zero. The empty map is a row, with no angles to evaluate
and an empty sum of zero, so $`F_b(0)=0`$. For $`n=1`$ the sole
product is empty and equals one. The threshold is zero and $`F_b(1)=2`$.

The assertion for every $`c`$ in the stated open range is the
conjunction of the following four claims.

1. For every natural $`n>0`$, both $`X^{(n,a)}`$ and $`X^{(n,0)}`$
   are rows and $`R\le F_0(n)`$.
2. $`\displaystyle\lim_{n\to\infty}F_a(n)=S`$.
3. $`\displaystyle\lim_{n\to\infty}F_0(n)=R`$.
4. $`S<R`$, or explicitly
   $`\displaystyle\frac4\pi\arcsin\!\sqrt{\frac{1-t^2}{1+t^2}}
      <\frac4\pi\arccos t`$.

For each of the two pairs $`(b,B)=(a,S),(0,R)`$, the limit means that
for every real $`\varepsilon>0`$ there exists a natural $`N`$ such that
every natural $`n\ge N`$ satisfies $`|F_b(n)-B|<\varepsilon`$.
The lower bound at every positive $`n`$ concerns the root row alone.
The strict comparison concerns the limits. In particular the two
lengths agree at $`n=1`$.
