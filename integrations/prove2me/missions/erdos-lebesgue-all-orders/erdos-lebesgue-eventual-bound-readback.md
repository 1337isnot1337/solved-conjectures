# A uniform lower bound for sufficiently large rows

Let
```math
 \gamma=\lim_{m\to\infty}
          \left(\sum_{k=1}^{m}\frac1k-\log m\right)
```
be the Euler–Mascheroni constant, with $`m`$ running through the
positive integers. All logarithms are natural, all fractions are real,
and natural numbers in real expressions are interpreted as reals.

For a natural number $`n`$, put $`I_n=\{i\in\mathbb N:0\le i<n\}`$.
A map $`X:I_n\to\mathbb R`$, written $`i\mapsto X_i`$, is a row if
$`X_i\in[-1,1]`$ for every index $`i`$ and $`X_i\ne X_j`$ whenever
$`i,j\in I_n`$ are distinct. Either endpoint is permitted, and the
coordinates may be listed in any order.

For every real $`x`$ and every real height $`u`$ define
```math
 \Lambda_X(x)=
 \sum_{i\in I_n}\left|
   \prod_{\substack{j\in I_n\\j\ne i}}
      \frac{x-X_j}{X_i-X_j}\right|,
 \qquad
 L_X(u)=\lambda\bigl(\{x\in\mathbb R:
      -1\le x\le1\ \text{and}\ u<\Lambda_X(x)\}\bigr).
```
Take the absolute value of each product before summation. The symbol
$`\lambda`$ denotes ordinary Lebesgue measure on the line, taken here
as a real length between zero and two. Points at the threshold are
excluded. The formulas also define values for maps with coincident
coordinates by the convention that division by zero gives zero.
Every denominator in the products for a row is nonzero.

The assertion is that for **every** real number $`d`$ satisfying
```math
 0\lt d<\gamma-\frac12
```
there exists a natural number $`N\ge2`$ such that for every natural
number $`n\ge N`$, for every map $`X:I_n\to\mathbb R`$ satisfying
the row condition, and for every real $`u>0`$,
```math
 \boxed{\displaystyle
  2-\frac{\pi u}{\log n+d}\ \le\ L_X(u).}
```
One choice of $`N`$ for a given $`d`$ must work simultaneously for all
these $`n,X,u`$. Both endpoints of the range of $`d`$ are excluded.
There is no upper restriction on $`u`$, and the conclusion permits
equality. The denominator is positive throughout the claimed range.
At $`u=2(\log n+d)/\pi`$ the lower bound is zero, and above that
height it is negative. In either case nonnegativity of length already
gives the inequality.

No assertion is made for $`u\le0`$ or for $`n<N`$. In particular
the bound never uses the zero or one node cases. The empty row has
$`\Lambda_X=0`$ by the empty sum convention, hence length two for
$`u<0`$ and zero otherwise. A single node gives $`\Lambda_X=1`$
by the empty product convention, hence length two for $`u<1`$ and
zero otherwise.
