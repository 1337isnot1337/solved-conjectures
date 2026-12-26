# Limit of the infimum of the lengths

Let $`c`$ be any fixed real number with $`c\ge0`$. For every natural
number $`n`$, including zero, put $`I_n=\{i\in\mathbb N:0\le i<n\}`$.
A row of size $`n`$ is a map $`X:I_n\to\mathbb R`$ such that
$`-1\le X_i\le1`$ for each $`i\in I_n`$, and $`X_i=X_j`$ implies
$`i=j`$ for every pair of indices. The order of the coordinates is
arbitrary and the interval includes its endpoints.

For any such map, define for each real $`x`$ and real $`u`$
```math
 \Lambda_X(x)=\sum_{i\in I_n}
   \left|\prod_{\substack{j\in I_n\\j\ne i}}
          \frac{x-X_j}{X_i-X_j}\right|,
 \qquad
 L_X(u)=\lambda\{x\in[-1,1]:u<\Lambda_X(x)\}.
```
The product omits only the index $`i`$. The absolute value applies
to the whole product. All quotients are real. The convention that
division by zero gives zero makes the expression meaningful for
repeated coordinates as well, although these are excluded from the
rows. The measure $`\lambda`$ is ordinary Lebesgue measure on the
real line, yielding a finite real length in $`[0,2]`$. Points where
$`\Lambda_X(x)=u`$ are excluded.

For each $`n`$ form the set of real numbers
```math
 A_n(c)=\{r\in\mathbb R:\ \exists X:I_n\to\mathbb R,
    \ X\text{ is a row and } r=L_X(c\log n)\},
 \qquad m_n(c)=\inf A_n(c).
```
Here $`\log`$ is the real natural logarithm of the real value of $`n`$,
with $`\log 0=0`$ by convention. The infimum is the greatest lower
bound of the lengths for that size. It need not be assumed attained,
and the choice of row is unrestricted across different sizes.
The set is nonempty for every $`n`$. The empty map is a row for
$`n=0`$, and for $`n\ge1`$ one can take $`X_i=i/n`$ in real arithmetic.
All lengths are bounded below by zero.

The assertion for every such $`c`$ is
```math
 \lim_{n\to\infty}m_n(c)=\max\{0,\,2-\pi c\}
 =\begin{cases}
   2-\pi c & 0\le c<2/\pi,
   \\ 0 & c\ge2/\pi .
 \end{cases}
```
Explicitly, for every real $`\varepsilon>0`$ there is a natural
$`N`$, allowed to depend on $`c`$ and $`\varepsilon`$, such that
every natural $`n\ge N`$ satisfies
```math
 \left|m_n(c)-\max\{0,2-\pi c\}\right|<\varepsilon .
```
At $`c=2/\pi`$ the limit is zero, with no requirement that any
finite-size infimum vanish. There is no assertion for negative $`c`$.

At $`n=0`$ the empty sum is zero and the threshold is zero, so
$`A_0(c)=\{0\}`$. At $`n=1`$ the empty product is one and the
threshold is zero, so $`A_1(c)=\{2\}`$. For $`c=0`$ the threshold
vanishes at every size. For any nonempty row, at a node the
corresponding product equals one, and away from all nodes every
factor is nonzero. Thus $`\Lambda_X(x)>0`$ everywhere for such a row,
and $`m_n(0)=2`$ for every $`n\ge1`$.
