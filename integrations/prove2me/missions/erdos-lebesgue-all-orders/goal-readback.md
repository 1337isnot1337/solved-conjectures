# A uniform lower bound for superlevel lengths

Fix any real numbers $`c`$ and $`b`$ satisfying $`c\ge 0`$ and $`0<b\le 2`$.

For a positive integer $`n`$, a row $`X=(X_0,\ldots,X_{n-1})`$ consists of exactly $`n`$ pairwise distinct real numbers in the closed interval $`[-1,1]`$, in any order. Nodes at either endpoint are allowed. For every real $`x`$, set
```math
\Lambda_X(x)=
\sum_{i=0}^{n-1}\left|
  \prod_{\substack{0\le j\lt n\\ j\ne i}}
       \frac{x-X_j}{X_i-X_j}
\right|.
```
Each product omits just the index $`i`$. Its denominators are nonzero by distinctness. The absolute value is taken separately for each product. For each real $`u`$, let
```math
L_X(u)=\lambda\bigl(\{x\in[-1,1]\mid \Lambda_X(x)>u\}\bigr),
```
where $`\lambda`$ is ordinary Lebesgue measure on the real line, so the full interval has length two. Both endpoints are tested, and equality with $`u`$ does not qualify.

The assertion is that
```math
\boxed{
 \Bigl[\text{for every integer } n\ge 1
 \text{ and every row } X \text{ of size }n,\quad
 L_X(c\log n)\ge b\Bigr]
 \quad\Longleftrightarrow\quad
 c\le \frac{2-b}{\pi}.}
```
Here $`\log`$ is the natural logarithm. The same $`c,b`$ must work for all sizes and all rows. Equality is allowed both in the lower bound on length and in the upper bound on $`c`$. If $`c>(2-b)/\pi`$, the assertion requires at least one positive integer $`n`$ and one row of that size for which the length is strictly less than $`b`$.

Size zero is excluded. At size one the empty product is one and $`c\log 1=0`$, so the qualifying set is the whole interval. For $`c=0`$ the threshold is zero at every size and the bound is asserted for every allowed $`b`$. For $`b=2`$ the uniform bound requires full measure, allowing a set of exceptions of measure zero, and the criterion holds exactly when $`c=0`$. The case $`b=0`$ is excluded.
