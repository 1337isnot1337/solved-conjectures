# Nodes, interpolation and length

Let $`n`$ be any nonnegative integer. A list $`X`$ assigns a real number $`X_i`$ to each index $`i=0,\ldots,n-1`$. It is a row if the entries are pairwise distinct and every entry satisfies $`-1\le X_i\le 1`$. Either endpoint is allowed. The order is arbitrary. The empty list is a row.

For any such list of real numbers and any real $`x`$, define its Lebesgue function by
```math
\Lambda_X(x)=\sum_{i=0}^{n-1}
  \left|\prod_{\substack{0\le j\lt n\\ j\ne i}}
  \frac{x-X_j}{X_i-X_j}\right|.
```
For a nonempty row the products are the cardinal interpolation polynomials of degree at most $`n-1`$. Take the absolute value of each whole product before adding. An empty product is one, so a one-entry list has constant function one. An empty sum is zero, so the empty list has constant function zero. The formula also applies to lists that fail the row condition, with division by zero defined to give zero.

For any real threshold $`u`$, define
```math
L_X(u)=\lambda\bigl(\{x\in[-1,1]\mid \Lambda_X(x)>u\}\bigr),
```
where $`\lambda`$ is ordinary Lebesgue length on the real line, expressed as a real number between zero and two. The interval includes both endpoints. Points where the function equals the threshold are excluded. For the empty list the length is two if $`u<0`$ and zero otherwise. For a one-entry list the corresponding cutoff is $`u<1`$.

For any real $`a`$, define the level list $`C_{n,a}`$ by
```math
 C_{n,a}(i)=\cos\!\left(\frac{i\pi+\arccos((-1)^i a)}{n}\right),
 \qquad 0\le i\lt n.
```
Here $`\arccos`$ takes values in $`[0,\pi]`$, with value zero for arguments at least one and $`\pi`$ for arguments at most $`-1`$. For $`n=0`$ there are no entries to evaluate. For $`n\ge 1`$ and $`|a|<1`$, the angle for index $`i`$ lies strictly between $`i\pi/n`$ and $`(i+1)\pi/n`$. Its cosine gives the solution in that angular cell of $`T_n(x)=a`$, where $`T_n(\cos\theta)=\cos(n\theta)`$. At $`a=0`$ the entries are the first-kind Chebyshev roots $`\cos((2i+1)\pi/(2n))`$. When $`|a|\ge 1`$, the formula uses cell boundaries and entries can coincide.
