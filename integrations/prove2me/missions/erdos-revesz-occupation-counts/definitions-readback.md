# D1. Definitions for the occupation statistics

Write $`\mathbb N=\{0,1,2,\ldots\}`$. The sample space is $`\Omega=\{\mathrm{false},\mathrm{true}\}^{\mathbb N}`$ with the product σ-algebra of the discrete two-point spaces. The measure `fairBits` is the countable product probability measure assigning each bit value probability $`1/2`$ in each coordinate, independently across coordinates.

For every path $`\omega\in\Omega`$ and every $`n\in\mathbb N`$, define the following quantities pathwise.

**Position.** Let $`X_i(\omega)`$ equal $`+1`$ for a true bit at index $`i`$ and $`-1`$ for a false bit. The integer position is
```math
  S_n(\omega)=\sum_{0\le i\lt n} X_i(\omega).
```
Thus $`S_0=0`$ and bit $`i`$ gives the step from time $`i`$ to time $`i+1`$.

**Local time.** For each $`x\in\mathbb Z`$, the number of visits to $`x`$ is
```math
  L_n(x)=\#\{k\in\mathbb N:0\le k\le n,\ S_k=x\}.
```
Both the initial and the terminal times count.

**Site count.** Set $`V_n=\{S_k:0\le k\le n\}`$. For every $`r\in\mathbb N`$, define
```math
  C_n(r)=\#\{x\in V_n:L_n(x)=r\}.
```
Each distinct visited site contributes at most once. The intended use is for positive $`r`$, and the definition gives $`C_n(0)=0`$.

**Once-crossed edges.** Let $`e_i=\min(S_i,S_{i+1})`$, the smaller endpoint of the undirected edge $`\{e_i,e_i+1\}`$. Write $`E_n=\{e_i:0\le i<n\}`$. The statistic is
```math
  U_n=\#\{x\in E_n:\#\{i\in\mathbb N:0\le i\lt n,\ e_i=x\}=1\}.
```
Crossings in either direction count toward the same edge. There are exactly $`n`$ step indices in this count, none at $`n=0`$.

**Scaled site count.** For every $`r\in\mathbb N`$, take the real quotient $`C_n(r)/(\log n)^2`$, with both natural numbers in the quotient converted to reals and $`\log`$ the natural logarithm. The formula is defined even at $`n=0,1`$. Lean uses $`\log 0=0`$ and division by zero gives zero, so the scaled value is zero at both indices.

For an arbitrary function $`g:\mathbb R\to\mathbb R`$, two predicates are defined separately.

**1.** **Boundary profile.** There exist real numbers $`a>0`$, $`b>0`$ and $`T\ge3`$ such that $`g(s)\le g(t)`$ whenever $`T\le s\le t`$ and, for every real $`t\ge T`$,
```math
   a\log(\log t)\le g(t)\le b\log(\log t).
```
The same closed half-line works for monotonicity and both bounds.

**2.** **Finite tail integral.** There exists a real $`T\ge3`$ such that the real function
```math
   t\longmapsto \frac{g(t)\sqrt{g(t)}\exp(-g(t)/2)}{t}
```
is Lebesgue integrable on $`[T,\infty)`$, meaning almost everywhere strongly measurable for the restricted measure with finite integral of its absolute value. The square root is the real square root extended by zero for negative arguments. This predicate has its own cutoff and does not assume the boundary profile.

Neither predicate imposes any condition below its chosen cutoff.
