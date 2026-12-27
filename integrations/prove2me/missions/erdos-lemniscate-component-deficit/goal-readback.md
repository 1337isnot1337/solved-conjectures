# G1 — Statement of odd_degree_component_bounds

Let
```math
K=\{w\in\mathbb C:|w^2-100|=1\},\qquad I_n=\{0,\ldots,n-1\}.
```
For $`m\ge 2`$, write
```math
d_m(K)=\sup_{x:I_m\to K}
\left(\prod_{\substack{i,j\in I_m\\i\lt j}}|x_i-x_j|\right)^{2/(m(m-1))},
```
allowing repetitions. For a family $`z:I_n\to\mathbb C`$, let $`\mathcal C(z)`$ be the collection of connected components, in the subspace topology, of
```math
\left\{w\in\mathbb C:\left|\prod_{i\in I_n}(w-z_i)\right|\le 1\right\}.
```
When this collection is finite, write $`N(z)`$ for its cardinality viewed as a real number.

The statement asserts all three of the following.

**1.** $`K`$ is compact in $`\mathbb C`$.

**2.** As $`k\in\mathbb N`$ tends to infinity, $`d_{k+2}(K)`$ tends to $`1`$ in $`\mathbb R`$.

**3.** There exists a real constant $`C>0`$ such that for every positive odd natural number $`n`$, both assertions below hold.

For every $`z:I_n\to\mathbb C`$ with $`z_i\in K`$ for all $`i`$, allowing repetitions, $`\mathcal C(z)`$ is finite and
```math
     N(z)\le n+1-\frac{\sqrt n}{100}.
```

There exists an injective $`z:I_n\to\mathbb C`$ with $`z_i\in K`$ for all $`i`$ such that $`\mathcal C(z)`$ is finite and
```math
     n-C\sqrt n\le N(z).
```

The same $`C`$ works for every such $`n`$. The family in the existence assertion may depend on $`n`$. Both inequalities use real arithmetic.
