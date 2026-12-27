# D1 — Definitions

Write $`I_k=\{0,\ldots,k-1\}`$ for the ordered index set of a natural number $`k`$, with $`I_0=\varnothing`$. Absolute value denotes the complex modulus.

## twoOvals

This is the set
```math
\{w\in\mathbb C : |w^2-100|=1\}.
```

## feketeDiameter

For every subset $`K\subseteq\mathbb C`$ and every $`m\in\mathbb N`$, define the real number
```math
\mathop{\mathrm{feketeDiameter}}(K,m)=
\sup_{\mathbb R}\left\{
\left(\prod_{i\in I_m}\prod_{j\in I_m}
\begin{cases}
|x_i-x_j| & i\lt j,
\\ 1 & i\ge j
\end{cases}\right)^{\frac{2}{m(m-1)}}
\;\middle|\;
x:I_m\to\mathbb C,\quad \forall i\in I_m,\ x_i\in K
\right\}.
```
All indexed families are allowed, including those with repetitions. Each pair of indices with $`i<j`$ contributes its distance once. The power is the real power, with $`m`$ converted to a real number before subtraction and multiplication in the exponent. Division by zero gives zero and an empty product is one. The real supremum is taken with Lean's convention of zero for an empty set or a set unbounded above.

## ClosedComponents

For any $`n\in\mathbb N`$ and any family $`z:I_n\to\mathbb C`$, give
```math
S_z=\left\{w\in\mathbb C :
\left|\prod_{i\in I_n}(w-z_i)\right|\le 1\right\}
```
the subspace topology from $`\mathbb C`$. Then $`\mathop{\mathrm{ClosedComponents}}(z)`$ denotes the type of connected components of $`S_z`$, namely the quotient of its points identifying two points exactly when they lie in the same connected component of $`S_z`$.
