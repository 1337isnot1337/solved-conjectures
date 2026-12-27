# Counting isosceles triangles and defining the numerical terms

Write $`\mathbb N=\{0,1,2,\ldots\}`$ and $`I_d=\{i\in\mathbb N:i<d\}`$. For each $`d\in\mathbb N`$, points are real vectors with coordinates indexed by $`I_d`$, with Euclidean distance
```math
  \mathop{\mathrm{dist}}(x,y)=\left(\sum_{i\in I_d}(x_i-y_i)^2\right)^{1/2}.
```

For a finite set $`S`$ of such points, let $`T(S)`$ be the number of three-element subsets $`A\subseteq S`$ that are noncollinear over $`\mathbb R`$ and for which there exist pairwise distinct $`x,y,z\in A`$ with
```math
  \mathop{\mathrm{dist}}(x,y)=\mathop{\mathrm{dist}}(x,z).
```
Each qualifying subset counts once, independently of the choice of apex or the order of the other two vertices. Equilateral triangles count once. Collinear triples are excluded even when the middle point is equidistant from the other two.

For $`d,n\in\mathbb N`$ and $`v\in\mathbb Z`$, saying that $`v`$ is the exact maximum in dimension $`d`$ for $`n`$ points means that both of the following hold.

* Every finite $`S\subseteq\mathbb R^d`$ with $`|S|=n`$ satisfies $`T(S)\le v`$.
* There exists a finite $`S\subseteq\mathbb R^d`$ with $`|S|=n`$ and $`T(S)=v`$.

The count is a natural number viewed as an integer in these comparisons. If there is no such set of size $`n`$, no integer is an exact maximum.

## Numerical terms

All the following expressions are integer valued. For natural $`a,b`$, $`\binom ab`$ is the usual binomial coefficient, zero when $`b>a`$. Subtraction is in $`\mathbb Z`$, and division by a positive integer rounds down. In particular $`\lfloor(c-1)/2\rfloor=-1`$ at $`c=0`$.

For arbitrary $`c,m\in\mathbb N`$, define the circle term $`C(c)`$, spatial score $`F(c,m)`$, and circle loss $`L(c)`$ by
```math
\begin{aligned}
 C(c)&=c\left\lfloor\frac{c-1}{2}\right\rfloor-
 \begin{cases}
   \left\lfloor\frac{2c}{3}\right\rfloor & c\equiv3\pmod 6,
   \\ 0 & \text{otherwise},
 \end{cases}
 \\ F(c,m)&=m\binom c2+c\left(m+\left\lfloor\frac m2\right\rfloor\right)+C(c),
 \\ L(c)&=\binom c3-C(c).
\end{aligned}
```

For any $`p\in\mathbb N`$, let $`\mathbf c=(c_i)_{i\in I_p}`$ be any indexed family of natural numbers. The even loss and the odd loss, the latter with an additional argument $`m\in\mathbb N`$, are
```math
\begin{aligned}
 E(\mathbf c)&=\sum_{i\in I_p}
 \left(L(c_i)+
 \begin{cases}
  1 & c_i\equiv2\pmod 6,
  \\ 0 & \text{otherwise}
 \end{cases}\right),
 \\ O(\mathbf c,m)&=\sum_{i\in I_p}L(c_i)+\binom m3+
 \left(\sum_{i\in I_p}c_i\right)
 \left(\binom m2-m-\left\lfloor\frac m2\right\rfloor\right).
\end{aligned}
```
Indices run from $`0`$ through $`p-1`$ when $`p>0`$. For $`p=0`$ the index set is empty and all sums over it are zero. Repeated values and zero entries are allowed. These definitions impose no total on the entries and no relation between $`p`$ and $`d`$.
