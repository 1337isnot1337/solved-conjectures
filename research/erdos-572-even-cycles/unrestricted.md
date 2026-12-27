# Eight-cycles for arbitrary prime-field quadratic columns

Let $`F=\mathbb F_q`$, $`q=p^m`$ odd and $`q>3`$. Points $`(x,u,v,z)`$ and lines $`(y,s,t,r)`$ are two copies of $`F^4`$. The equations for incidence are

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g_y(x).
```

**Theorem.** Suppose that after removing a common function of $`x`$, each column $`g_y`$ has degree at most two in prime-field coordinates. There is no restriction on how the coefficients depend on $`y`$. Then this graph contains a simple eight-cycle.

[Hughes](https://doi.org/10.5281/zenodo.25618738) treats every function over prime fields of order at least five and explicitly leaves proper odd extensions open. This theorem handles all quadratic columns over such extensions. It removes the bound on the coefficient functions in [our earlier argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/form.md) and includes characteristic three. Arbitrary higher-degree columns over proper extensions, [Lazebnik–Wang Problem 11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds28/pdf/#page=15) and [Erdős problem 572](https://www.erdosproblems.com/572) remain open.

## The quadratic part

Absorb the common function of $`x`$ into the last point coordinate and the column constants into the last line coordinate. Write $`P_i=p^i`$, $`0\le i<m`$. Then

```math
g_y(x)=B_y(x)+Q_y(x),\qquad
Q_y(x)=\sum_{i\le j}a_{ij}(y)x^{P_i+P_j},
```

with arbitrary additive maps $`B_y`$. Indeed $`x^{P_i}`$ form a basis over $`F`$ for linear functions of the prime-field coordinates, by polynomial independence and dimension. Their pairwise products are independent too, since the exponents are distinct for unordered pairs and strictly below $`q`$. Use $`a_{ji}=a_{ij}`$.

Suppose there is no eight-cycle. A point-to-point step of size $`b`$ along a line of direction $`y`$ adds $`b(1,y,y^2)`$ in the first three coordinates and $`g_y(x+b)-g_y(x)`$ in the last. Four nonzero steps with consecutive directions different, including across the last and first steps, give a simple eight-cycle if they close. Indeed opposite points cannot coincide by independence of two direction vectors. Coincident opposite lines would put two different points of the intervening step on a line of a different direction, which is impossible.

For $`b,c\ne0`$, alternating directions $`y,w`$ with steps $`b,c,-b,-c`$ therefore shows that the map

```math
y\longmapsto Q_y(b+c)-Q_y(b)-Q_y(c)
```

is a permutation. Summing over $`y`$ gives zero, also when $`b`$ or $`c`$ is zero. By independence of the products $`b^{P_i}c^{P_j}`$ and odd characteristic this implies

```math
\sum_{y\in F}a_{ij}(y)=0
\tag{1}
```

for every pair.

## Two families of paths

For a list $`L`$ of $`q-1`$ distinct field elements we have

```math
\mathcal H(L)=\sum_{\ell\in L}\ell^2+\left(\sum_{\ell\in L}\ell\right)^2=0.
```

The missing value is the negative of the sum, and the sum of squares over the whole field is zero. We apply this to two-step paths with a common displacement in the first three coordinates. The last displacements must be distinct if both the initial directions and the final directions are pairwise distinct across paths. Otherwise one path followed by the reverse of another would give the forbidden word.

Fix $`M\in F`$, any initial first point coordinate $`U`$ and $`T\ne0`$. Use each of the following lists.

1. Fix a nonsquare $`C`$. For each $`s\ne0`$, put $`t=C/s`$ and $`\tau=-t/(s-t)`$. Use directions $`M+s,M+t`$ and steps $`\tau T,(1-\tau)T`$. Since $`s\ne t`$ the two directions differ and both steps are nonzero. The displacement in the first three coordinates is $`T(1,M,M^2-C)`$. From the last displacement subtract $`g_M(U+T)-g_M(U)`$.
2. For $`d\ne0`$, use directions $`M+d,M-d`$ with steps $`T/(2d),-T/(2d)`$. The first three displacement coordinates are $`(0,T,2MT)`$. Use the last displacement unchanged.

In both cases the identity $`\mathcal H=0`$ holds for every $`U,T`$, since at $`T=0`$ the whole list is zero.

For each ordered pair $`i,j`$ take the coefficient of $`U^{2P_j}T^{2P_i}`$. All displacement terms involving $`U`$ have the form $`U^{P_\ell}T^{P_k}`$. The coefficient of $`U^{2P_j}`$ comes only from two terms with $`\ell=j`$. Their products have degree at most $`2q/p<q`$ in $`T`$, and the required $`T`$ exponent forces both $`k=i`$. This extraction is valid even at $`p=3`$, since the degree in $`U`$ is likewise below $`q`$. Thus $`\mathcal H`$ vanishes on the list of coefficients of $`U^{P_j}T^{P_i}`$ in each family.

Put $`a(Y)=a_{ij}(Y)^{p^{m-i}}`$ as a field-valued function, so $`a^{P_i}=a_{ij}`$. The coefficients just obtained are, up to a common factor of two if $`i=j`$, the $`P_i`$-th powers of the following entries, respectively:

```math
E_s=\tau a(M+s)+(1-\tau)a(M+t)-a(M),
\qquad
J_d=\frac{a(M+d)-a(M-d)}{2d}.
```

Indeed the mixed terms come from the polar form applied to $`U`$ and each separate step size, irrespective of the accumulated earlier steps. The common factor is nonzero. Frobenius preserves the identities, so $`\mathcal H(E)=\mathcal H(J)=0`$. We also have $`\sum_y a(y)=0`$ by (1).

The [two-moment lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/moments.md) proves that any such $`a`$ has ordinary degree at most two. Its proof includes a [characteristic-seven calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/seven.md).

## Returning to scalar columns

For $`i\ne j`$ the two orders of the pair put $`a_{ij}`$ in both spans

```math
\langle 1,Y^{P_i},Y^{2P_i}\rangle,\qquad
\langle 1,Y^{P_j},Y^{2P_j}\rangle .
```

Only constants are common. Each diagonal coefficient belongs to the corresponding single span. Removing another common function of $`x`$, the quadratic part is therefore

```math
Q_y(x)=A(yx^2)+B(y^2x^2)
```

with two additive maps $`A,B`$ independent of $`y`$. The alternating word forces $`A(t)+B(st)\ne0`$ whenever $`t\ne0`$ and $`s\in F`$. Indeed $`s=y+w`$ and $`t=2(y-w)bc`$ range independently over these sets. Taking $`s=0`$ makes $`A`$ invertible. If $`B(h)\ne0`$, choose $`t=A^{-1}(-B(h))`$ and $`s=h/t`$, a contradiction. Thus $`B=0`$.

Apply $`A^{-1}`$ to the last point and line coordinates. This gives columns $`yx^2`$ plus arbitrary additive maps. They contain an eight-cycle by the [scalar argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/odd.md) for $`p\ge5`$ or its [characteristic-three extension](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/three.md). This proves the theorem.
