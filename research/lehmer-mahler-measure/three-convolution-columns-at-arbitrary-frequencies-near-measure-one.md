# Three convolution columns at arbitrary frequencies near measure one

Suppose $`P_j\in\mathbb Z[X]`$ and $`1<M(P_j)\to1`$. For **any** three distinct nonnegative exponents, possibly changing with $`j`$, take the matrix whose columns are the coefficient vectors of the three indicated monomial shifts of $`P_j`$, with zeros outside their supports. Its smallest singular value tends to infinity, uniformly over the choice of exponents. The conclusion includes one or two columns. It allows cyclotomic factors of unbounded degree and complex scalar coefficients in the singular-vector minimization.

The same conclusion holds for any fixed number of columns whose exponents are contained in an arithmetic progression of boundedly many sites. The common difference and the initial exponent are unrestricted. These assertions control the absolute filtered energy in the usual coefficient norm. They do not assert the existence of a bounded-energy filter on arbitrary inputs.

## Filters supported on dilates of a fixed interval

Fix $`k,C`$. Suppose $`m\ge1`$, $`R\in\mathbb C[Y]`$ has degree at most $`k`$ and coefficient $`\ell^2`$ norm one, and $`\|P(X)R(X^m)\|_2\le C`$. Reflect the interior zeros of $`R`$ and remove powers of $`Y`$ to obtain an outer polynomial $`R_o`$ with $`R_o(0)=1`$ and $`|R_o|=|R|/M(R)`$ on the circle. Since $`1=\|R\|_2\le2^k M(R)`$, the new energy is at most $`2^k C`$. Expand

```math
 P(X)=\sum_{v=0}^{m-1}X^vP_v(X^m),\qquad
 \sum_{v=0}^{m-1}\|R_oP_v\|_2^2\le4^k C^2 .
```

These integral residue classes have disjoint coefficient supports after filtering. Each nonzero slice has a first nonzero integer coefficient, which the filter with constant term one preserves. Hence at most $`\lfloor4^k C^2\rfloor`$ slices are nonzero. The [bounded-degree filter theorem](bounded-degree-filters-of-bounded-energy-force-a-mahler-gap.md) gives, with its fixed cyclotomic multiplier $`D_k`$ and its constant $`A(k,\cdot)`$,

```math
 \ell(D_k(X^m)P(X))
 =\sum_v\ell(D_k P_v)
 \le \lfloor 4^k C^2\rfloor A(k,2^k C).
```

Here $`\ell`$ denotes coefficient length. If the filter was outer with constant one at the start, use $`C`$ in place of $`2^k C`$ in both the count and the individual slice bound. A monomial shift of the whole filter affects neither the norm nor the number of terms. Because $`D_k(X^m)`$ is cyclotomic, the integral multiple on the left has exactly the original Mahler measure. Dobrowolski's fixed-term gap therefore excludes $`M(P)\to1`$ at bounded energy, regardless of $`m`$. [Dobrowolski, Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/83526).

## Three freely placed terms

Since $`P`$ has real coefficients, the squares of both the input and the output norms add across the real and imaginary parts of the filter coefficients. At least one real part or imaginary part, after normalization to coefficient norm one, has output norm no larger than the original one. Omit any resulting zero coefficients.

For three nonzero real coefficients write $`a,b,c`$ in order of decreasing absolute value. For two terms use $`c=0`$. Shift all exponents by that of $`a`$, allowing Laurent monomials. On the unit circle write the filter as $`a+bz+cw`$ with $`z=X^u`$, where $`u\ne0`$, and $`|w|=1`$. We have $`|a|\ge1/\sqrt3`$. If $`|b|\le1/(4\sqrt3)`$ then $`|a+bz+cw|\ge1/(2\sqrt3)`$, so $`\|P\|_2\le2\sqrt3 C`$ and $`\ell(P)\le12 C^2`$ by integrality. For the complementary range $`|ab|\ge1/12`$. The reverse triangle inequality gives

```math
 |a^2+b^2-c^2+ab(z+z^{-1})|
   =\left||a+bz|^2-c^2\right|
   \le(|a|+|b|+|c|)\,|a+bz+cw|.
```

Thus with $`m=|u|`$ and the real quadratic

```math
 T(Y)=1+\frac{a^2+b^2-c^2}{ab}\,Y+Y^2,
```

we have $`\|P(X)T(X^m)\|_2\le12\sqrt3 C`$. The constant term is one, so reflecting any interior roots to obtain an outer filter with constant one does not increase the circle norm. Apply the slice argument with $`k=2`$. This produces an integral multiple $`D_2(X^m)P`$ of bounded coefficient length. Its multiplier consists of $`\Phi_1^2\Phi_2^2\Phi_3\Phi_4\Phi_6`$ evaluated at $`X^m`$. The number of terms and the bound for the measure are independent of the three original exponents. A one-term filter gives the length bound directly.

There is a version for an integral host $`P_j`$ containing a nontorsion irreducible factor $`H_j`$ with $`\deg P_j=O(\deg H_j)`$ and $`M(H_j)\to1`$, with unrestricted other factors. Break a proposed filter into groups at gaps exceeding $`\deg P_j`$. The outputs from the groups have disjoint supports. Hence some group has output norm divided by coefficient norm no larger than the full filter. Its exponent width is at most $`2\deg P_j`$ for three terms. The preceding argument now produces either $`P_j`$ or a cyclotomic multiple of degree at most $`21\deg P_j`$ and bounded integer coefficient length. Indeed $`\deg D_2=10`$ and $`m\le2\deg P_j`$. The [coefficient ratio bound](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md) gives a positive gap for the prescribed factor because its degree is a fixed positive proportion of this multiple's degree. For columns in a bounded progression the same reasoning applies: if its step exceeds $`\deg P_j`$, the active columns are pairwise disjoint, while otherwise $`\deg D_k(X^m)\le(\deg D_k)\deg P_j`$.

## An explicit two-column estimate

Let $`P`$ itself have degree $`n>0`$, with no zero or root-of-unity roots, and let $`h=\log M(P)`$. For any pair of distinct frequencies the least singular value $`\sigma`$ satisfies

```math
                            \sigma\ge (512h)^{-1/4}.
```

After a common shift write the exponent gap as $`m>0`$. Both diagonal entries of the two-column Gram matrix are $`\|P\|_2^2`$ and its off-diagonal entry is real. Thus either $`(1-X^m)/\sqrt2`$ or $`(1+X^m)/\sqrt2`$ attains the least norm, including when that entry vanishes. For $`m\le n`$ the resulting **integer** multiple without the normalization has coefficient length at most its squared norm $`2\sigma^2`$, and its degree is at most $`2n`$. Its largest coefficient has magnitude at least one. The coefficient ratio bound gives $`h\ge1/(512\sigma^4)`$. If $`m>n`$ the columns are disjoint, $`\ell(P)\le\|P\|_2^2=\sigma^2`$, and the same bound follows already at degree $`n`$. For arbitrary cyclotomic padding the qualitative divergence in the preceding sections still holds. The three-column proof uses the noneffective compactness constant from the bounded-degree theorem.
