# How many congruence classes do independent point choices give?

Start with a fixed finite planar set and $`t\ge1`$ disjoint pairs of further points. Adjoin one point from each pair, making all $`2^t`$ choices. There are at least $`\lceil t/2\rceil`$ different values of the sum of squared pairwise distances. In particular there are at least that many congruence classes. The lengths of the pairs need not be equal.

This counts distinct scalar invariants even when all configurations have the same distance set. It applies to the replacements in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-91-minimizers/README.md.

## A product of linear forms

Let $`v_1,\ldots,v_t`$ be nonzero vectors in the plane, and let $`g`$ be a standard two-dimensional Gaussian. There is a set $`I`$ of $`2p\ge t-2`$ indices with

```math
\mathbb E\prod_{i\in I}(v_i\cdot g)\ne0.
```

Pair off as many parallel vectors as possible within each unoriented direction. Up to a nonzero constant the product of the paired forms is a nonzero polynomial $`W`$ which is everywhere nonnegative. There remain $`m`$ mutually nonproportional linear forms. When $`m=0`$, use all the paired forms. Otherwise let $`b`$ be the largest even integer strictly less than $`m`$. Products of $`b`$ distinct remaining forms span all homogeneous binary forms of degree $`b`$. Indeed, take $`b+1`$ of the forms and omit one in turn. On a nonzero vector annihilated by the omitted form, only the corresponding product is nonzero. This gives $`b+1`$ independent products, the dimension of that space.

Some such product has nonzero integral against $`W`$ times Gaussian measure, since the integral of $`W(g)(g_1^2+g_2^2)^{b/2}`$ is strictly positive. Using its indices and all the original pairs discards at most two forms. This proves the claim, allowing an empty product.

## The top coefficient

Write the chosen points as $`z_i+\sigma_i v_i`$ with $`\sigma_i\in\{-1,1\}`$. If there are $`l`$ points in a configuration, the squared-distance sum is

```math
Q=l\sum_x|x|^2-\left|\sum_x x\right|^2.
```

As a polynomial in the signs, after replacing $`\sigma_i^2`$ by one, its quadratic coefficients for $`i<j`$ are $`-2v_i\cdot v_j`$. For the set $`I`$ just constructed, the coefficient of $`\prod_{i\in I}\sigma_i`$ in the multilinear reduction of $`Q^p`$ is

```math
(-2)^p p!\sum_{\text{pairings of }I}
\prod_{\{i,j\}\text{ paired}} v_i\cdot v_j
=(-2)^p p!\,\mathbb E\prod_{i\in I}(v_i\cdot g).
```

Only disjoint quadratic terms can contribute at degree $`2p`$. The last identity follows by comparing the coefficient of $`\prod_{i\in I}u_i`$ in the Gaussian identity

```math
\mathbb E\exp\left(\sum_{i\in I}u_i(v_i\cdot g)\right)
=\exp\left(\tfrac12\left|\sum_{i\in I}u_i v_i\right|^2\right).
```

If $`Q`$ took at most $`p`$ values, a monic polynomial of degree $`p`$ would vanish on its range. Substitution of $`Q`$ would leave the nonzero coefficient above unchanged, since lower powers have degree less than $`2p`$. This contradicts uniqueness of the multilinear representation on the sign cube, which follows by orthogonality of the sign monomials. Thus $`Q`$ takes at least $`p+1\ge\lceil t/2\rceil`$ values.

## Consequences at a strict increase

Use the notation of the replacement argument. A host $`Y`$ has $`n+r`$ points and $`k+1`$ distances, with $`f(n)=k<f(n+1)`$. One distance $`d`$ occurs on $`e`$ pairs. Suppose the largest subset avoiding $`d`$ has size $`n-h`$. Here $`h\ge0`$ by the strict increase. Starting with such a largest subset, its complement has size $`r+h`$. The independent replacement count gives at least $`t=2(r+h)-e`$ simultaneous binary choices when $`t>0`$. This only needs maximal size among sets avoiding $`d`$.

If $`f(n-h)=k`$, all choices minimize at that size and have the common positive distance set $`\Delta(Y)\setminus\{d\}`$. Similarity then implies congruence. Hence the number of similarity classes at size $`n-h`$ is at least

```math
\left\lceil\frac{2(r+h)-e}{2}\right\rceil.
```

When $`h=0`$ this counts classes at the strict increase itself. When $`h>0`$ it gives information only at the smaller size. For instance, if $`e\le2r-3`$ and $`f(n-h)=k`$, there are at least $`h+2`$ classes at size $`n-h`$. Transferring these classes to size $`n`$ would need an extension argument.
