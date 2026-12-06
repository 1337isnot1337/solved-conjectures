# Sparse filters must concentrate four frequencies in a short interval

Let $`P_j`$ be integer polynomials of degrees $`n_j`$ with $`1<M(P_j)\to1`$. For fixed $`s`$, take any $`s`$ distinct nonnegative shifts of each $`P_j`$ and use their coefficient vectors as matrix columns. Suppose the smallest singular values stay bounded. Then, on a subsequence, **four of the shifts lie in an interval of length $`o(n_j)`$**. Those four cannot all be covered by a progression with boundedly many sites if they are the only shifts in their cluster and carry a nonvanishing share of the coefficient norm of a minimizing filter. The common step in this statement is arbitrary.

In particular for exactly four columns the entire span of their exponents must be $`o(n_j)`$. For any fixed $`s`$ the least singular value tends uniformly to infinity if every interval of length $`\epsilon n_j`$ contains at most three sites, for any fixed $`\epsilon>0`$. This is an absolute norm estimate on convolutions with $`P_j`$. It applies to polynomials with arbitrary cyclotomic factors. It does not assert that some four shifts always give bounded energy.

## Separating the contributions from distinct intervals

We use coefficient norms and allow common monomial shifts without changing a norm. Here is the general separation statement. Suppose the number of nonzero terms of $`R_j`$ and their absolute coefficients are bounded, and for some fixed positive integer $`k`$,
```math
                            \|P_j R_j^k\|_2\le C .
```
After a subsequence, every distance between exponents divided by $`n_j`$ has a limit in $`[0,\infty]`$. Group exponents whose limiting distance is zero. Each group occupies an interval of width $`o(n_j)`$, and distinct groups are eventually separated by at least $`\epsilon n_j`$ for some $`\epsilon>0`$. Let $`A_j`$ denote the sum of the terms in any one group. There is a positive integer $`q`$, fixed on this subsequence, with
```math
                            \sup_j\|P_j A_j^q\|_2<\infty .
```
The same $`q`$ can be used for all groups by raising the smaller powers, since all coefficient lengths are bounded. The proof works for arbitrary coefficient vectors $`P_j`$ of degree $`n_j`$.

Take the leftmost group $`A`$ with exponent interval $`[u,v]`$, and write $`R=A+B`$. If $`B`$ is nonzero, let its smallest exponent be $`w`$. Choose a fixed positive integer $`L`$ with $`L(w-v)>n+(k-1)L(v-u)`$ for all large indices. This is possible by the width and separation assumptions. The polynomial $`A^L-(-B)^L`$ equals $`R`$ times a polynomial of bounded coefficient length, by the difference of powers identity. Therefore $`P(A^L-(-B)^L)^k`$ has bounded coefficient norm. Its term $`P A^{Lk}`$ is supported at indices at most $`n+Lkv`$. Every other summand starts at an index at least $`L((k-1)u+w)`$, which is strictly larger. Disjointness gives the desired bound on $`P A^{Lk}`$.

It remains to remove this first group without disturbing the estimate on the others. Expand $`B^{k+Lk-1}=(R-A)^{k+Lk-1}`$. Every term is divisible by $`R^k`$ or by $`A^{Lk}`$, with bounded coefficient length for the remaining factors. The triangle inequality for convolution gives a bound on $`\|P B^{k+Lk-1}\|_2`$. Iterating on the remaining groups proves the separation statement, even if all coefficients in the first group tend to zero.

## Groups with three terms or with a bounded number of progression sites

Normalize the initial filter to $`\|R_j\|_2=1`$. At least one group has norm bounded below on a subsequence. We claim that **each** such group must contain at least four exponents, and its exponents cannot lie in an arithmetic progression of boundedly many sites on any further subsequence.

For a group supported in a bounded progression with step $`m`$, write $`A=X^u S(X^m)`$. The degree of $`S`$ is bounded, and $`\|S^q\|_2\ge\|S\|_2^q`$ by the monotonicity of circle norms. Apply the [progression filter theorem](three-convolution-columns-at-arbitrary-frequencies-near-measure-one.md#filters-supported-on-dilates-of-a-fixed-interval) to the normalized polynomial $`S^q`$. This contradicts bounded energy of $`P A^q`$.

For at most three sites in arbitrary positions, the three-term argument also works for every fixed power $`q`$. Write $`A=A_1+iA_2`$ with real coefficient vectors. Since $`P`$ is real, $`\|P\bar A^q\|_2=\|P A^q\|_2`$, where the bar conjugates coefficients. On the circle, each $`|A_i|^{2q}`$ is bounded by $`(|A|^{2q}+|\bar A|^{2q})/2`$ using convexity. The real component of larger coefficient norm therefore retains bounded energy after taking its $`q`$-th power, and its norm stays bounded away from zero. Normalize that component. Order its three coefficients $`a,b,c`$ by decreasing absolute value and fill missing terms with zero. If $`|b|\le1/(4\sqrt3)`$, the resulting filter is uniformly bounded below on the circle, so $`\|P\|_2`$ stays bounded. Its integral coefficient length is then bounded by its squared norm, contradicting the fixed-term Mahler gap.

Otherwise $`|ab|\ge1/12`$. Up to a monomial, the filter is $`a+bX^m+cX^v`$ with $`m\ne0`$. The difference of the squared magnitudes of its two summands $`a+bX^m`$ and $`cX^v`$ is
```math
             a^2+b^2-c^2+ab(X^m+X^{-m}) .
```
Its absolute value on the circle is at most $`\sqrt3`$ times the absolute value of the real filter, by the reverse triangle inequality. Dividing by $`ab`$, shifting and taking the $`q`$-th power gives bounded energy for $`P(X) T(X^{|m|})^q`$, with $`T`$ a monic quadratic of constant coefficient one. Its power has bounded degree and coefficient norm at least one. The progression theorem again gives a contradiction. [Three-term comparison](three-convolution-columns-at-arbitrary-frequencies-near-measure-one.md#three-freely-placed-terms). [Dobrowolski's fixed-term gap, Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/83526).

## A spectral consequence for several independent filters

Suppose more generally the $`r`$-th singular value counted from the bottom stays bounded for a fixed set of $`s`$ columns varying with $`j`$. Let the sizes of the groups of exponents be $`s_1,\ldots,s_e`$. Then
```math
                         r\le\sum_{b=1}^e\max(0,s_b-3).
```
Indeed keep at most three columns per group, retaining exactly $`\min(s_b,3)`$. The minimum singular value on the retained columns tends to infinity by the separation theorem. Deleting $`d`$ columns can destroy at most $`d`$ independent bounded singular directions, by intersecting their subspace with the coordinate space of retained columns. This proves the inequality. More generally one can keep every site in each group lying on a progression with a bounded number of sites, independently of the progression step in the other groups, and keep three in each remaining group. The resulting codimension again bounds $`r`$.

Thus the open four-column question is concentrated at scales between a bounded progression and the polynomial degree. The separation argument by itself gives neither a bounded-energy filter for every small-measure candidate nor a uniform gap for all integer polynomials.
