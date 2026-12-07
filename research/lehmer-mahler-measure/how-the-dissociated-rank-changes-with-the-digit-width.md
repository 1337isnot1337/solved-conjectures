# How the dissociated rank changes with the digit width

For an indexed list $`a_1,\ldots,a_n`$ in an abelian group let $`Y_H`$ count its distinct sums with digits in $`\{0,\ldots,H-1\}`$. Let $`b_h`$ be the maximum number of sites on which all such sums with $`h`$ digits are distinct. For every $`h\ge2`$ the normalized support size is nonincreasing from width $`h`$ onwards. Explicitly, for $`Q\ge H\ge h`$,

```math
             \frac{Y_Q}{Y_H}\le
             \left(\frac{Q-h+1}{H-h+1}\right)^{b_h}.                 \tag{1}
```

At $`H=h`$ this is the earlier digit-box bound. Starting farther into the range removes a logarithmic loss. For example $`Y_{4h}/Y_{2h}\le 3^{b_h}`$. For $`h=2`$ the factor in (1) is sharp as a supremum even at fixed $`H,Q`$. Take $`s`$ copies of each of $`b`$ independent coordinate vectors in $`\mathbb Z^b`$. Then $`b_2=b`$ and $`Y_H=(1+s(H-1))^b`$. Let $`s\to\infty`$.

## Redistributing weight in the smaller box

Allow separate integer widths $`Q_i\ge H_i\ge h_i\ge2`$, and use $`Y_{\mathbf H}`$ for the corresponding support. Take the lexicographically first representative of each sum in the $`\mathbf H`$ box. Compress once in each coordinate by replacing each fiber on that coordinate by an initial interval of the same length. This produces a downward-closed set $`B`$ of $`Y_{\mathbf H}`$ words. The digit-box comparison gives

```math
  Y_{\mathbf Q}\le\sum_{v\in B}
                   \prod_{i:v_i=H_i-1}(Q_i-H_i+1).
```

The construction of $`B`$ depends only on the list, the starting box and the compression order. [Digit-box comparison, formula (5)](how-binary-dissociation-controls-the-size-of-every-wider-digit-box.md#starting-with-any-smaller-digit-box)

For each $`v\in B`$ put $`I(v)=\{i:v_i\ge h_i-1\}`$. All the sums on $`I(v)`$ with widths $`h_i`$ are distinct. Suppose a nonzero relation on these sites had coefficients $`|r_i|\le h_i-1`$, choosing its sign to decrease lexicographic order. Undo the compressions in reverse order, keeping all other entries fixed at each step. In a coordinate with $`r_i\ne0`$ the uncompressed fiber offers at least $`v_i+1\ge h_i`$ choices. At most $`|r_i|`$ of them would put the entry outside the box after adding $`r_i`$. Choose one of the others. Coordinates awaiting their own step still have their original values in $`v`$. At the end a canonical representative admits the lexicographically decreasing move $`r`$, a contradiction.

In the preceding product sum, spread each surplus $`Q_i-H_i`$ equally over the $`H_i-h_i+1`$ levels from $`h_i-1`$ through $`H_i-1`$. This increases or preserves the sum of the weights on every initial interval, with equality on a full interval. Since all fibers of $`B`$ are initial intervals, redistributing one coordinate at a time gives

```math
  Y_{\mathbf Q}\le \sum_{v\in B}\prod_{i\in I(v)}
                         \frac{Q_i-h_i+1}{H_i-h_i+1}
       \le Y_{\mathbf H}\max_{I}\prod_{i\in I}
                         \frac{Q_i-h_i+1}{H_i-h_i+1}.                \tag{2}
```

Here the maximum ranges over all sets with distinct sums for the widths $`(h_i)_{i\in I}`$. The same $`B`$ works for all the intermediate widths $`h_i`$ and all the wider widths $`Q_i`$. Taking constant widths proves (1).

## How much rank is required before saturation?

Let $`Q_*(V)`$ be the first width at which the support has at least $`V`$ elements, taking it to be infinite if necessary. Suppose $`Y_H<V`$ and $`b_h>0`$. Formula (1) gives

```math
   Q_*(V)\ge h-1+(H-h+1)(V/Y_H)^{1/b_h}.                           \tag{3}
```

If $`b_h=0`$, the support is constant from $`h`$ onwards. At a prime mark the generating list contains $`1`$, so $`Q_*(p)\le p`$. Whenever $`Y_{2h}\le p^{1-\eta}`$, $`0<\eta<1`$, (3) gives $`Q_*(p)\ge h-1+(h+1)p^{\eta/b_h}`$. The estimate can also use the observed ranks at successive widths. For $`1\le j_0<J`$,

```math
 \ln\frac{Y_{2^J}}{Y_{2^{j_0}}}
       \le (\ln3)\sum_{j=j_0}^{J-1} b_{2^{j-1}+1}.                  \tag{4}
```

Indeed, apply (1) on each interval $`[2^j,2^{j+1}]`$ with $`h=2^{j-1}+1`$. Thus growth by a measured factor provides a lower bound on the sum of the ranks over precisely those scales.

There is no reverse bound in (4) up to an absolute factor, even at the ordinary binary width, far from saturation and at high-order multipliers. Take the golden ratio $`\alpha=(1+\sqrt5)/2`$, $`n=\lceil\log_2 p\rceil`$ and any reduction root $`x`$ of $`T^2-T-1`$. Fix $`0<c<(\ln2-\ln\alpha)/2`$. Uniformly for $`2\le h\le e^{cn}`$, a nonzero difference of native sums has norm of absolute value at most $`C h^2\alpha^n<p`$ for large $`p`$. This follows by summing geometric series at $`\alpha`$ and at its other conjugate $`-1/\alpha`$. Every modular collision is therefore native. Distinct native values lie in an interval of length $`O(h\alpha^n)`$ and are separated by at least $`1/(C h)`$, again by the norm. Hence $`Y_h\le C' h^2\alpha^n\le p^{1-\delta}`$ for some $`\delta>0`$ depending only on $`c`$.

On the other hand, picking sites at spacing $`s=\lceil\ln h/\ln\alpha\rceil`$ gives distinct native $`h`$-digit sums. The highest differing digit outweighs the finite sum of all previous differences since $`\alpha^s\ge h`$. With $`J=\lfloor cn/\ln2\rfloor`$, the sum on the right of (4) for $`j_0=1`$ is $`\gg_c n\ln n`$, while its left side is $`O(n)`$. These marks exist at every prime congruent to $`1`$ modulo $`5`$. For every fixed $`0<a<1/2`$, all but $`O(X^{2a}/\ln X)`$ primes of a dyad $`X<p\le2X`$ have no reduction of order $`\le p^a`$. Indeed every such prime divides the nonzero product of the norms of $`\alpha^j-1`$ for $`1\le j\le(2X)^a`$, whose logarithm is $`O(X^{2a})`$. The example shows why independent sets from several digit scales cannot in general be counted as separate contributions to ordinary growth.
