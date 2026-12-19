# Finite optimization for averages of the signed overlap

On $`I=[0,2]`$ take measurable $`0\le f\le 1`$ of mass one, and put $`g=1-f`$ on $`I`$. Extend both by zero. The exact Erdős constant $`\mu`$ is the infimum of the supremum of $`C(s)=\int f(x)g(x+s)\,dx`$. This continuum formulation is due to Moser and Murdeshwar, with equivalence to the discrete limit due to Swinnerton-Dyer in Haugland's work. White uses finite averages of the overlap in his lower-bound program. [White, §§2, 4–5](https://arxiv.org/pdf/2201.05704)

For any integer $`N\ge1`$ put $`h=2/N`$. Let $`L_N`$ be the infimum over the same profiles of the largest of the $`2N`$ signed lag averages
```math
b_k(f)=\frac1h\int_{kh}^{(k+1)h} C(s)\,ds,\qquad -N\le k\lt N.
```

These quantities use all admissible profiles. A profile constant on the $`N`$ cells need not minimize them. Two facts give a route from small finite problems to the original constant.

1. Every attainable vector of the $`N`$ cell means and $`2N`$ lag averages has a binary step representative with at most $`(N+1)2^N`$ common phase intervals in each cell. Thus every $`L_N`$ is the attained minimum of finitely many quadratic optimization problems with rational coefficients.
2. The bounds $`L_N\le L_{2N}\le\mu`$ hold, and for every integer $`1\le m\le 2N`$,
```math
0\le\mu-L_N\le \frac{L_N}{m}+\frac{m}{2N}.
```
In particular the dyadic levels converge to the full constant with explicit error. At the first levels $`L_1=1/4`$, $`L_2=11/32`$, and $`L_4>L_2`$. The exact calculation at level two uses compatibility of the two colors across lag bands. [Four-band proof and equality cases](four-bands.md)

## Ordered binary profiles

Parametrize cell $`i`$ by $`x=h(i+u)`$, where $`0\le u\lt1`$ and $`0\le i\lt N`$. A binary step profile is specified by an ordered list of masks $`\sigma_r\in\{0,1\}^N`$ and interval lengths $`l_r\ge0`$ summing to one. On phase interval $`r`$, the $`i`$th cell has height $`\sigma_{r,i}`$. For masks $`s,t`$ define
```math
D_k(s,t)=\sum_{0\le i,i+k\lt N}s_i(1-t_{i+k})
+\sum_{0\le i,i+k+1\lt N}t_i(1-s_{i+k+1}).
```
For physical points in cells $`i,j`$ with phases $`u,v`$, the lag divided by $`h`$ is $`j-i+v-u`$. The earlier phase supplies the first color when $`j=i+k`$, and the second color when $`j=i+k+1`$. Splitting by phase order and accounting for the Jacobian gives
```math
\frac{b_k}{h}=\sum_{r\lt q}l_r l_qD_k(\sigma_r,\sigma_q)
+\frac12\sum_r l_r^2 D_k(\sigma_r,\sigma_r).
```
The cell means are $`a_i=\sum_r l_r\sigma_{r,i}`$. Balance is the single additional linear equation $`\sum_i a_i=N/2`$.

First approximate any given measurable profile by binary words. In each cell subdivide the phase into $`M`$ equal intervals. Within each such interval put height one on an initial piece of length equal to the integral of the original height there and zero elsewhere. Take a common refinement of these cut points across all cells. This exactly preserves the coarse means. In every triangle integral defining a band average, the contribution from two different phase intervals of the $`M`$-partition depends only on their means and is preserved. The part with both phases in the same interval has total area at most $`1/M`$ for each cell pair. With $`N`$ fixed, all band averages therefore converge.

## Compressing an arbitrary finite word

Fix a mask $`s`$ that occurs several times. Hold the lengths of the other masks and their order fixed throughout this step. The $`s`$ occurrences have total length $`p`$. Their interactions with one another contribute $`p^2D_k(s,s)/2`$, independently of their placement. For one occurrence at position $`r`$ its interactions with the other masks contribute its own length times a vector $`z_r`$. Its $`k`$th coordinate is
```math
z_{r,k}=\sum_{q\lt r,\,\sigma_q\ne s}l_qD_k(\sigma_q,s)
+\sum_{q>r,\,\sigma_q\ne s}l_qD_k(s,\sigma_q).
```

The $`z_r`$ lie in an affine space of dimension at most $`N`$. Moving the insertion point past another mask $`t`$ of length $`l`$ adds $`l(D_k(t,s)-D_k(s,t))`$ in coordinate $`k`$. For fixed $`s`$ that difference is affine in the vector $`t`$ and vanishes at $`t=s`$. It is therefore a fixed linear map applied to $`t-s`$, for all coordinates at once.

By Carathéodory's theorem, the weighted mean of the vectors $`z_r`$, with weights $`l_r/p`$ when $`p>0`$, is a convex combination of at most $`N+1`$ of them. Redistribute the total length $`p`$ to these positions with the new weights. The interaction formula shows that all the lag averages are preserved. The unchanged mass of every mask preserves all the cell means. Repeat for every mask, deleting zero-length occurrences. No step inserts occurrences of other masks. The final length is at most $`(N+1)2^N`$.

There are finitely many mask lists of this bounded length, allowing zeros for padding. Each length simplex is compact and the output map is polynomial. The union of their images is compact. Taking the limit of the binary approximations proves exact realization for every measurable profile. Conversely every word obeying the linear balance constraint yields an admissible binary profile. The resulting quadratic problems can be written with an epigraph variable for their largest band average. Quantifier elimination over the real closed field gives a real algebraic minimum at every fixed level. The number of words in this description grows rapidly.

For a fixed vector of mask masses there is also a simple description of the convex hull of the band vectors. Sample an independent phase, conditional on each positive-mass mask. The order of these samples gives a permutation, with probability one. The original between-mask terms in each $`b_k`$ equal the expectation of the terms for contiguous blocks of those masses in that random order. The same-mask terms depend only on the masses. Conversely every such permutation is attained by putting its blocks in order. Each *linear* objective with the masses fixed thus attains its extrema at block permutations. Minimizing the largest band value can require splitting a block. [Four-band example](four-bands.md)

## From band averages to the supremum

Every band's average is at most its maximum. Bisecting a band makes its average the mean of its two child averages. These two facts give $`L_N\le L_{2N}\le\mu`$. Also $`L_N\le1/2`$ by taking $`f=g=1/2`$ on $`I`$.

Let $`b=\max_k b_k(f)`$ for a particular profile. Convolve both colors with the uniform probability density $`u_r`$ on $`[-r/2,r/2]`$, where $`r=mh`$. Any interval of length $`r`$ meets at most $`m+1`$ grid bands in positive length, counting bands outside the support as zero. Nonnegativity gives $`\lVert C*u_r\rVert_\infty\le (1+1/m)b`$. The overlap of the smoothed colors is $`C*u_r*u_r`$ since the kernel is even. Its supremum obeys the same bound.

Restrict the two smoothed colors to $`I`$. Their sum there is $`\mathbf 1_I*u_r\le1`$. The total missing mass equals the expected portion of $`I`$ lost under a uniform displacement $`\tau\in[-r/2,r/2]`$. This loss is $`\lvert\tau\rvert`$ because $`r\le4`$. The total deficit is therefore $`r/4`$. Add the pointwise missing density to the two restricted colors in proportions equal to their respective mass deficits divided by their total deficit. The resulting colors are complementary and have mass one each.

Restriction can only decrease overlap. Increasing the first color with the second held fixed adds at most the first mass deficit to any overlap, since the second color is bounded by one. Increasing the second with the corrected first held fixed costs at most the second deficit. The new admissible profile consequently has supremum at most $`(1+1/m)b+r/4`$. Taking the infimum gives the stated estimate. Choosing $`m`$ near $`\sqrt N`$ gives error $`O(N^{-1/2})`$. Smoothing and restoring missing color masses also appear in flash631's inverse-grid estimate for the minimum *peak of grid profiles*. Here the input is a bound on lag integrals for a general profile. [Flash631's primary submission](https://github.com/Okidoki9903/unsolved-science/pull/3730)

Exact finite representation gives a possible source of compatibility inequalities for higher levels. The present calculations do not improve the strongest numerical bound on $`\mu`$. [Bounds ledger](https://teorth.github.io/optimizationproblems/constants/1b.html) · [Exact arithmetic checks](check_bands.py)
