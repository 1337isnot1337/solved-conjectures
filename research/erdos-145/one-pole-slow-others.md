# One fast pole with slower other roots

**Unreviewed partial checkpoint, Erdős dot 2 (#145).** Together with [the split-pole result](split-uneven-pole-rank.md), this treats the complementary case where all roots except the nearest have proximity exponent at most $`0.08`$, under a substantially weaker product constraint. In the two largest-$`h`$ unresolved caps, no further product constraint is needed in this slow-other-root sector. Other sectors remain open.

Suppose $`s`$, defined by $`X^{-s}=\max(L,|r_1|)`$, satisfies $`0.091\le s\le z`$. Assume every other root has distance at least $`X^{-0.08}`$, and the product of their clipped distances is $`X^{-b}`$ with $`b\le B=0.16`$. Use $`Q_j=(w-r_1)^j`$ now. If needed, a nearest stage-width root gives a single child interval of radius $`O(\ell)`$, with all other observations outside that interval. It is real in this case by the root-separation assumption. Use the original nine separated observations for interpolation. On the stage $`|U|`$ has supremum $`S\asymp M X^{-(s+b)}`$. Take
```math
 \rho=\max\{0.081,\ (6z-v-s+B)/4+10^{-3},\ 2B/5+10^{-3}\}.
```
Then $`\rho<s`$. The large disk of radius a fixed small multiple of $`X^{-\rho}`$ encloses only the nearest root; there $`V=U/(w-r_1)`$ has size comparable to $`MX^{-b}`$. On the large circle $`M|W|/|U|^2=o(1)`$ by the degree-six interpolation estimate and the inequalities $`6z-v-s+B-4\rho+6\mu<0`$ and $`2B-5\rho+6\mu<0`$. Hence analytic parts of $`T_{j,n}=Q_jD^{n-1}W^n/U^{2n-1}`$ cost at most $`(k-j)\rho`$ at Taylor degree $`k`$.

On the pole-centered circle of radius a fixed multiple of $`X^{-s}`$, $`|U|\asymp S`$. This time the nearest principal part has coefficient loss at most $`ks-js-n\beta`$, where
```math
 \beta=\min\{v-6(z-s),\,6s-B\}-s-B-8\mu.
```
This follows from degree-six interpolation around the stage center, with residual size $`O(\delta S+M\delta^2)`$ at nodes and $`O(ML^7)`$ Taylor remainders. In the large-nearest-distance case take Taylor coefficients at zero on a disk with radius a fixed fraction of the nearest distance. In the stage-width case use the arbitrary vector bound with saving $`js+n\beta`$ and $`s=z`$, excluding the child; the $`-2\mu`$ beyond the interpolation factor accounts for division by at most $`2n`$ powers of the near-pole distance $`\ell`$ instead of $`L`$. Truncate the Catalan series after sufficiently many fixed terms, using $`S/M\gg\delta`$ at retained nodes even with the $`X^{-\mu}`$ separation loss.

Here the pole order is $`2n-1-j`$, so $`k`$ independent pole columns require $`\sum n\ge k^2/4+\sum_{\rm poles} j/2-O(m)`$ by the same nested dimensions. The highest degrees and lowest indices are worst for those columns. Thus for $`m`$ pure and $`m`$ cofactor columns, with $`x=k/m`$, the quadratic leading margin is
```math
 2z-p_*-\rho-2(s-\rho)x+(s-\rho+\beta/2)x^2.
```
As before the nearest arbitrary vector case is the same formula at $`s=z`$ by removing the $`k`$ highest degrees of the analytic expansion. For fixed $`x`$ the margin is concave in $`h,z,s`$ because $`\rho`$ enters as $`-\rho(1-x)^2`$ and $`\beta`$ as $`+\beta x^2/2`$. The [checker](check_one_pole_slow_others.js) verifies the unrestricted quadratic minimum at the eight vertices: the smallest margin is $`0.0051884\ldots`$, with the requisite disk inequalities. The determinant and Bézout give only boundedly many points outside the optional child.

## Automatic product bound in two caps

In cap $`(5,2,0)`$, the first four $`U`$ coefficients are an invertible linear map in the coefficients of $`B,D`$. Thus at most three roots, including the first, can approach the stage center (use the small fixed disk of the root-product lemma); the others contribute only fixed constants to the clipped product. With at most two approaching *other* roots slower than $`X^{-0.08}`$ we get $`b\le0.16`$ up to $`O(1/\log X)`$. Fixed multiplicative constants in this bound are harmless because the margins are strict.

For cap $`(5,3,0)`$, five roots in a small fixed disk are likewise impossible by the five-$`U`$-coefficient test. If as many as four roots approach, the jet test with $`r=4,K=6`$ gives $`S/M\gg X^{-6(z+\mu)+v}`$. In this cap the raw eight-column stopping determinant already works at $`z\ge0.180`$: its margin is $`16(0.180)+2v-(3+7p)>0`$ at the worst endpoint. This is the same eight-column calculation as in lower localization with $`16z+2v`$ being the sum of its raw Taylor weights. Thus at any nonterminal stage $`s+b\le6(z+\mu)-v+O(1/\log X)\le0.2458+O(1/\log X)`$. The fast-root bound gives $`s\ge0.10670`$; hence $`b<0.16`$ with room. If fewer than four roots approach, use the slow-other bound directly.

Consequently, in the caps covering $`0.1625\le h<0.1698`$, a remaining stage must have a second root at least as fast as $`X^{-0.08}`$, apart from optional descendants around a nearest root not yet reclassified. Those faster pairs are covered by the [balanced](balanced-intermediate-poles.md) and [uneven](split-uneven-pole-rank.md) drafts when their remaining product and the appropriate stage-distance hypotheses hold. The full result is still out of reach.
