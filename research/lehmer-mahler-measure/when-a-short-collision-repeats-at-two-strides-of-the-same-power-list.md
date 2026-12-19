# When a short collision repeats at two strides of the same power list

Let $`n=\lceil\log_2p\rceil`$, $`Q=\ln p`$, and let $`x\in\mathbb F_p^\times`$ have order greater than $`\sqrt p`$. Write $`u_n`$ for the probability that two independent fair binary sums on $`1,x,\ldots,x^{n-1}`$ agree, and $`Y_n`$ for the number of distinct sums. Given a positive integer stride $`a`$ and a window of $`W`$ sites, record the residue of every integer coefficient vector of one-norm at most three on $`1,x^a,\ldots,x^{a(W-1)}`$. The two readings at any different positive strides $`a<b`$ satisfy the following all-prime alternative. If two different vectors have the same two readings, then
```math
 \ln Y_n\ \ge\ -\ln u_n\ \ge
 c n\min\left(1,\frac{Q}{b(W-1)}\right).                              \tag{1}
```
Here $`c>0`$ is absolute and $`p`$ is sufficiently large. A collision requires $`W\ge2`$. The strides, coefficient vectors and width can all be chosen after observing the multiplier. In particular any repeat within an original window $`b(W-1)\le Cn`$ certifies exponential growth of its ordinary binary sumset. Equivalently test the two actual lists for a common nonzero return of coefficient cost at most six, after combining repetitions. Any such vector is the difference of two vectors in the radius-three ball.

For example, at $`p=4\,194\,319`$ the multiplier $`x=1\,467\,728`$ has order $`1\,398\,106`$. At strides one and two, the exponent triples $`\{0,5,7\}`$ and $`\{1,2,10\}`$ give equal sums. Both readings fit within the original 23 sites. To verify the returns put $`P(T)=T^3+T^2-1`$. The difference is $`F(T)=(1-T)P(T)P(T^2)`$ and $`P(x^2)=0`$ in this field.

The same two triples work at high order on a positive proportion of primes in each sufficiently large dyad. Indeed a positive real root $`\alpha<1`$ of $`P(T^2)`$ is a nontorsion unit with $`M(\alpha)\le M(P(T^2))=M(P)<2`$, so the fixed-unit splitting and order estimate applies. At any one prime, at most $`O_C(n^6)`$ multipliers admit any such repeat with $`b(W-1)\le Cn`$: the first return, trimmed by its smallest exponent, has $`O_C(n^5)`$ possible nonzero polynomials of cost at most six and each has $`O_C(n)`$ roots. [Positive dyadic proportion of high-order reductions](isospectral-binary-affine-walks-with-different-logarithmic-growth.md#a-positive-proportion-at-orders-above-the-square-root)

In characteristic zero the conclusion has no width or stride qualification. There is an absolute $`h_0>0`$ such that, for every nontorsion algebraic unit $`\alpha`$ with $`\ln M(\alpha)<h_0`$, **at most one positive power** of $`\alpha`$ can be a root of any given nonzero integer polynomial of coefficient cost at most six. This concerns repeats at positive strides. Reciprocal units can have an inverse conjugate.

## The two possible shapes of a return

Suppose otherwise along a sequence with $`H=\ln M(\alpha)\to0`$, write $`d=[\mathbb Q(\alpha):\mathbb Q]`$, and trim the original host $`F`$ of monomial factors. The minimal polynomial of $`\alpha`$ divides both $`F(T^a)`$ and $`F(T^b)`$. For an integer polynomial $`G`$ with $`k\ge2`$ occupied sites, trimmed span $`N`$ and such a factor, we shall use the unconditional inequality
```math
       e^H\ge 1+\frac{0.31d}{k!N}.                                     \tag{2}
```
The number of sites here counts nonzero coefficients after collecting like terms. The six-term factor classification for coefficient cost additionally allows repetitions inside a packet. At sufficiently small $`H`$ only two shapes survive. Up to an overall sign the first is $`F=A\pm T^m A^*`$, where $`A`$ has three coefficients of magnitude one, $`D=\deg A`$, $`A(0)\ne0`$, and $`A^*(T)=T^DA(T^{-1})`$. In the second shape $`A(T)=1+2sT^D`$ and the upper packet is $`\pm(2+sT^D)`$ for $`s=\pm1`$. The two packets are disjoint. In both shapes $`bD\le35d`$: for the binomial packets the endpoint gap is at most $`10d`$. The lower three sites in the first shape, or lower two in the second, determine the same packets after either stride substitution. Inequality (2) for $`F(T^b)`$ gives $`b(m+D)H\gg d`$, hence $`m/D\to\infty`$. [Dobrowolski, Lemma 1](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=3) · [Factor classification including the repeated-coefficient case](which-relations-of-cost-six-can-occur-at-a-slow-multiplier.md#factors-of-the-integer-relation)

For the trinomial shape the uniform factor-mass theorem gives, for each $`j\in\{a,b\}`$,
```math
             \frac{jmH}{d}=\ln M(A(T^j))+o(1)=\ln M(A)+o(1).           \tag{3}
```
Its hypothesis is the gap-to-packet-width ratio $`jm/(jD)\to\infty`$. The error is uniform in the seed, its integer exponents and the irreducible factor. The last equality follows by integrating over the unit circle. [Uniform mass of a factor of a reciprocal trinomial pair](the-mahler-mass-of-each-factor-in-reciprocal-trinomial-pairs.md)

For the binomial shape put $`U=s\alpha^{jD}`$, $`S=1+2U`$, and $`B=2+U`$. The root equation makes $`S/B=\pm\alpha^{jm}`$, a unit. In particular $`(B)`$ divides $`(S-B)=(U-1)`$ in the ring of integers. The absolute Weil height of $`U`$ is $`jDH/d=O(H)\to0`$ and $`U`$ is nontorsion. The normalized logarithm of $`|N(U-1)|`$ tends to zero. Indeed the conjugates of $`U`$ become Haar distributed on the unit circle. Truncate $`\ln|1-z|`$ below, bound its positive tail by $`\ln2+\ln^+|z|`$, and use Jensen's circle integral zero. The integer norm supplies the lower bound zero. Repeated conjugates in the field of $`\alpha`$ have the same averages. Thus $`d^{-1}\ln|N(B)|=o(1)`$. Since $`2B-S=3`$, one has $`1\le\max(|B|,|S|)\le3\max(1,|U|)`$ at every embedding. The same equidistribution now gives
```math
 \frac{jmH}{d}
 =\frac1d\sum_\sigma\ln\max(|\sigma B|,|\sigma S|)
       -\frac1d\ln|N(B)|
 \ \longrightarrow\ \int_0^1\ln|2+e^{2\pi it}|\,dt=\ln2 .             \tag{4}
```
Here $`|2+z|=|1+2z|`$ on the circle. [Bilu's small-point equidistribution theorem](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf)

Write the root equations as $`A(\alpha^j)=\alpha^{jm} B_0(\alpha^j)`$ with the signed upper packet $`B_0`$. Both (3) and (4) give $`(b-a)mH/d=o(1)`$. Eliminating the common power at the two strides gives a polynomial vanishing at $`\alpha`$,
```math
        T^{(b-a)m} A(T^a)B_0(T^b)-A(T^b)B_0(T^a).
```
Its constant term is nonzero and it has at most eighteen occupied sites. Its span is at most $`(b-a)m+(a+b)D=o(d/H)`$, contradicting (2). This proves the characteristic-zero gap without estimating the rate of convergence in (3).

At the prime put $`h=-n^{-1}\ln u_n`$. The maximum endpoint atom is at least $`u_n`$. For sufficiently small $`h`$ the every-prime inverse theorem at this atom gives a marked nontorsion unit with $`H\ll h`$ and $`d\ll nh/\ln(2+1/h)`$. The order condition excludes its cyclotomic alternative. If $`d\ln6+b(W-1)H<Q`$, both modular returns lift: a nonzero algebraic value has an integer norm divisible by $`p`$ and of absolute value at most $`6^d e^{b(W-1)H}`$. At sufficiently small $`h`$ such a common lift contradicts the gap just proved, while $`d\ln6<Q/2`$. Thus either $`h\gg1`$ or $`b(W-1)h\gg Q`$, proving (1). [Every-prime lift at the observed binary atom](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

## How often three summands collide on the ordinary list

There is also an exact frequency statement using just the ordinary stride. Consider a marked unit as above with sufficiently small $`H`$, and any $`W`$ satisfying $`d\ln6+(W-1)H<Q`$. Write $`A_W=\{1,x,\ldots,x^{W-1}\}`$. All its cost-six returns now agree with the native ones. For a sufficiently slow mark this includes all $`W\le cQ/h`$ simultaneously. Every unordered three-term sum with repetition has at most two representations. There is a multiset of at most an absolute number of positive integers $`s_j`$, depending only on the native source, for which
```math
    \binom{W+2}{3}-|3A_W|=\sum_j(W-s_j)_+.                             \tag{5}
```
The second difference in the prefix width thus counts the translation classes of collisions of the corresponding span.

A genuine three-against-three collision has disjoint sides after cancellation, since a return of cost at most five is excluded. Its host has coefficient sum zero. In the trinomial case $`A(1)`$ is odd, so the sign between reciprocal packets must be negative. The binomial form is $`1+\epsilon T^{D+m}+2s(T^D+\epsilon T^m)`$, whose coefficient sum is $`(1+\epsilon)(1+2s)`$ and thus forces $`\epsilon=-1`$. In either case reflection about a common midpoint takes one exponent multiset onto the other. Two partners of one multiset therefore differ by overall translation. The shared native sum is nonzero by the cost-three bound, so equality of sums forces zero translation. If the partners also have the same product, they coincide: native inversion preserves equal sums by reciprocity, so equality of the product also gives the same second elementary symmetric function. The three elementary symmetric functions determine the multiset.

Each such disjoint signed list is a minimal vanishing list, since every proper zero sublist costs at most five. Up to translation there are absolutely boundedly many. Anchor one occurrence at zero, move it to the right side, and apply the characteristic-zero nondegenerate unit-equation bound to the other five powers in the group generated by $`\alpha`$ in each coordinate. Signs, ordering and the choice of anchor cost an absolute factor. Normalize each unordered exchange by setting the least occupied exponent equal to zero. It has $`(W-s_j)_+`$ translates in the window, where $`s_j`$ is the difference between its greatest and least occupied exponents. Each sum with a partner contributes exactly one to the deficit, proving (5). The characteristic-zero gap also distinguishes the shapes after dividing each exponent by their gcd. If two normalized shapes then agreed up to swapping sides, the same primitive return would occur at two distinct positive strides. [Amoroso–Viada, Theorem 6.2](https://doi.org/10.1215/00127094-2009-056) · [The prescribed-sum argument with ordered, repeated exponents](recovering-a-sparse-set-of-powers-beyond-the-logarithmic-window.md)

## The leading probability for a sparse subset

Choose a uniform $`k`$-subset of the $`W`$ sites, with $`W\to\infty`$ and $`3\le k\le c(\ln W/\ln\ln W)^{1/4}`$. Assume $`d\ln(2k)+(W-1)H<Q`$ and the same small-measure hypothesis. Let $`T_W`$ count the distinct three-element subsets having a different three-term multiset partner in (5). This is observed directly from the ordinary sum list. Against arbitrary $`k`$-multiset alternatives the probability of ambiguity is
```math
 \frac{\binom{k}{3}}{\binom W3}T_W+O(k^4/W^3).
 \qquad\text{In particular it is }O(k^3/W^2).                            \tag{6}
```
Providing the sum of the chosen exponents drops the ambiguity probability to $`O(k^4/W^3)`$. Providing the product of the chosen powers has the same effect when $`k(W-1)<\mathop{\mathrm{ord}}_p(x)`$. At $`k=3`$ the extra observation gives exact recovery.

Indeed, cancel common terms and partition the difference into minimal vanishing signed lists. All these identities lift by the stated norm bound. If a list has more positive than negative occurrences, it has at least four positive sites, all distinct and selected. If no list has an excess of positives, all lists are balanced. Then either one has at least four positive sites or an ambiguous triple is present. In general the number of minimal length-$`s`$ lists is at most $`W\exp(C s^5\ln(2s))`$, by anchoring and the same unit-equation theorem. One chosen list with $`a`$ positive occurrences costs at most $`(k/W)^a`$. At $`s=6,7,8`$ those with $`a\ge4`$ cost $`O(k^4/W^3)`$. For $`s\ge9`$ select a list with $`a\ge s/2`$ (an excess-positive or a balanced list). Relative to $`k^4/W^3`$ the bound is at most $`\exp(C s^5\ln(2s))(k/W)^{(s-8)/2}`$. Its sum is bounded for the specified $`k`$ on choosing $`c`$ small enough.

Each ambiguous distinct triple contained in the chosen subset gives a competing multiset. Two different such triples that overlap have only $`O(W)`$ joint placements, since their individual normalized patterns come from an absolute finite list and a common site fixes the relative shift. Their union has at least four elements. Disjoint pairs have $`O(W^2)`$ placements and six selected sites. The first two inclusion-exclusion bounds now yield (6), since $`W^2(k/W)^6=O(k^4/W^3)`$. If the exponent sum is also preserved, one balanced sextuple alone cannot cause confusion, by the native product argument. Two disjoint minimal sextuples require disjoint positive sites, so the same error bound applies. These sparse estimates constrain a possible slow multiplier without establishing exponential growth at every high-order multiplier.
