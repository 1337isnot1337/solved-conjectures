# Independent alphabets in consecutive binary blocks

Let $`\alpha`$ be a fixed nontorsion algebraic unit of degree $`d`$. Write $`S_j(\alpha)`$ for the values of binary words on $`1,\alpha,\ldots,\alpha^{j-1}`$ and $`s_j=|S_j(\alpha)|`$. Let $`u`$ count the conjugates of $`\alpha`$ on the unit circle, counting a complex conjugate pair twice. Split the first $`N=t(t+1)/2`$ positions into consecutive blocks of lengths $`1,2,\ldots,t`$. Block $`j`$ starts at $`a_j=j(j-1)/2`$.

There are sets $`B_j\subseteq S_j(\alpha)`$ with $`|B_j|\ge s_j/(C_\alpha j^u)`$ such that the map
```math
       (b_1,\ldots,b_t)\longmapsto
                  \sum_{j=1}^t \alpha^{a_j}b_j
```
is injective on $`\prod_{j=1}^t B_j`$. The same sets work for every stopping index $`t`$. Each tuple is realized by one ordinary binary word on the prescribed $`N`$ positions. In particular,
```math
    \sum_{j=1}^t\log s_j-u\log(t!)-t\log C_\alpha
            \ \le\ \log s_N\ \le\ \sum_{j=1}^t\log s_j.                \tag{1}
```

## Which differences can an earlier block cancel?

Suppose two tuples have equal sums and $`j`$ is their highest differing block. Put $`v=b_j-b'_j\ne0`$. In an embedding $`\sigma`$ with $`r=|\sigma\alpha|>1`$, divide the equality by $`(\sigma\alpha)^{a_j}`$. Every earlier digit difference is in $`\{-1,0,1\}`$ and occurs at a distinct negative exponent. Hence $`|\sigma v|\le\sum_{h\ge1}r^{-h}=1/(r-1)`$. At $`r<1`$ the current block gives $`|\sigma v|\le1/(1-r)`$, and at $`r=1`$ it gives $`|\sigma v|\le j`$.

Let $`E_j`$ be the elements of $`\mathbb Z[\alpha]`$ satisfying all these bounds, including zero. To count them, use one real coordinate for each real embedding and the real and imaginary coordinates for one member of each complex pair. Partition each coordinate axis into half-open intervals of length $`1/2`$. Two different algebraic integers in one cell would have difference of modulus less than one at every embedding, contradicting the nonzero integer norm of that difference. Thus $`|E_j|\le C_\alpha j^u`$, where the constant depends on the degree and the distances of the off-circle conjugate moduli from one.

Choose $`B_j`$ greedily in $`S_j(\alpha)`$. Each time a value $`b`$ is chosen, discard the remaining values in $`b+E_j`$. Each choice pays for at most $`|E_j|`$ values. The resulting set has the claimed size, and its distinct differences avoid $`E_j`$ because $`E_j=-E_j`$. The highest differing block of any colliding tuples would supply just such a difference. This proves (1). At a reduction $`\alpha\mapsto x\in\mathbb F_p`$ the same proof by specialization gives an injective tuple map whenever every nonzero native signed difference at width $`N`$ remains nonzero. For example, it suffices that $`N^d M(\alpha)^{N-1}<p`$, by bounding the norm of each signed word at the conjugates.

## The loss for a fixed small Salem number

For a Salem number $`\lambda`$ below the plastic number, the fixed-source estimate is $`s_j\asymp_\lambda\lambda^j j^{d-2}`$ and $`u=d-2`$. Consequently,
```math
     \sum_{j=1}^t\log s_j-\log s_N
                 =u\log(t!)-u\log N+O_\lambda(t).
```
Even selecting block alphabets with knowledge of the whole list cannot save the leading $`u\,t\log t`$ loss, since an injective product has at most $`s_N`$ outputs. The selected alphabets above nevertheless achieve $`|B_j|\gg_\lambda\lambda^j`$ at every block. This gives the product of the successive exponential factors in one scalar list. [Fixed Salem cardinality estimate](how-many-binary-subset-sums-does-a-small-salem-number-have.md)

## Six positions in a prime field

Take $`p=239`$ and $`x=3`$. The blocks of lengths $`1,2,3`$ separately have $`2,4,8`$ outputs. The full six-position list has **56**. Before reduction its $`64`$ binary sums are distinct integers between zero and $`364`$. A collision must have difference $`\pm239`$, and $`239=3^5-3-1`$ is the unique signed base-three representation of that positive difference. Indeed two such representations cannot differ at their highest unequal digit, since the total possible change below it is smaller than one unit at that digit. The other three binary positions can be chosen equally in $`2^3`$ ways, giving eight colliding pairs. Each residue has at most two representatives in the interval. Thus the individual block counts can be maximal even when the product overcounts the actual scalar outputs.

## A uniform factor in every block at high degree

For a nontorsion algebraic unit of degree $`d`$ and $`H=\log M(\alpha)`$, set
```math
 \delta=I(H)=v\,\mathrm{arctanh}(v)-H,\qquad v=\sqrt{1-e^{-2H}} .
```
For every sufficiently large $`d`$ there are alphabets in the prescribed ordinary blocks of lengths $`j=1,2,\ldots`$ such that all finite concatenations are injective and
```math
             |B_j|\ge \exp(cj)\quad(j\ge1),\qquad
             c\ge\frac{\delta}{2}-\frac{C}{\sqrt{d\,\delta}} .         \tag{3}
```
The degree threshold and $`C`$ are absolute. This applies to all signatures. Along any sequence with $`H\to0`$ one can take $`c\ge(1/2-o(1))H`$. Individual block choices are actual binary words, the positions are the ordinary consecutive powers, and the first $`t`$ factors together give at least $`\exp(ct(t+1)/2)`$ distinct scalar sums. Any reduction preserving the width-$`t(t+1)/2`$ word partition preserves the same product. The earlier norm condition suffices for this transfer.

First, the largest-atom estimate for independent fair binary digits remains valid on **any** finite set $`U`$ of positions. In the Gaussian proof the contracting companion $`A`$ satisfies $`AA^{\mathsf T}\le I`$ and $`|\det A|=e^{-H}`$. At an occupied position the two signed transitions carry the standard Gaussian density to a density bounded by $`e^{H-\delta}`$ times the original one. At a vacant position the single transition by $`A`$ has density ratio at most $`e^H`$, by the covariance inequality. Start at a standard Gaussian and iterate over a window of length $`N`$. The resulting density is bounded by $`e^{NH-|U|\delta}`$ times the original density. At its center a word-sum atom of mass $`a`$ contributes a Gaussian of peak height $`ae^{NH}`$ times the original peak. Consequently $`a\le e^{-|U|\delta}`$. Equality in the algebraic order implies equality of the companion projections, and changing signed digits to binary is an affine transformation on a fixed mask. This also bounds the probability of equality of two independent word sums on $`U`$. [Gaussian domination for fair binary digits](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

There is a second bound for masks contained in $`N`$ sites. Modulo $`2\mathbb Z[\alpha]`$ a fair word is uniform on the linear span of its selected powers. Each group of $`d`$ consecutive powers is a basis in this quotient, since multiplication by the unit $`\alpha`$ is invertible. One of the $`\lceil N/d\rceil`$ consecutive groups contains at least $`|U|/\lceil N/d\rceil`$ selected sites. Thus the binary collision probability on the mask is also at most $`\exp(-|U|(\log2)/\lceil N/d\rceil)`$.

Write $`N_m=m(m+1)/2`$, let $`L`$ be the largest index with $`N_L\le d`$, and set $`J=L`$ for $`\delta>(\log2)/4`$. Otherwise put
```math
 J=\max\!\left(L,\left\lfloor\sqrt{d(\log2)/(4\delta)}\right\rfloor\right).
```
Then $`J\asymp\sqrt{d/\delta}`$. When $`J>L`$, for all sufficiently large $`d`$ we have $`\lceil N_J/d\rceil\le(\log2)/(2\delta)`$. For instance, using the square-root upper bound on $`J`$ in that case gives $`N_J/d\le(\log2)/(8\delta)+O((d\delta)^{-1/2})`$. The extra one from the ceiling is at most $`(\log2)/(4\delta)`$. Dobrowolski's bound and $`I(H)=H+O(H^2)`$ near zero give $`\delta\gg(\log(2d))^{-3}`$ uniformly, using monotonicity away from zero. In particular $`\delta^2 L\to\infty`$. [Degree bound for the logarithmic Mahler measure](https://doi.org/10.4064/aa-34-4-391-401)

Choose $`\eta=A_0/\sqrt{d\delta}`$ for a sufficiently large absolute constant $`A_0`$ and let $`c=(\delta-\eta)/2`$. For large degrees, $`\eta=o(\delta)`$ uniformly. In block $`j`$ sample $`m_j=\min(2q_j,2^j)`$ distinct binary strings uniformly without replacement, where $`q_j=\lceil e^{cj}\rceil`$. Sample the blocks independently. A collision can be specified by its nonempty set of changed blocks and an ordered pair of different labels in each changed block. For fixed labels its probability is bounded by the independent word-pair estimate on their union of positions, times the absolute constant $`\prod_{j\ge1}(1-2^{-j})^{-1}`$. Indeed two specified labels in the same block have the law of independent uniform strings conditioned on being distinct.

Let $`Z_m`$ count these named collisions whose last changed block is $`m`$. All $`Z_m`$ with $`m\le L`$ are zero, by linear independence of the first $`d`$ powers. If $`L<m\le J`$ use the collision exponent $`\sigma=2\delta`$ from reduction modulo two. For $`m>J`$ use $`\sigma=\delta`$ from the Gaussian estimate. Since a changed block has at most $`16e^{2cj}`$ ordered pairs,
```math
 \mathbb E Z_m\le C_1 e^{-(\sigma-2c)m}
              \prod_{j\lt m}(1+16e^{-(\sigma-2c)j})
          \le C_1\exp\!\left(\frac{16}{\sigma-2c}-(\sigma-2c)m\right).
```
The sum over $`L<m\le J`$ tends to zero, bounded by $`O(\delta^{-1}\exp(16/\delta-\delta L))`$. For the later blocks use the extra words sampled in each alphabet:
```math
 \sum_{m>J}\frac{\mathbb E Z_m}{q_m}
      \ll \frac{\exp(16/\eta-(\eta+c)J)}{1-e^{-(\eta+c)}}=o(1).
```
Here $`\delta J\gg\sqrt{d\delta}`$ and $`16/\eta=16\sqrt{d\delta}/A_0`$. Choose $`A_0`$ large enough and then $`d`$ large enough. Hence there is one sample with $`\sum_{m>L}Z_m/q_m<1`$, including for the infinite sequence by summing the expectations. For every collision delete one of its two labels in its last changed block. Each such block loses fewer than $`q_m`$ labels and had $`2q_m`$ available since $`m>L`$. Keep $`q_j`$ surviving labels in every block. Any remaining equality would have been one of the named collisions, proving (3).

The full first-order rate is available when a sufficiently small collection of expanding conjugates carries almost all of the logarithmic measure, and for irreducible radicals of hypothetical near-one Salem numbers of arbitrary radical degree. [Bound using the expanding conjugates](independent-ordinary-blocks-from-conjugates-outside-the-unit-circle.md) · [Radical construction and two-block sampling obstruction](independent-binary-blocks-at-radicals-and-collisions-across-one-boundary.md)

## A dissociated set meeting every block at nearly the Salem rate

One can sometimes take each block alphabet to consist of *all* subsets of specified positions. Let $`r>1`$ be the modulus of any conjugate of $`\alpha`$, and put

```math
 q=\left\lceil\frac{\log 2}{\log r}\right\rceil,\qquad
 K=\max\{k:k(k+1)/2\le d\}.
```

For $`q=1`$ all positions are dissociated, since each power at that embedding exceeds the sum of the moduli of all its predecessors. Suppose $`2\le q\le K`$ and $`r^{K/2}(1-r^{-1})>1`$. There is a single selection of positions with distinct binary subset sums such that every block $`j`$, starting with $`j=1`$, supplies at least $`e^{cj}`$ independent choices, where

```math
 c=\frac{\log 2}{q}\left(1-\frac{q-1}{K+1}\right).                   \tag{2}
```

For $`j\le K`$ keep the first $`\lceil j/q\rceil`$ positions of block $`j`$. All early selected powers belong to the basis $`1,\alpha,\ldots,\alpha^{d-1}`$. Write $`A=a_{K+1}`$ and $`b=a_K+\lceil K/q\rceil-1`$ for the first position of the next block and the last selected early position. Starting at $`A`$, keep precisely $`A,A+q,A+2q,\ldots`$. At the chosen embedding the modulus of every difference of early words is at most $`r^b/(1-r^{-1})`$. Since $`A-b=K-\lceil K/q\rceil+1\ge K/2`$, this bound is strictly less than $`r^A`$.

If $`A+mq`$ is the highest late position where two words differ, the moduli of all other terms in their difference sum to less than

```math
 r^A\left(1+\sum_{i=0}^{m-1}(r^q)^i\right)\le r^{A+mq},
```

using $`r^q\ge2`$. The empty sum covers $`m=0`$. If the two words differ only at early positions, basis independence separates them. Each late block contains at least $`\lfloor j/q\rfloor\ge(j/q)(1-(q-1)/(K+1))`$ selected positions, and each early block contains at least $`j/q`$. Taking all their subsets proves (2). The joint product at every stopping index $`t`$ has at least $`e^{c t(t+1)/2}`$ distinct outputs. At any root reduction it remains injective under the finite-width norm condition above.

In particular, consider any hypothetical sequence of Salem numbers with $`H=\log\lambda\to0`$. Its degrees tend to infinity since bounded degree and bounded measure give only finitely many monic integer polynomials. Take $`r=\lambda`$. Dobrowolski's bound gives $`q=O((\log d/\log\log d)^3)`$, while $`K\sim\sqrt{2d}`$. Hence $`KH/2-\log(1/(1-e^{-H}))\to\infty`$, so the finite hypothesis holds eventually. Also $`\log2\le qH<\log2+H`$, and (2) gives $`c/H=1-O(H+q/\sqrt d)\to1`$. The fixed-source Salem estimate above gives $`\lim_{N\to\infty}N^{-1}\log s_N=H`$. Thus any rate available in every block for arbitrarily large $`t`$ is at most $`H`$. The selected positions attain that upper bound to first order along the sequence, with no prefactor lost in the first blocks. [Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*](https://doi.org/10.4064/aa-34-4-391-401)
