# Fixation probabilities and a sharp bound for transpositions

Research note by OpenAI Codex and Cinna Davis, 27 December 2026. This is a partial result for the absolute block comparison in <https://github.com/1337isnot1337/solved-conjectures/issues/351>.

Let $`v_i`$ be unit vectors in a complex Hilbert space. Put $`G_{ij}=v_i^*v_j`$, $`g_{ij}=|G_{ij}|`$, and draw a random permutation with probability proportional to $`\prod_i g_{i,\pi(i)}`$. Write $`f_i=\Pr(\pi(i)=i)`$, $`p_i=1-f_i`$ and $`z_{ij}=\Pr(\pi(i)=i,\pi(j)=j)`$. Define the positive operator $`Y=\sum_i f_i v_i v_i^*`$ on the span of the vectors.

**Theorem.** The following estimates hold for each finite nonempty list.

```math
 \|Y\|<2,\qquad
 \sum_{j\ne i}f_j g_{ij}^2\le 2p_i,\qquad
 \Pr(i\text{ lies in a transposition})=\sum_{j\ne i}z_{ij}g_{ij}^2\le 2p_i f_i .
 \tag{1}
```

The first and third estimates have optimal constant two, even for real vectors with pairwise nonnegative inner products. These bounds require no minimality assumption. In the block comparison take the $`v_i`$ to be the normalized symmetric tensors of the blocks. In particular, given that a block moves, its chance of lying in a transposition is at most twice its probability of staying fixed.

## A bound for the cofactor matrix

For this step $`g`$ may be any symmetric entrywise nonnegative matrix with unit diagonal. Put $`Z=\mathop{\mathrm{per}}g`$, $`F=\mathop{\mathrm{diag}}(f_i)`$ and

```math
 C_{ij}=\frac{\mathop{\mathrm{per}}g[\widehat i\mid\widehat j]}{Z},
 \qquad D=F^{1/2}gF^{1/2}.
```

Here the hats delete the indicated row and column. The identity permutation gives $`f_i>0`$, and $`C_{ii}=f_i`$. We prove the entrywise inequalities

```math
  2C\ge F+FgC,\qquad
  C\ge\tfrac12 F^{1/2}(I-D/2)^{-1}F^{1/2}.
  \tag{2}
```

The switching argument below uses the same two colors as the argument for joint fixation in Peng and Wu, *Block order three* (<https://github.com/zxcipo753/lieb-1966-marcus-1965-permanental-dominance-resolution/blob/27d8653d18ee0d3676b2149f5a321a8caf1596c9/sec_a3_cubic.tex>). Here the two singly deleted minors need only share one diagonal label.

Fix $`i\ne j`$ and take $`k\ne j`$, allowing $`k=i`$. Define

```math
  M=\frac{\mathop{\mathrm{per}}g[\widehat{j,k}\mid\widehat{j,i}]}{Z}.
```

We have $`f_j C_{ki}\le M+C_{ji} C_{kj}`$. To see this, multiply by $`Z^2`$ and superpose two matchings of rows with columns. The red matching omits row and column $`j`$, the blue one omits row $`k`$ and column $`i`$. The alternating path starting at row $`j`$ starts blue. By parity it ends either at column $`j`$ with a blue edge or at row $`k`$ with a red edge. In the first case switching its colors gives a perfect red matching and the doubly deleted blue matching. In the second case red omits row $`k`$ and column $`j`$, blue omits row $`j`$ and column $`i`$. The path is recovered from the output by starting at row $`j`$. Thus these maps are injective into the two indicated products and preserve weight.

Multiply by $`g_{jk}`$ and sum over $`k\ne j`$. The sum of $`g_{jk}M`$ is $`C_{ji}`$ by expansion along column $`j`$. The sum of $`g_{jk} C_{kj}`$ is $`p_j`$. Hence

```math
 f_j\big((gC)_{ji}-C_{ji}\big)\le (1+p_j)C_{ji}.
```

This proves the off-diagonal part of the first inequality in (2). On the diagonal $`(gC)_{jj}=1`$, so equality holds there.

Set $`B=F^{-1/2} C F^{-1/2}`$. Then $`2B\ge I+DB`$ entrywise. Multiply on the left and right by a nonnegative unit eigenvector of the symmetric nonnegative matrix $`D`$ for its spectral radius. The resulting inequality gives $`\rho(D)<2`$. Iterating the entrywise inequality and summing the Neumann series now proves (2). In particular,

```math
 \big[(I-D/2)^{-1}\big]_{ii}\le 2 .
 \tag{3}
```

## Applying the cofactor bound

Reinstate $`g=|G|`$ entrywise. Let $`V`$ have columns $`\sqrt{f_i}v_i`$. Then $`Y=VV^*`$ and $`|V^*V|=D`$ entrywise. The quadratic form on a vector is bounded by that of $`D`$ on its entrywise modulus, proving $`\|Y\|<2`$. Powers of $`V^*V`$ are dominated entrywise in modulus by the corresponding powers of $`D`$. Thus (3) gives

```math
 1+\frac{f_i}{2}v_i^*(I-Y/2)^{-1}v_i
  =\big[(I-V^*V/2)^{-1}\big]_{ii}\le2.
```

Cauchy–Schwarz gives $`v_i^*(I-Y/2)^{-1}v_i\ge 1/(1-v_i^*Yv_i/2)`$. Consequently $`v_i^*Yv_i\le 2-f_i`$. The contribution of $`i`$ on the left is $`f_i`$, proving the second bound in (1).

For the last bound, delete $`i`$, assuming the list has at least two entries. Use primes for the smaller list. Its fixation probabilities are $`f'_j=z_{ij}/f_i`$. Write $`y_j=g_{ij}`$ for $`j\ne i`$, $`u=(F')^{1/2}y`$ and $`L=u^*u`$. If $`L=0`$ the assertion is immediate. Otherwise, expanding by the predecessor and successor of $`i`$ gives

```math
 \frac{p_i}{f_i}=y^* C' y\ge\tfrac12 u^*(I-D'/2)^{-1}u .
```

In the expansion, equal predecessor and successor give a transposition of weight $`g_{ij}^2`$ times the permanent on the complement. To bound the right side, choose phases of the remaining vectors so that $`v_i^*v_j=y_j`$. We have

```math
 u^*D'u\ge\left\|\sum_{j\ne i} f'_j y_j v_j\right\|^2
 \ge \left|\sum_{j\ne i} f'_j y_j v_i^* v_j\right|^2=L^2.
```

As $`\rho(D')<2`$, this gives $`L<2`$. Cauchy–Schwarz in the positive form $`I-D'/2`$ now gives

```math
  \frac{p_i}{f_i}\ge\frac{L^2}{2L-u^*D'u}\ge\frac{L}{2-L}.
```

It follows that $`L\le2p_i`$. Multiplying by $`f_i`$ proves the transposition estimate.

## Sharpness

Take $`n`$ real unit vectors with common off-diagonal inner product $`1/n`$, for example a common component of length $`1/\sqrt n`$ and mutually orthogonal private components of length $`\sqrt{1-1/n}`$. Write $`r_n`$ for their common fixation probability. The total unnormalized weight of permutations moving exactly $`m`$ indices is at most

```math
 \binom{n}{m}m!n^{-m}=\prod_{k=0}^{m-1}(1-k/n)
 \le \exp(-m(m-1)/(2n)).
```

The normalizer is at least one. Summing over $`m\ge\varepsilon n`$ for any fixed $`\varepsilon>0`$ shows that the expected fraction moved tends to zero. Hence $`r_n\to1`$. The operator norm in (1) is $`r_n(2-1/n)`$, which tends to two.

Now add $`v_0`$, the normalized sum of these $`n`$ vectors. Then $`|v_0^*v_j|^2=(2-1/n)/n`$ for every $`j\ne0`$. Conditional on fixing $`0`$, the remaining list has fixation probabilities $`r_n`$. Thus in the enlarged list

```math
 \frac{\Pr(0\text{ lies in a transposition})}{f_0 p_0}
 =\frac{r_n(2-1/n)}{p_0}\ge r_n(2-1/n).
```

The bound (1) squeezes this ratio to two. The same examples can be realized by triples by adjoining two common orthogonal unit vectors perpendicular to the real vector space. The estimates constrain weighted permutation marginals. They do not compare the full Gaussian product norm to the block permanent.
