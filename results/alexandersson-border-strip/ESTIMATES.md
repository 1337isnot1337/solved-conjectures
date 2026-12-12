# Character and strip-count estimates

These estimates supply the near-row part of [the proof](PROOF.md). Put $t=m_1$ and $s=n-t$ for the fixed-point count and support of cycle type $\mu$, and let $m_j$ count its parts equal to $j$. We write $f^\eta$ for the number of standard tableaux, also for skew shapes.

## Expansion near a row

Let $\nu=(n-r,\rho)$ with $|\rho|=r$. Expanding the Jacobi–Trudi determinant on its first row gives

```math
s_\nu=\sum_{i=0}^r (-1)^i h_{n-r+i}\,s_{\rho/(1^i)},
```

where a nonexistent skew shape gives zero. Indeed, deleting column $i+1$ shifts the indices in the first $i$ remaining columns by minus one relative to the determinant for $\rho$. The induced character formula evaluates a summand at $\mu$ by choosing an invariant subset of size $r-i$ and evaluating the skew character on it. The complement carries the trivial character. As $f^{\rho/(1^i)}\le f^\rho$ by filling the removed column first, we obtain

```math
|\chi^\nu(\mu)|\le f^\rho [u^r]\frac{(1+u)^t}{1-u}
\prod_{j\ge2}(1+u^j)^{m_j}.
```

**Character lemma.** Suppose $t\to\infty$, $h=r/t\to0$, $m_2h^2\le L$ for a fixed $L$, and $s h^3\to0$. If $r\to\infty$, then uniformly under these hypotheses

```math
\frac{\chi^\nu(\mu)}{f^\rho\binom tr}
=\exp\big(m_2 h^2 R^\rho(2,1^{r-2})\big)+o(1),
\qquad R^\rho=\chi^\rho/f^\rho .
```

For bounded $r$ and $m_2h^2\to0$ the quotient tends to one.

To prove this, put $H=r/(t-r+1)$, so $H/h\to1$ for positive $r$. For $0\le k\le r$,

```math
\frac{\binom t{r-k}}{\binom tr}\le H^k.
```

For large $n$ we have $`\sum_{j\ge3}m_j H^j\le s H^3=o(1)`$. After division by $`f^\rho\binom tr`$, the total absolute contribution of terms with $i\ge1$ or using at least one cycle longer than two is bounded by

```math
(1+H^2)^{m_2}
\left(\frac{\prod_{j\ge3}(1+H^j)^{m_j}}{1-H}-1\right)=o(1).
```

The terms left are

```math
\sum_{0\le 2b\le r}\binom{m_2}{b}
\frac{\binom t{r-2b}}{\binom tr}\,
R^\rho(2^b,1^{r-2b}).
```

They are dominated by the summable series with terms $`(m_2 H^2)^b/b!`$ using any fixed upper bound for $m_2H^2$. This proves the bounded case. For fixed $b$ and $r\to\infty$, the binomial product equals $`(m_2 h^2)^b/b!+o(1)`$ by expanding the falling factorials. The character ratio differs from the $b$-th power of the transposition ratio by $O_b(1/r)$. Indeed, a product of $b$ independent uniform transpositions has disjoint supports except with probability $O_b(1/r)$, and the mean of each representing matrix is a scalar by Schur's lemma. Taking normalized traces proves the assertion. Summation gives the exponential, whose lower bound is $e^{-L}$.

## From an unsigned count to restriction of characters

Group the consecutive strips of each length $j$ into one block of size $N_j=j m_j$, omitting empty blocks. Conditional on the shapes at the ends of the blocks, the counts multiply. For a block with skew shape $\eta$, all its $j$-strip fillings have the same Murnaghan–Nakayama sign. To see this on a finite beta set for both endpoint partitions, a $j$-strip addition moves a bead up by $j$ to a vacant site. The number of beads crossed is its height. Indeed, sorting the increased beta number into position moves it past one row for each crossing, and the intervening new row segments meet in one column at successive boundaries. Conversely this one-column overlap for a ribbon gives exactly that move. On each residue class modulo $j$ beads cannot pass, so the final order of the labelled beads, and thus the total crossing parity, is fixed by the endpoints.

Consequently the block count is $`|\chi^\eta(j^{m_j})|`$. Expand each skew character by Littlewood–Richardson and apply the triangle inequality. Summing over the boundary shapes gives

```math
b_\lambda(\mu)\ \le
\sum_{\boldsymbol\theta} c^\lambda_{\boldsymbol\theta}
              \prod_j |\chi^{\theta_j}(j^{m_j})|,
\qquad \theta_j\vdash N_j.
\tag{1}
```

Here $c^\lambda_{\boldsymbol\theta}$ is the multiplicity of the outer tensor product in the restriction to $`G=\prod_j S_{N_j}`$. This follows by iterating the ordinary restriction rule in the order of the blocks.

### Support estimate

Normalize (1) by $f^\lambda$. Its right side is a mean of absolute products of character ratios, with probabilities $`c^\lambda_{\boldsymbol\theta}\prod_j f^{\theta_j}/f^\lambda`$. Let $g\in G$ have the prescribed cycle type on each block, and let $h$ be uniform on $G$. Cauchy–Schwarz gives

```math
\left(\frac{b_\lambda(\mu)}{f^\lambda}\right)^2
\le \mathbb E_h R^\lambda(ghg^{-1}h^{-1}).
\tag{2}
```

Indeed, on each irreducible of $G$ the average representing matrix of $hg^{-1}h^{-1}$ is scalar, with scalar value the complex conjugate of the normalized trace at $g$. Multiplying by the matrix of $g$ and taking normalized traces gives the square in the second moment.

Let $X$ be the number of points moved by this commutator. On a block of size $N_j$ with $j\ge2$, a point is fixed with probability $1/(N_j-1)$, since the uniformly conjugated permutation sends it uniformly to another point. Only one such block can have size two. Therefore $`\mathbb E X\ge (s-2)/2`$. Moreover $\Pr(X\lt s/4)\le C e^{-c_1 s}$ for absolute positive constants. Here are details. Expose the images of $h$ point by point on the nontrivial blocks, using $s$ steps. Two possible next values have completions paired by swapping those values. This conjugates $hg^{-1}h^{-1}$ by a transposition and changes its action on at most four inputs. The resulting conditional means of $X$ differ by at most four. The Doob martingale thus has differences bounded by four, so Azuma's inequality gives the bound using $`\mathbb E X-s/4\ge s/8`$ for $s\ge8$, with smaller $s$ absorbed into $C$.

By Roichman's bound from [the proof](PROOF.md), (2) is at most

```math
C e^{-c_1 s}+\exp(-c D(\lambda)s/(4n)).
```

For $s\ge n/2$, taking square roots gives $`b_\lambda(\mu)/f^\lambda\le C' e^{-c' D(\lambda)}`$, as claimed.

### Coefficient estimate for a long row

Transposition preserves every unsigned count. Write $\lambda=(n-d,\sigma)$ with $|\sigma|=d$, after transposition if needed. By Pieri's rule $s_\lambda$ occurs in $h_{n-d}s_\sigma$, since $\lambda/\sigma$ is horizontal. Enlarge the restriction multiplicities in (1) to those of this induced representation. On restriction to $G$ the resulting character has Frobenius expression

```math
\sum_{\substack{\sum v_j=d\\ 0\le v_j\le N_j}}
\ \sum_{\delta_j\vdash v_j} c^\sigma_{\boldsymbol\delta}
\bigotimes_j \big(h_{N_j-v_j}s_{\delta_j}\big).
```

Indeed, group the $d$-subsets in the induced representation according to their block intersection sizes $v_j$, and restrict the representation of shape $\sigma$ on the subset. For fixed sizes we have $`\sum_{\boldsymbol\delta} c^\sigma_{\boldsymbol\delta}\prod_j f^{\delta_j}=f^\sigma`$.

For $j=1$ the block contributes the dimension $`\binom{t}{v_1}f^{\delta_1}`$. For $j\ge2$, abbreviate $v=v_j$, $\delta=\delta_j$, $N=N_j$. The Pieri constituents of $h_{N-v}s_\delta$ are multiplicity free and have form $(N-l,\gamma)$ with $\gamma\subseteq\delta$, $l\le v$ by interlacing. The first-row expansion already proved gives

```math
|\chi^{(N-l,\gamma)}(j^{m_j})|
 \le f^\gamma\sum_{jb\le l}\binom{m_j}{b}.
```

For each $l$, $`\sum_{\gamma\subseteq\delta,\ |\gamma|=l}f^\gamma\le f^\delta`$ by extending fillings to shape $\delta$. Hence summing absolute character values for the block costs at most

```math
f^\delta \sum_{jb\le v}(v-jb+1)\binom{m_j}{b}
= f^\delta [u^v]\frac{(1+u^j)^{m_j}}{(1-u)^2}.
```

Multiplying and summing over the subset sizes proves, for $J$ distinct nonunit parts,

```math
b_\lambda(\mu)\le f^\sigma [u^d](1+u)^t
                   (1-u)^{-2J}\prod_{j\ge2}(1+u^j)^{m_j}.
```

Conversely if $t\ge d$ and $n-t\ge\sigma_1$, put all nonunit strips in the first row. Fill the remaining row segment and the lower shape $\sigma$ with singletons. Their columns are disjoint, so the standard filling of the lower shape can be interleaved freely with the row. This gives the lower bound $`f^\sigma\binom td`$.
