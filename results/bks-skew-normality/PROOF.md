# A Gaussian criterion for the major index of skew tableaux

**Theorem.** Let $`D`$ run along a sequence of finite skew Young diagrams, with no restrictions on the number or relative positions of the components. Let $`n=|D|`$, let $`L`$ be the largest number of cells in any one row or column, and write $`a=n-L`$. For a uniform standard tableau let $`X`$ be the sum of the integers $`i`$ for which $`i+1`$ occurs in a lower row. Then

```math
 \frac{X-\mathbb E X}{\sqrt{\mathrm{Var}\,X}}
      \ \Longrightarrow\ N(0,1)
 \qquad\Longleftrightarrow\qquad a\longrightarrow\infty .
```

Standardization presupposes positive variance eventually. A subsequence of constants cannot give the displayed convergence. Moreover, if $`n\to\infty`$ and $`a=m`$ is fixed and positive, the standardized limit is that of a sum of $`m`$ independent uniform $`[0,1]`$ variables, standardized to variance one.

This is [Billey–Konvalinka–Swanson, Conjecture 8.6](https://arxiv.org/pdf/1905.00975#page=26), with their Definition 5.4 of $`\mathrm{aft}`$. We use the straight-shape results in that paper, abbreviated BKS. The two supporting arguments are [the Schur mixture and determinant identity](MIXTURE.md) and [the estimate for long lines](LINES.md).

## Parameters of the mixture

By the coupling in the [mixture note](MIXTURE.md), conditional on a random partition $`V`$ of $`n`$ the law of $`X`$ is the straight-shape law for $`V`$. Write $`m_\nu,v_\nu`$ for its mean and variance at $`V=\nu`$. With $`C(\nu)`$ the sum of column index minus row index over the cells, and $`h(c)`$ the ordinary hook length,

```math
 m_\nu=\frac12\left({n\choose2}-C(\nu)\right),
 \qquad v_\nu=\frac1{12}\left(\sum_{j=1}^n j^2-\sum_{c\in\nu}h(c)^2\right). \tag{1}
```

These follow from [BKS, (1) and Theorem 1.5](https://arxiv.org/pdf/1905.00975). In the mean formula the initial shift in the hook formula is the sum of leg lengths. The sum of arm lengths minus the sum of leg lengths equals $`C(\nu)`$. In particular, (2) of the [mixture note](MIXTURE.md) gives

```math
 \mathrm{Var}\,m_V\le n(n-1)/4,
 \qquad \mathrm{Var}\,X=\mathbb E v_V+\mathrm{Var}\,m_V. \tag{2}
```

We seek a deterministic scale $`s`$ with $`v_V/s^2\to1`$ in probability and in mean, and $`\mathrm{Var}\,m_V=o(s^2)`$. The appropriate estimates differ according to the length of a longest line.

## No line contains almost all cells

Suppose $`n\to\infty`$ and $`a\ge\delta n`$ for some fixed $`\delta>0`$. Denote the sorted row and column sizes of $`D`$ by $`r_i,c_j`$. By the [long-line estimate](LINES.md), for each fixed $`i,j`$,

```math
 (V_i-r_i)/n\to0,\qquad (V'_j-c_j)/n\to0
```

in probability. Thus $`\mathrm{aft}(V)\ge\delta n/2`$ with probability tending to one. Also,

```math
 \sum_i V_i^3+\sum_j (V'_j)^3
   =\sum_i r_i^3+\sum_j c_j^3+o_{\Pr}(n^3).
```

Indeed the tail beyond the first $`k`$ terms of any such cubed list is at most $`n^3/(k+1)^2`$.

For every straight shape $`\nu`$ we have, uniformly,

```math
 \sum_{c\in\nu} h(c)^2
  =\tfrac13\left(\sum_i\nu_i^3+\sum_j(\nu'_j)^3\right)+O(n^2).
```

To see this, square one plus arm plus leg. The sums of squared arms and squared legs give the two cubic terms up to $`O(n^2)`$ by summing squares on each line. The sum of arm times leg counts ordered pairs of cells, one strictly to the right and one strictly below a common cell. The pair determines that cell, so the sum is at most $`n^2`$. The linear terms are also $`O(n^2)`$.

Take

```math
 s^2=\frac{n^3-\sum_i r_i^3-\sum_j c_j^3}{36}.
```

This is of order $`n^3`$. Indeed $`\sum r_i^2+\sum c_j^2\le n^2+n`$ since distinct cells share at most one line, and each summand is multiplied by at most $`(1-\delta)n`$ on passing from squares to cubes. Now (1) gives $`v_V/s^2\to1`$ in probability and in mean, the latter by uniform boundedness. Equation (2) makes the variance of the conditional mean negligible on this scale.

## A dominant line

Suppose $`n\to\infty`$ and $`1\le a=o(n)`$. We may transpose so that a row has length $`L=n-a`$. Transposition replaces $`X`$ by $`{n\choose2}-X`$, and both proposed standardized limits are symmetric. Greene's theorem gives $`V_1\ge L`$. We show

```math
 V_1-L=o_{\Pr}(a). \tag{3}
```

Temporarily relax the comparisons between this row and the other cells. As in the [counting argument](LINES.md), uniformly interleave a tableau on the remaining rows with the long row. A sufficient condition for validity is that the first $`a`$ and last $`a`$ positions all belong to the long row. Indeed the row above can overlap only the last $`a`$ cells of the long row, and the row below can overlap only its first $`a`$ cells. The retained fraction is at least

```math
 \frac{\binom{n-2a}{a}}{\binom n a}
   =\prod_{j=0}^{a-1}\left(1-\frac{2a}{n-j}\right)
   \ge\exp(-O(a^2/n))
```

for all large $`n`$.

In the relaxed row word, a longest weakly increasing subsequence uses the long row since $`L>a`$. It may use other rows only before its first and after its last use of that row. Its excess over $`L`$ is at most the maximum prefix excess of outside letters over long-row letters plus the analogous maximum suffix excess. This follows by subtracting the omitted long-row letters at the two ends, even if the subsequence omits more in the middle.

For a positive integer $`u`$ the probability that the prefix maximum reaches $`u`$ is at most

```math
 \sum_{j\ge u} (2\sqrt{a/n})^j .
```

Indeed an eligible prefix of length $`j`$ has at least $`\lceil j/2\rceil`$ outside letters. Each prescribed set of that many positions is entirely outside with probability at most $`(a/n)^{\lceil j/2\rceil}`$ by sampling without replacement. The same bound holds at the other end. For fixed $`\epsilon>0`$ take $`u=\lceil\epsilon a/2\rceil`$. The sum still tends to zero after multiplication by $`2\exp(O(a^2/n))`$, since $`\log(n/a)\to\infty`$ and $`a^2/n=o(a)`$. Conditioning on validity proves (3), including the case of bounded $`a`$.

Put $`b=n-V_1`$. Then $`0\le b\le a`$ and $`b/a\to1`$ in probability. For a straight shape with first row $`n-b`$, uniformly for $`0\le b\le a`$,

```math
 12v_\nu=b n^2+O(nb^2+nb). \tag{4}
```

Indeed without the legs the first-row hooks are $`1,\ldots,n-b`$. Their leg lengths sum to $`b`$, so the change in the sum of squares is at most $`2nb+b^2`$. All remaining hooks have length at most $`b`$. Subtracting from $`\sum_{j=1}^n j^2`$ in (1) proves (4). Consequently $`s^2=an^2/12`$ gives $`v_V/s^2\to1`$ in probability and in mean, again by boundedness.

If $`a\to\infty`$ then $`\mathrm{aft}(V)=b\to\infty`$ in probability, and (2) suffices for the center. If instead $`a=m`$ is fixed, $`b=m`$ with probability tending to one. On this event $`C(V)=\binom{n-m}{2}+O_m(1)`$, since the entries of the content sum below the first row are bounded in terms of $`m`$. Even on the exceptional event the difference from $`\binom{n-m}{2}`$ is $`O_m(n)`$. The expected squared difference is therefore $`o(n^2)`$. By (1) this again gives $`\mathrm{Var}\,m_V=o(s^2)`$.

## Convergence and necessity

In both regimes with $`a\to\infty`$, the straight-shape conditional law, centered at $`m_V`$ and scaled by $`\sqrt{v_V}`$, tends to standard normal in the following sense. For each bounded continuous test function its conditional expectation tends in probability to the Gaussian integral. Indeed [BKS, Theorem 5.8](https://arxiv.org/pdf/1905.00975) applies to every deterministic sequence with $`\mathrm{aft}`$ tending to infinity. For a fixed test function this gives uniform approximation over all shapes above a sufficiently large $`\mathrm{aft}`$ threshold, since otherwise one could select a violating sequence. Here $`\mathrm{aft}(V)\to\infty`$ in probability. When $`a=m`$ is fixed, the same reasoning uses BKS Theorem 6.2 for shapes of size tending to infinity and $`\mathrm{aft}=m`$, with the standardized sum of $`m`$ uniforms as limit.

Set the conditionally standardized variable $`Z`$ to zero when $`v_V=0`$, an event of probability tending to zero by the scale estimates. Averaging the bounded conditional expectations gives convergence of $`Z`$ to the stated limit. We have

```math
 \frac{X-\mathbb E X}{s}
 =\frac{\sqrt{v_V}}s Z+\frac{m_V-\mathbb E m_V}{s}.
```

The multiplier tends to one in probability and the second term tends to zero in mean square. By (2) also $`\mathrm{Var}\,X/s^2\to1`$. Slutsky's theorem proves the claimed convergences with the actual means and variances.

If $`a\to\infty`$ without a prescribed regime, every subsequence has a further subsequence on which $`a/n`$ converges. A positive limit gives the first regime and zero gives the second. Thus the Gaussian conclusion holds along the full sequence.

Conversely, if $`a`$ does not tend to infinity there is a subsequence on which it is constant. Bounded sizes along a further subsequence allow only finitely many laws, since empty rows and columns can be deleted. None is Gaussian. Otherwise the sizes tend to infinity. A single row or column gives a constant, and for fixed positive $`a`$ the limit just proved has bounded support. Neither case allows convergence to a standard Gaussian. This proves the converse and the theorem.
