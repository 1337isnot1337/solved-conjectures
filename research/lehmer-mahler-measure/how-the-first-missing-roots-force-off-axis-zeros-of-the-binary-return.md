# How the first missing roots force off-axis zeros of the binary return

At an odd prime $`p`$ put $`n=\lceil\log_2p\rceil`$. For $`x\in\mathbb F_p^\times`$ let $`b`$ be the largest number of dissociated sites among $`1,x,\ldots,x^{n-1}`$, meaning that their binary sums are all distinct. Write $`E`$ for minus the natural log of the collision probability of the full fair word and put $`h=(E+1)/n`$. At complex step weight $`z`$ the return polynomial is

```math
 D_x(z)=\frac1p\sum_{a\in\mathbb F_p}\prod_{i=0}^{n-1}
             (1+z\cos(2\pi ax^i/p)).
```

Zeros count with multiplicity. Put $`K=\lfloor c_0(\ln n/\ln\ln n)^{1/4}\rfloor`$ with a sufficiently small absolute $`c_0>0`$. For some absolute $`c>0`$, at every sufficiently large prime and every $`x`$ of order greater than $`2n`$,

```math
 \sup_{|z|\le R_0}|D_x(z)-1|=o(1),\qquad
                 R_0=\frac{c\sqrt{bK}}{n}.                              \tag{1}
```

The error tends to zero uniformly. For absolute $`C,c_1,h_0>0`$, at each such mark with $`h\le h_0`$,

```math
 \#\{\rho:D_x(\rho)=0,\ |\rho|\le Ch,\quad
                      |\mathop{\mathrm{Re}}\rho|>|\mathop{\mathrm{Im}}\rho|\}
 \ \ge\ c_1\frac{bK}{E+1}
 \ \gg\ \frac{K}{\ln(2n/E)}.                                           \tag{2}
```

At orders above $`\sqrt p`$ the last quantity is uniformly $`\gg(\ln n)^{1/4}/(\ln\ln n)^{5/4}`$. Thus every high-order candidate with $`E=o(n)`$ must have a diverging number of roots in these open sectors inside the disk of radius $`Ch`$. On larger shrinking scales $`r`$ with $`h=o(r)`$, the limiting zero measure is concentrated on the imaginary axis. [Angular measure (1)](where-the-complex-zeros-of-the-original-binary-return-accumulate.md#the-limiting-measure-in-a-shrinking-annulus)

## The initial coefficients and the zero-free disk

Write $`D_x(z)=1+\sum_{s=1}^n a_s z^s`$. Expanding the cosine factors gives $`2^s a_s`$ signed zero words on $`s`$ distinct sites. None has size one or two since the order is greater than $`2n`$. Partition each word into subwords that vanish and are minimal under deletion of a nonempty proper subsum with the same signs.

A minimal signed subword on $`t`$ sites has at most $`n\exp(C_2t^5\ln(2t))`$ possibilities. Fix one exponent and its sign, move this term to the right, and apply the prescribed-sum bound with $`t-1`$ variables in the whole window. The bound over the prime field is $`\exp(C_3(t-1)^5\ln(2t))(1+n/\ln p)^{t-1}`$, with $`C_3`$ absolute. The sign choices and the last factor cost only $`\exp(O(t))`$. The target is nonzero, the left side has no vanishing subsum, and $`n`$ is below the order. This finite-field theorem is uniform in the growing number of terms. Its proof specializes solutions in each exponent cell to a common characteristic-zero unit equation by minors of coefficient length at most $`t!`$. [Finite prescribed-sum bound (4)](how-much-two-minimal-signed-relations-can-overlap.md#a-prescribed-sum-of-powers) · [Anchored count (3)](recovering-a-sparse-set-of-powers-beyond-the-logarithmic-window.md#the-count-with-one-marked-occurrence)

There are at most $`s/3`$ blocks. Sum over the at most $`2^s`$ ordered compositions of $`s`$ with parts $`t_i\ge3`$, allowing all independent choices of blocks. Since $`\sum_i t_i^5\ln(2t_i)\le s^5\ln(2s)`$, this gives

```math
             a_s\le n^{s/3}\exp(C_4s^5\ln(2s))\qquad (s\ge3).          \tag{3}
```

For $`s\le K`$ choose $`c_0`$ small enough that $`C_4s^4\ln(2s)\le(\ln n)/24`$. Since $`b\le n`$, (3) gives $`a_s R_0^s\le(c\sqrt K\,n^{-1/8})^s`$. Their sum is $`o(1)`$.

For the tail the translated dissociated masks give $`\ln D_x(2r)\le 2nr^2(2n-1)/b`$ for $`0<r\le1/2`$. This uses Hölder over the $`2n-1`$ shifts of a maximum mask and the exponential chord bound on each mask. As all coefficients are nonnegative,

```math
  \sum_{s>K}a_s R_0^s\le 2^{-K}D_x(2R_0)
                      \le\exp[-K\ln2+4c^2K].
```

Choose $`4c^2<(\ln2)/2`$. This tail and the small coefficients prove (1). [Translated-mask estimate before (5)](where-the-complex-zeros-of-the-original-binary-return-accumulate.md#finite-bounds-and-the-converse-at-the-original-width)

## The inverse square moment at the measured entropy scale

The first two coefficients vanish, so factoring at zero and taking the second Taylor coefficient of $`\ln D_x`$ gives the exact identity

```math
                             \sum_{\rho}\rho^{-2}=0.                    \tag{4}
```

The angular law gives absolute $`J,c_2>0`$ such that whenever $`0<r\le1/J`$ and $`h/r\le1/J`$, at least $`c_2nr`$ zeros lie in $`r<|\rho|<2r`$ and make angle less than $`\pi/8`$ with one of the two imaginary half-axes. Indeed, take a continuous test between zero and one supported inside those rescaled sectors and positive on an interval of the imaginary axis. Its limiting integral is bounded below uniformly because the density coefficient in the angular law is at least $`1/(2\pi)`$. If no $`J`$ worked, a sequence with $`r\to0`$ and $`h/r\to0`$ would violate that law. In particular we can take $`r=Jh`$ for $`h\le J^{-2}`$.

Each of these roots has $`\mathop{\mathrm{Re}}(\rho^{-2})\le-\cos(\pi/4)/(4r^2)`$. Thus the total positive part of the real terms in (4) must be at least $`c_3n/r`$. Jensen's estimate $`N(t)=\#\{|\rho|\le t\}\le2nt/\ln2`$ bounds $`\sum_{|\rho|>Ar}|\rho|^{-2}\le C_4 n/(Ar)`$, by summing over dyadic shells. Fix an absolute $`A`$ large enough to leave at least $`c_3 n/(2r)`$ in positive terms at radii at most $`Ar`$. They satisfy precisely $`|\mathop{\mathrm{Re}}\rho|>|\mathop{\mathrm{Im}}\rho|`$. By (1) each contributes at most $`R_0^{-2}`$. Their count is consequently at least $`c_3 n R_0^2/(2r)\gg bK/(E+1)`$.

For the remaining estimates write $`Y`$ for the size of the full binary support. Cauchy–Schwarz gives $`E\le\ln Y`$. Sauer's bound gives $`Y\le\sum_{j\le b}\binom nj\le(\mathrm en/b)^b`$, with the binomial sum starting at zero. Thus, on writing $`v=b/E`$, one has $`1\le v\ln(\mathrm en/E)+v\ln(1/v)`$. Since $`v\ln(1/v)\le1/\mathrm e`$, this proves $`b/E\gg1/\ln(2n/E)`$. Also $`E\ge b\ln2`$: conditioning on the bits off a dissociated mask bounds every atom by $`2^{-b}`$, and the collision probability is at most the largest atom. In particular $`E+1\ll E`$, which yields (2). [Binary shattering bound](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md#an-upper-bound-from-dissociated-positions)

Finally, at order greater than $`\sqrt p`$ the all-prime rank bound gives $`b\gg n(\ln\ln n/\ln n)^3`$. It applies at our $`n=\lceil\log_2p\rceil`$, which lies between $`Q=\ln p`$ and $`Q(\ln Q/\ln\ln Q)^3/\ln(2+(\ln Q/\ln\ln Q)^3)`$ for all sufficiently large $`p`$. Hence $`E\gg n(\ln\ln n/\ln n)^3`$ and $`\ln(2n/E)=O(\ln\ln n)`$. Inserting this and the definition of $`K`$ into (2) gives the claimed uniform divergence. [Rank bound and its Dobrowolski input](how-the-depth-of-a-scattering-channel-controls-the-exceptional-multiplier-count.md#applying-the-two-estimates)
