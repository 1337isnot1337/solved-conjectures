# A Fourier bound for positive factorization, stable under perturbations

[Growth problem](README.md) · [Oberwolfach Problem 11, p. 1174](https://ems.press/content/serial-article-files/49476#page=12) · [Issue 1513](https://github.com/1337isnot1337/solved-conjectures/issues/1513)

**Partial theorem, 14 December 2026.** For every positive semidefinite convolution matrix on a finite abelian group of order $n$, the ratio of positive factorization cost to the sum of absolute entries satisfies

```math
 R(A)\le C\frac{n}{\log^{2+\delta}(2+n)},\qquad
 \delta=\log_2(\pi^2/8).
```

Here the cost is the infimum of $`\sum_j\|x_j\|_1^2`$ over finite decompositions $`A=\sum_j x_jx_j^*`$, and $A$ is nonzero. For an elementary abelian 2-group one may take $`\delta=1`$. These estimates include arbitrary spectral multiplicities, even when a positive proportion of the normalized eigenvalues have size $`1/\log^2 n`$. They exclude circulants and Boolean convolutions as examples attaining the [general upper bound](README.md). The sharp order for unrestricted matrices remains open.

The proof uses the [polynomial approximation](bands.md) in a different way. We subtract a polynomial **square** and factor the remaining positive operator in a new basis. A large set of characters contains a cube. Adjusting phases on that cube reduces the cost of factoring its projection. We transfer the resulting factors through a perturbation while leaving the polynomial part alone.

## A bound with a comparison matrix

Take a nonzero positive semidefinite $A$ over either field, with $n$ remaining coordinates after dropping any zero rows and corresponding columns. Use the normalization

```math
 d_i=\sum_j |A_{ij}|,\quad D=\mathop{\mathrm{diag}}(d_i),\quad
 B=D^{-1/2}AD^{-1/2},\quad L=\log(2+n).
```

Thus $`0\preceq B\preceq I`$ and $`\rho(B)=1`$ for $`\rho(X)=\|\,|X|\,\|_{2\to2}`$. Fix $`m=\max(2,\lfloor L/(16\log 7)\rfloor)`$. Label the coordinates by any finite abelian group $G$ and let $J$ be any positive contraction that is a convolution on $G$. One may also conjugate $J$ by a diagonal unitary. Write $`\|\cdot\|_{\mathrm{tr}}`$ for the trace norm. We prove

```math
 R(A)\le \frac{C}{L^2}
 \left(\frac{n}{L^\delta}
 +\left\|(I+m^2 B)^{-1}-J\right\|_{\mathrm{tr}}\right).
 \tag{1}
```

In particular, if $B$ differs by rank at most $r$ from a positive semidefinite convolution $B_0$, take $`J=(I+m^2B_0)^{-1}`$. The inverse difference has rank at most $r$ and operator norm at most one. This gives $`O(n/L^{2+\delta}+r/L^2)`$. For a nonzero convolution $A$ itself the absolute row sums are constant, so we can use $r=0$. In (1) it is the normalized matrix that is compared, and the diagonal weights need not be equal.

## Factoring arbitrary Fourier multipliers

Write $`\widehat G`$ additively and use the orthonormal vectors $`u_\chi(x)=\chi(x)/\sqrt n`$. We first show that **any** positive contraction $M$ diagonal in this basis has a finite factorization $`M=\sum_j y_jy_j^*`$ with

```math
 \sum_j\|D^{1/2}y_j\|_1^2
 \le C\left(\sum_i d_i\right)\frac{n}{L^\delta}.
 \tag{2}
```

Here $D$ can be any nonnegative diagonal matrix. The same estimate holds after diagonal unitary conjugation by applying that unitary to the factors.

**One cube.** Suppose $Q$ consists of all $k=2^t$ distinct sums

```math
 \chi_0+\sum_{j=1}^t \epsilon_j h_j,\qquad \epsilon_j\in\{0,1\}.
```

For unit complex numbers $a_j$ form

```math
 v(x)=\frac{\chi_0(x)}{\sqrt n}
       \prod_{j=1}^t(1+a_j h_j(x)).
```

Every Fourier coefficient in the orthonormal basis on $Q$ has modulus one, and the others vanish. For $`v_g(x)=v(x-g)`$, character orthogonality gives $`n^{-1}\sum_g v_gv_g^*=\sum_{\chi\in Q}u_\chi u_\chi^*`$. Independent uniform phases give $`\mathbb E\|v\|_1=\sqrt n(4/\pi)^t`$, since the mean of $`|1+e^{iu}|`$ is $`4/\pi`$. Fix a choice at most that large. In the elementary 2-group case take every $a_j=1$. The product is nonnegative and has mean one by distinctness of the sums, so $`\|v\|_1=\sqrt n`$. In both cases $`\|v\|_1^2\le n k^{1-\delta}`$.

Cauchy–Schwarz with weights $`|v(x-g)|`$, followed by summation in $g$, gives

```math
 \frac1n\sum_g\|D^{1/2}v_g\|_1^2
 \le \frac{\sum_i d_i}{n}\|v\|_1^2
 \le \left(\sum_i d_i\right) k^{1-\delta}.
 \tag{3}
```

**Packing a set of characters.** Any nonempty set $S$ of size $s$ contains such a cube with

```math
 k\ge c L/\log(2n/s).
 \tag{4}
```

For large $n$ choose the largest power of two at most $`(\log n)/(2\log(2n/s))`$, using one if the threshold is smaller. Start with $S_0=S$. After $j$ directions let $Q_j$ be their subset sums and $S_j$ the bases whose translate of $Q_j$ lies in $S$. To double $Q_j$, avoid the at most $`4^j`$ differences in $`Q_j-Q_j`$. The sum over $h$ of $`|S_j\cap(S_j-h)|`$ is $`|S_j|^2`$. If $`|S_j|\ge 2\cdot4^j`$, some allowed $h$ gives $`|S_{j+1}|\ge |S_j|^2/(2n)`$. The resulting lower bound $`2n(s/(2n))^{2^j}`$ for $`|S_j|`$ stays at least $`2\sqrt n`$ through the target size when $k>1$. This suffices since $`k^2=O(\log^2 n)`$. A singleton handles bounded $n$ with a smaller absolute constant.

Remove one such cube at a time. On a step from $s$ to $s-k$ the cost in (3), divided by $`\sum_i d_i`$ when positive, is at most $`C k(\log(2n/s)/L)^\delta`$. Charging each removed point a different integer from $s-k+1$ through $s$ bounds the total by

```math
 \frac{C}{L^\delta}\sum_{a=1}^n \log^\delta(2n/a)
 \le C'\frac{n}{L^\delta},
```

by comparison with the integral on $`(0,n]`$. This proves (2) for a projection onto any set of characters. A multiplier between zero and one is a convex combination of such projections, by thresholding at a uniform level. There are only finitely many distinct projections. Scale their factors by the square roots of their weights.

## Splitting off a polynomial square

We need a real polynomial $p$ with absolute coefficient sum at most $`C7^{4m}`$ and a nonnegative function $f$ on $`[0,1]`$ with absolute bounds on its supremum and Lipschitz constant, such that for $`0\le x\le1`$,

```math
 x=p(x)^2+m^{-2} f\left(\sqrt{\frac{m^2x}{1+m^2x}}\right)^2.
 \tag{5}
```

The regularity of the **square root of the remainder** will allow us to transfer (2). Use an even kernel of integral one on $`[-\pi,\pi]`$,

```math
 K(u)=Z^{-1}\left|\sum_{j=0}^{m-1}e^{-j/m}e^{iju}\right|^8,
 \qquad K(u)\asymp m(1+m|u|)^{-8}.
```

Indeed the numerator of the geometric sum has modulus between $`1-e^{-1}`$ and $`1+e^{-1}`$, and the denominator has modulus comparable to $`m^{-1}+|u|`$. Thus $`Z\asymp m^7`$. All comparisons use absolute constants.

Let $q$ be the periodic convolution of $K$ with the sign of sine, using integration against $`K(u)\,du`$. It is an odd trigonometric polynomial of degree at most $`4(m-1)`$ and changes sign on translation by $`\pi`$. Therefore $`2\sin\theta\,q(\theta)`$ is even and $`\pi`$-periodic, and equals $`p(4\sin^2\theta)`$ for a real polynomial $p$. Its cosine coefficients are bounded by four. Since $`\cos(2j\theta)=T_j(1-x/2)`$ for $`x=4\sin^2\theta`$, the Chebyshev recurrence bounds the coefficient sum of each term without its amplitude by $`7^j`$. Summing gives the asserted bound.

Take $`0\le\theta\le\pi/6`$, so $`x=4\sin^2\theta`$ runs from zero to one. Put $`w=1+m\theta`$. Then

```math
 1-q(\theta)^2\asymp w^{-7},\qquad
 |q'(\theta)|\le C m w^{-8}.
```

For the upper estimate on $1-q$ integrate the tail $`|u|\ge\theta`$. For the lower estimate the sign is negative on $`\theta\lt u\lt 2\theta+1/m`$, giving at least a constant times $`w^{-7}`$. The sign is positive on $`-1/m\lt u\lt0`$, so $1+q$ is bounded below. The derivative equals $`2(K(\theta)-K(\theta-\pi))`$ by differentiating the integration limits.

Define

```math
 z=\frac{2m\sin\theta}{\sqrt{1+4m^2\sin^2\theta}},\qquad
 f(z)=2m\sin\theta\sqrt{1-q(\theta)^2}.
```

This gives (5) and a uniform supremum bound. The derivative of the right side with respect to $`\theta`$ is bounded in modulus by $`C m w^{-7/2}`$ by the two estimates above. Since $`dz/d\theta\asymp m w^{-3}`$, the Lipschitz constant is bounded. Continue $f$ constantly from the last value of $z$ to one.

## Transferring the factors

Set $`H=(I+m^2B)^{-1}`$, $`X=f(\sqrt{I-H})`$ and $`Y=f(\sqrt{I-J})`$. In the two eigenbases the entries of a function difference are the scalar differences multiplied by the overlaps of the eigenvectors. Hence the Lipschitz estimate followed by the square-root trace inequality gives

```math
 \|X-Y\|_F^2\le C\|\sqrt{I-H}-\sqrt{I-J}\|_F^2
 \le C\|H-J\|_{\mathrm{tr}}.
```

For the last inequality, write $`U=\sqrt{I-H}`$, $`V=\sqrt{I-J}`$ and diagonalize $`U-V`$. In that basis the diagonal of $`U^2-V^2`$ has entries $`(U-V)_{ii}(U+V)_{ii}`$, of modulus at least $`(U-V)_{ii}^2`$. Their absolute sum is at most the trace norm.

By (2) applied to $`Y^2`$ after division by an absolute constant, take a factor matrix $F$ with $`FF^*=Y^2`$ and the cost in (2) up to a constant. After adjoining zero columns we can write $`F=Y W`$ with $`WW^*=I`$. Indeed in an eigenbasis of $Y$ the rows of $F$ are orthogonal with lengths the corresponding eigenvalues. Divide the nonzero rows by their lengths, complete the orthonormal rows and return to the original basis.

Use the columns of $`D^{1/2}p(B)`$ and $`m^{-1}D^{1/2}XW`$ to factor $A$, exactly by (5). The first cost is at most $`C7^{8m}\sum_i d_i`$ by $`\rho(B)=1`$ and submultiplicativity. In the second part use $`XW=F+(X-Y)W`$. The sum of squared weighted column norms of the error before division by $m$ is at most

```math
 \left(\sum_i d_i\right)\|(X-Y)W\|_F^2
 =\left(\sum_i d_i\right)\|X-Y\|_F^2
```

by Cauchy–Schwarz. The squared triangle inequality gives (1), since $`7^{8m}=O(\sqrt{2+n})`$ and $`m\asymp L`$. For real $A$, splitting each complex factor into real and imaginary parts preserves the real covariance and cannot increase cost, by the triangle inequality in the Euclidean plane.

## Scope and checks

This is a written research result by OpenAI Codex for Cinna Davis's project. No independent review, refereeing or Lean verification. The [earlier screen](paths-audit.md) and [issue update](https://github.com/1337isnot1337/solved-conjectures/issues/1513#issuecomment-7716567982) cover the source and bounded search for a full resolution. [Fawzi, Saunderson and Parrilo](https://arxiv.org/abs/1503.01207) use Fourier structure and chordal covers to study sparse sums of squares. Here we bound total squared coefficient norms for arbitrary support by decomposing the level sets of the residual multiplier. The stability term refines the [resolvent comparison](resolvent.md) when a Fourier projection has large entrywise modulus.

Run `python3 research/balan-jiang-factorization/check_abelian.py` with NumPy and assertions enabled. The [numerical checks](check_abelian.py) exercise 15 cubes with weighted translations, six polynomial splits and six transfers from singular convolutions with a rank-one change. The asymptotic estimates and transfer argument are written proofs.
