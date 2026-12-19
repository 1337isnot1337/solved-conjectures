# Dense exponential patterns obstruct Sidon supersets with small sumset gaps

[Problem overview](README.md) · [Source and checks](pattern-review.md) · [Finite tests](check_patterns.py) · [Issue 783](https://github.com/1337isnot1337/solved-conjectures/issues/783)

The [earlier modular obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/7e151056b364e90b2e51eb04faaea5e29559e904/research/erdos-153-sidon-gaps/MODULAR-EXTENSIONS.md) requires the given marks to belong to a larger structured set. Here an obstruction can come from a **subset** of the marks. All remaining marks are arbitrary, subject only to the Sidon condition. They may include both endpoints and almost all the points of the set.

The [last section](#5-when-the-retained-pattern-is-a-cut-of-a-cyclic-sidon-set) gives a second obstruction for standard representatives of any near-perfect cyclic Sidon set.

## 1. Statement

Let $p$ be an odd prime, $g$ a primitive root modulo $p$ and $u$ a nonzero residue. Write $`[x]_p`$ for the least nonnegative representative. Fix constants $`0\lt\alpha\lt1`$ and $C\ge2$. Take a positive integer $R$ with $`2p\le R\le Cp`$. Let $J$ be any interval of at least $`\alpha p`$ consecutive integers in $`[1,p-1]`$. Put

```math
 z_j=[ug^j]_p,\qquad
 B=\{Rj+z_j:0\le j\le p-2,\ z_j\in J\}.
```

This is the exponential graph underlying the Welch Costas array and Ruzsa's cyclic Sidon construction. Here we use an ordinary integer radix. Indeed the nonzero first-coordinate difference $d$ and the low-digit difference $w$ of two distinct graph points determine the first low digit by

```math
 z_j\equiv\frac{w}{1-g^{-d}}\pmod p .
 \tag{1}
```

The radix prevents confusion between different $d$ in an equality of integer differences. Thus $B$ itself is Sidon.

**Theorem.** Let $A$ be a finite integer Sidon set with $n$ marks containing all but at most $r$ points of a translate of $B$. Then, for every real interval $I$ of length $L$,

```math
 |A\cap I|\ll_{\alpha,C} L/p+p^{2/3}+r.
 \tag{2}
```

For large $p$ and $`r=o(p)`$, the mean squared consecutive gap in $A+A$ satisfies

```math
 Q(A)\gg_{\alpha,C}\frac{p^2}{n^2}
 \log\left(\frac p{p^{2/3}+r}\right).
 \tag{3}
```

For example, if $`r\le p^{1-\epsilon}`$ for some fixed $`\epsilon>0`$, then $`Q(A)\to\infty`$ whenever $`n=o(p\sqrt{\log p})`$. This allows the retained pattern to be a vanishing fraction of the marks. It need not be an interval of consecutive exponents. The theorem also gives divergence when $`n=O(p)`$ and $`r=o(p)`$ without a power saving. It does not require a homomorphism on the whole of $A$.

## 2. A sum over short horizontal displacements

The following estimate uses only the uniqueness of differences **within** columns. Let $H$ be a collection of $m$ points $`(x,y)`$ with $x$ an integer in an interval of diameter $D$ and $`y\in\mathbb F_p`$. For each column let $H_x$ be its set of ordinates. Assume each nonzero difference of two ordinates in one column occurs at most once among all ordered within-column pairs. Take $`1\le D\lt(p-1)/2`$ an integer. Choose any distinct nonzero residues $`\lambda_d`$ indexed by the signed integers $`0\lt |d|\le D`$.

For an integer $`1\le s\le p/2`$ take $T$ to be the residues of $`0,\ldots,s-1`$. Choose a residue $c$ and use the weight

```math
 W(y)=\frac1s \#\{(v,w)\in T^2:c+v-w=y\}.
```

It lies in $[0,1]$, is supported within $s-1$ steps of $c$, and sums to $s$. Then

```math
 \left|
 \sum_{\substack{(x,y),(x',y')\in H\\x\ne x'}}
 W(\lambda_{x-x'}(y-y'))
 -\frac{s}{p}\left(m^2-\sum_x |H_x|^2\right)
 \right|
 \le 2Dm+p\sqrt{2D}.
 \tag{4}
```

**Proof.** Write $`e_p(t)=\exp(2\pi i t/p)`$ and use the unnormalized Fourier transform with negative sign. The Fourier transform of $W$ has absolute values $`|\widehat{1_T}(k)|^2/s`$ and hence total absolute sum $p$. For each $k$ put

```math
 F_x(k)=\sum_{y\in H_x} e_p(ky),\qquad
 \sum_x |F_x(k)|^2=m+E_k .
```

The error $E_k$ is the Fourier sum over the nonzero within-column differences, which are all distinct. Orthogonality gives

```math
 \sum_k |E_k|^2 = p \sum_x |H_x|(|H_x|-1)\le p(p-1).
 \tag{5}
```

The zero Fourier term of the weight in (4) gives its stated main term. For the rest, collecting by frequency $`k\ne0`$ of the **ordinate difference** gives the sum

```math
 \frac1p\sum_{k\ne0}\sum_{0\lt|d|\le D}
 \widehat W(k/\lambda_d)
 \sum_x F_x(k)\overline{F_{x-d}(k)} .
```

The innermost sum has magnitude at most $`m+E_k`$ by Cauchy–Schwarz, with empty columns contributing zero. Set $`b_k=\sum_d |\widehat W(k/\lambda_d)|`$ over the indicated displacements. We have $`\sum_{k\ne0}b_k\le2Dp`$. Also $`b_k\le p`$ for each nonzero $k$, by distinctness of the multipliers. Thus $`\sum_{k\ne0} b_k^2\le 2Dp^2`$. Applying (5) and Cauchy–Schwarz in $k$ bounds the magnitude by $`2Dm+p\sqrt{2D}`$, as claimed.

## 3. Matching the integer differences

Translate $A$ so the retained pattern is $`B_0=A\cap B`$. Write all points of $`(A\setminus B_0)\cap I`$ uniquely as $`Rx+y`$ with $`0\le y\lt R`$. Take $`D=\lceil L/R\rceil+1`$. First assume $`D\lt(p-1)/2`$.

Put $`s=\lfloor\alpha p/8\rfloor`$ and assume $p$ sufficiently large. Split the ordinates into $`O_{\alpha,C}(1)`$ consecutive intervals of at most $s$ integers. Fix one part and take $H$ to be the corresponding points with ordinates reduced modulo $p$. There is no identification within a column. All signed ordinate differences have magnitude less than $s$ before reduction. Equality modulo $p$ between two of them therefore implies integer equality. Within a column they are actual differences in $A$. This verifies the assumption of (4), including between different columns. It also shows $`\sum_x |H_x|^2\le m+p`$.

Take $c$ in the middle of $J$ so every integer within $2s$ of it belongs to $J$. Use

```math
 \lambda_d=(1-g^{-d})^{-1}.
```

All displacements are nonzero and pairwise distinct modulo $p-1$, as needed for distinct multipliers. For each pair making a positive contribution to (4) let $`d=x-x'`$ and write $w$ for the **integer** ordinate difference. Define $`z=[\lambda_dw]_p`$. Both $z$ and $`z-w`$ belong to $J$ by the choice of $c$ and the bound on $w$. Also $`z-w\equiv g^{-d}z\pmod p`$. There is a unique exponent $`0\le j\le p-2`$ with $`z_j=z`$.

Unless $`j-d`$ falls outside the exponent range, the two pattern points with exponents $j$ and $`j-d`$ have actual difference $`Rd+w`$. This equality is over the integers, including the low digits. At least one of these two points must be absent from $B_0$, since the same nonzero difference already comes from a pair outside $B_0$.

For each fixed signed displacement $d$ there are at most $`|d|`$ exponents with the range problem and at most $2r$ further exponents affected by a missing point. A given exponent accounts for at most one contributing pair for this $d$. Indeed $z$ determines $w$ modulo $p$, hence determines it as a signed integer in the short range, and $`Rd+w`$ determines the ordered pair by the Sidon property. Thus the weighted count is at most

```math
 \sum_{0\lt |d|\le D}(|d|+2r)=D(D+1)+4Dr .
```

Combining this with (4), and using $`s/p\gg_\alpha1`$, gives

```math
 m^2\ll_\alpha Dm+p\sqrt D+D^2+Dr,
 \qquad
 m\ll_\alpha D+\sqrt p\,D^{1/4}+\sqrt{Dr}.
```

If $`D\ge p^{2/3}`$ the middle term is at most $D$, and otherwise it is at most $`p^{2/3}`$. The last term is at most $D+r$. Summing over the bounded number of parts and including the at most $D+1$ retained graph points in the original interval proves (2) in this range.

For larger $D$ one can simply bound the number of marks by $`1+\sqrt{2L}`$ from distinct positive differences. In this case $`L\gg p^2`$, so this is $`O(L/p)`$. Bounded primes can be absorbed in the constants.

## 4. The gap cost

Let $`Q(A)`$ be as in [the question](TRANSFER.md#what-this-excludes). Translate the minimum to zero. For $`r=o(p)`$, $`n\ge\alpha p/2`$ eventually, and distinct differences give diameter at least $`c_\alpha p^2`$ for a fixed $`c_\alpha>0`$. Use dyadic windows $[L,2L]$ with

```math
 p(p^{2/3}+r)\le L\le c_\alpha p^2/2 .
```

Each contains at most $`O_{\alpha,C}((L/p)^2)`$ sums by (2) applied to $[0,2L]$. Clip gaps to this window. Their total length is $L$ and there are at most one more positive-length clips than sums there. Thus the squared cost is $`\gg_{\alpha,C} p^2`$. As in the [earlier clipping proof](https://github.com/1337isnot1337/solved-conjectures/blob/7e151056b364e90b2e51eb04faaea5e29559e904/research/erdos-153-sidon-gaps/MODULAR-EXTENSIONS.md#a-one-sided-discrepancy-criterion), these lower bounds add over windows. Dividing by $`n(n+1)/2`$ proves (3), since the logarithm tends to infinity.

## 5. When the retained pattern is a cut of a cyclic Sidon set

There is a separate argument for a cyclic pattern occupying a single interval of representatives. This version does not use (4).

Suppose $A$ contains a translate of the standard representatives $`B\subset[0,M-1]`$ of $k$ elements forming a Sidon set modulo $M$. Write $`r=M-1-k(k-1)`$ and suppose $`r=o(k^2)`$. These can be the survivors of an initially larger pattern. For any interval $I$ of length $L$,

```math
 |A\cap I|\ll L/k+\sqrt{k+r},
 \qquad
 Q(A)\gg \frac{k^2}{n^2}\log\left(\frac{k}{\sqrt{k+r}}\right).
 \tag{6}
```

Translate $A$ to include $B$. Every cyclic interval of $s$ sites has at most $`2ks/M+2\sqrt{k+r}`$ points of $B$ when $`1\le s\le M/2`$. For $T$ an interval of $s$ sites starting at zero, sum two translates of the triangular weight
```math
 \frac1s(1_T*1_{-T})(x)
```
centered at the two ends of the given interval. The sum is at least one throughout the interval. Each weight has Fourier absolute sum $M$ and mean $s/M$. The [difference identity](TRANSFER.md#5-application-and-scope) bounds each nonprincipal character sum of $B$ by $`\sqrt{k-1+r}`$.

Now assume $`1\le L\le M/4`$. Every positive integer difference of two points of $`(A\setminus B)\cap I`$ is at most $L$. It is either one of the $r$ missing residues, or has a unique modular representation by $B$. In the latter case the representing integer difference cannot equal it, by the Sidon property in $A$. The only possibility is a difference smaller by $M$. The two marks of $B$ must then lie in the first and last $`\lceil L\rceil`$ sites, respectively. Thus the number of such differences is at most

```math
 r+O\big((L/k+\sqrt{k+r})^2\big).
```

Taking square roots and including the points of $B$ in $I$ proves the first part of (6). For the points of $B$ use at most $`\lfloor L\rfloor+1`$ consecutive sites, shortening at the ends of $`[0,M-1]`$ if needed. Lengths below one are immediate. Lengths above $M/4$ follow from the elementary diameter bound. The same clipping argument as in Section 4 gives the second part, starting at $`L=k\sqrt{k+r}`$.

This variant assumes only a large structured subset, with no restriction on the diameter of $A$. The use of one interval of representatives matters. If arbitrary independent lifts of the retained points are allowed, a missing short integer difference need not come from the two ends of one period.

[Reproduction and scope](pattern-review.md) · [Finite checker](check_patterns.py). Written by Cinna Davis with OpenAI Codex, 12 December 2026. Author checks only, without independent review, external refereeing or Lean verification.
