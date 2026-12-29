# How much an added block reduces collision at a slow prime multiplier

Let $`u_j(x)`$ be the collision probability of the sum of independent fair bits on $`1,x,\ldots,x^{j-1}`$ in $`\mathbb F_p`$. Write $`E_j=-\ln u_j(x)`$, $`E_0=0`$, $`n=\lceil\log_2p\rceil`$ and $`h=E_n/n`$. Suppose $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. There are absolute positive constants in the following statements, valid at every sufficiently large prime with $`h`$ sufficiently small. One monic integral polynomial $`D`$ with unit constant term, vanishing at $`x`$ modulo $`p`$, works for every pair $`m,t`$ of nonnegative integers with $`t>0`$ and $`m+t\le n`$. Put $`d=\deg D`$, $`H=\ln M(D)`$, and let $`r`$ count its strictly contracting roots with multiplicity. Then $`H\ll h`$ and $`d\ll nh/\ln(2+1/h)`$. Define $`\epsilon(h)=\exp[-c\exp(c'/h)]`$ and $`B(s)=\ln[2/(1+e^{-s/2})]`$. The original binary collision satisfies both bounds

```math
\begin{aligned}
 E_{m+t}-E_m
 &\ge t B\!\left(\max\{e^{2H}-1,\,2^{d/(m+t)}-1\}\right)
                  - C\min(d,m+t)\epsilon(h)
\\ E_{m+t}-E_m
 &\ge t\bigl(H-\tfrac{113}{2940}H^3-O(H^4)\bigr)
                  -\tfrac12 r\ln2-C\min(d,m+t)\epsilon(h).
\end{aligned}                                                          \tag{1}
```

In particular, let $`f(n)=(\ln(3+n)/\ln\ln(5+n))^3`$. Every window with $`t/(m+t)\ge C_1\epsilon(h)`$ satisfies

```math
 \frac{u_{m+t}(x)}{u_m(x)}
 \le\exp\!\left[-c_1t\max\{1/f(n),\,\min(1,d/(m+t))\}\right].          \tag{2}
```

Thus for each fixed $`\delta>0`$, at every high-order mark either $`E_n\ge c_\delta n`$ or (2) holds simultaneously whenever $`t\ge\delta(m+t)`$. At $`h\le c_2/\ln\ln n`$ it holds even for one added bit at every prefix. Along any sequence with $`h\to0`$ and $`h=O(H)`$, each added block with $`t\ln(2+1/h)/n\to\infty`$ has cost at least $`(1-o(1))tH`$, uniformly in $`m`$. If $`h/H\to1`$, then $`(E_{m+t}-E_m)/(tH)\to1`$ uniformly for $`t\ge\delta n`$. For the upper bound subtract the second inequality of (1) on the two complementary segments from $`E_n`$. Their combined errors are $`o(nH)`$. For a fixed native polynomial the logarithm of its binary support at length $`j`$ is at most $`jH+O_D(\ln(2+j))`$, by lattice counting of all conjugate derivative coordinates. Thus $`H`$ is the upper endpoint for a uniform asymptotic lower slope obtained from that source. [Native support count](binary-entropy-at-small-mahler-measure.md#stable-companion-and-entropy)

## Paying for the degree of the selected polynomial

Apply the inverse theorem for a prescribed modular factor to $`T-x`$. We record a choice of the plateau that sharpens its error at all subsets of the original positions. For the length-$`N`$ relation lattice the low subspace $`V_N`$ has nonincreasing positive codimensions $`k_N\le C_0 E_n`$ throughout $`n\le N\le2n`$. Its projected lattice $`\Gamma_N`$ has every rank-$`j`$ subdeterminant at least $`e^{wj}`$, with $`w=(\ln2)(\ln p)/(8E_n)`$. Start the plateau search at $`n+\lceil C_0E_n\rceil`$. Within another $`\lceil C_0E_n\rceil`$ steps two consecutive codimensions agree. Decrease the absolute upper bound on $`h`$ so these widths stay below $`2n`$. At the first width $`N`$ of this pair,
```math
 V_N=T^\ell D\,\mathbb Q[T]_{\lt N-k_N},\qquad \ell+d\le k_N .
```
Here the primitive generator divides a nonzero signed difference in a large binary fiber, hence the trimmed polynomial $`D`$ has both end coefficients of modulus one. Saturation and $`x\ne0`$ give $`D(x)=0`$ in the field. [Plateau, saturation, and degree and measure bounds, (1)–(3)](what-many-simultaneous-power-relations-cost-in-one-binary-word.md#bounding-codimension-from-the-word-itself)

Pad the original word by shifting it by $`T^\ell`$ into width $`N`$. Because $`N-n\ge k_N`$, the kernel of projection off $`V_N`$ on this word consists of exactly the multiples of $`D`$. Its projected space has dimension at most $`d`$, and restricting the word to a mask $`J`$ further bounds the dimension by $`|J|`$. A modular return projects into the intersection of this space with $`\Gamma_N`$, which inherits all the subdeterminant bounds. For an orthogonal projection of independent fair differences its atom at $`v`$ is at most its zero atom times $`e^{-\|v\|^2/2}`$. Sum over the intersection lattice using the weakly stable Gaussian bound. The shift preserves the modular zero event, and the projected zero event is precisely the native return. If $`u_D(J)`$ and $`u_x(J)`$ denote the two returns, this gives
```math
 0\le\ln\frac{u_x(J)}{u_D(J)}
 \le C\min(d,|J|)\epsilon(h).                                          \tag{3}
```
The full mask now gives the same $`H`$ and $`d`$ bounds by the native reflected Gaussian and the disjoint power bases used in the cited inverse theorem. A cyclotomic factor marked at $`x`$ would have degree $`\ge\sqrt{\mathop{\mathrm{ord}}_p(x)/2}>d`$. Dobrowolski applied to a marked irreducible factor thus gives $`H\gg1/f(n)`$. [Projected atom and weakly stable theta estimates, (3)–(4)](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#bounding-each-projected-atom-relative-to-the-zero-atom)

## One bit after an arbitrary prefix

Write $`\beta=T\bmod D`$ and let $`u_j(D)`$ be the native return. A signed digit takes the values $`-1,0,1`$ with probabilities $`1/4,1/2,1/4`$. For independent such digits, let $`\nu`$ be the law on sites $`\beta,\ldots,\beta^j`$. The unit $`\beta`$ gives $`\nu(0)=u_j(D)`$ and $`u_{j+1}(D)=(\nu(0)+\nu(1))/2`$. For any real linear functional $`y`$ with $`y(1)=1`$, the tilted atom inequality gives
```math
 \frac{\nu(1)}{\nu(0)}
 \le \exp\!\left[-\frac1{2\sum_{i=1}^j y(\beta^i)^2}\right].            \tag{4}
```
Indeed the tilted quotient is at most $`e^{-s}\prod_i\cosh(sy(\beta^i))`$. Use $`\cosh z\le e^{z^2/2}`$ and minimize over $`s`$. This estimates the atom in the entire algebra, using a functional to choose the tilt.

There are two useful choices. On the whole quotient use its power basis, let $`A_0`$ denote multiplication by $`\beta`$, and $`v`$ represent $`1`$. Write $`G_j=\sum_{i=0}^{j-1} A_0^ivv^{\mathsf T}(A_0^i)^{\mathsf T}`$. If $`j\ge d`$ this is positive definite. The largest reciprocal denominator $`1/\sum y(\beta^i)^2`$ in (4) equals $`s_j=v^{\mathsf T}(A_0G_jA_0^{\mathsf T})^{-1}v`$. The determinant lemma and $`|\det A_0|=1`$ give $`\det G_{j+1}/\det G_j=1+s_j`$. The $`s_j`$ decrease, and $`G_{2j}=G_j+A_0^jG_j(A_0^j)^{\mathsf T}`$ has determinant at least $`2^d\det G_j`$ by concavity of the logarithmic determinant. Thus $`(1+s_j)^j\ge2^d`$. For $`j\lt d`$ one has $`\nu(1)=0`$ by linear independence.

On the real quotient by the factor of strictly contracting roots, normalize a cyclic vector $`z`$ and the restriction $`A`$ by their full Gramian, so that
```math
 \sum_{i\ge0} A^izz^{\mathsf T}(A^i)^{\mathsf T}=I,\qquad
 AA^{\mathsf T}=I-zz^{\mathsf T},\qquad |\det A|=e^{-H}.
```
In this quotient the infinite-tail reciprocal denominator is $`z^{\mathsf T}(AA^{\mathsf T})^{-1}z=e^{2H}-1`$. The finite tail gives at least as much. Combine (4) with the exact one-bit return formula, sum over $`j=m,\ldots,m+t-1`$, and apply (3) only at the ends. This proves the first estimate in (1). Since $`B(s)\gg\min(s,1)`$, its dimension term absorbs the transfer error when $`t/(m+t)\ge C_1\epsilon(h)`$. This proves (2). [Construction of the normalized contracting companion](binary-entropy-at-small-mahler-measure.md#stable-companion-and-entropy)

## A block at almost the full Mahler rate

For a native endpoint $`a`$ of the old $`m`$-block put $`Z(a)=\sqrt2\,a(A)z`$ and let $`\nu_m`$ be its law for signed digits. The tilted atom estimate gives $`\nu_m(a)/u_m(D)\le e^{-\|Z(a)\|^2/4}`$. Indeed any vector $`y`$ in the contracting space supplies the full-algebra tilt $`\langle y,Z(a)\rangle`$. The sum of its squared site coefficients is at most $`2\|y\|^2`$ by the Gramian identity. Take $`y=Z(a)/2`$.

Use the symmetric seven-site integer law $`U_s`$ at the new positions only, with $`s=e^{2H}-1`$. Its characteristic function dominates that of the fair difference pointwise and both are nonnegative. Fourier inversion on the native quotient therefore bounds the full fair return by the return with the same old block and these new digits. Put the new positions first and let $`Z_t=\sqrt2\sum_{i=0}^{t-1}A^izU_{s,i}`$ for independent copies. The old endpoint required for cancellation has contracting coordinate $`-A^{-t}Z_t`$. Applying its tilted atom bound gives
```math
 \frac{u_{m+t}(D)}{u_m(D)}
 \le\mathbb E e^{-\|A^{-t}Z_t\|^2/4}
 \le 2^{r/2}\mathbb E e^{-b_s^2\|A^{-t}Z_t\|^2/2}.                      \tag{5}
```
Here $`b_s^2=1-(113/196)s^2/20`$ lies in $`[1/2,1]`$ for small $`H`$. For the last inequality use Fourier inversion of the two Gaussian kernels. The characteristic function of $`A^{-t}Z_t`$ is nonnegative, and the Fourier density for the first kernel is bounded by $`(2b_s^2)^{r/2}`$ times the second.

Start with a standard Gaussian and iterate $`Y\mapsto AY+b_s\sqrt2\,zU_s`$. The seven-site comparison bounds its output density by $`K_s^t`$ times the standard Gaussian density, where $`\ln K_s=113H^3/2940+O(H^4)`$. At the origin the ratio of those densities is exactly $`e^{tH}\mathbb E e^{-b_s^2\|A^{-t}Z_t\|^2/2}`$, since the conditional covariance is $`A^t(A^t)^{\mathsf T}`$. Insert this in (5) and apply (3). The same calculation with the reciprocal polynomial leaves every native prefix return unchanged, by reversing the digits. Consequently $`r`$ in the second line of (1) may be replaced by the smaller of the counts of strictly contracting and strictly expanding roots. [Seven-site characteristic function and Gaussian density bound](biased-binary-differences-and-the-largest-polynomial-residue-class.md#a-sharp-coefficientwise-moment-bound-for-one-fair-layer)
