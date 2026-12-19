# How every root multiplicity affects the entropy of a binary word

Let $`P`$ be a nonconstant monic integer polynomial of degree $`d`$ with constant term $`\pm1`$. Write $`k(z)`$ for the multiplicity of each complex root and $`K=\sum_z k(z)^2`$, summed over the distinct roots. Let $`E_n(P)`$ be minus the log collision probability of the fair binary word on the first $`n`$ powers in $`\mathbb Z[T]/P`$, with $`E_0=0`$. There is an absolute $`c\gt0`$ for which

```math
\begin{gathered}
 E_{t+1}(P)-E_t(P)\ge c\,\frac{K}{K+t}\quad(t\ge0),
\\ E_{m+n}(P)-E_m(P)\ge cK\ln\!\left(1+\frac{n}{K+m}\right)
 \quad(m,n\ge0).
\end{gathered}                                                        \tag{1}
```

The estimate applies at the original sites for all root spacings, periods and coefficient sizes.

## Retaining each round of a repeated zero

For a complex polynomial $`f`$ of degree at most $`t`$, with $`t\ge1`$, use its Euclidean coefficient norm, equivalently its Hardy norm on the unit circle. Suppose $`f`$ vanishes at distinct nonzero points $`z`$ in the closed unit disk with specified multiplicities $`k(z)`$. Then

```math
 |f(0)|^2\le\|f\|^2\exp\!\left[-\frac1t\sum_z l_z(l_z+1)\right],
 \qquad l_z=\lfloor k(z)/2\rfloor.                                    \tag{2}
```

Define $`(\mathcal T f)(Z)=f(e^{1/t}Z)-(e^{1/t}Z/t)f'(e^{1/t}Z)`$. It leaves the constant unchanged, preserves the degree cap and contracts the norm, since coefficient $`i`$ is multiplied by $`(1-i/t)e^{i/t}\in[0,1]`$. A zero of order $`m\ge1`$ at $`z`$ moves to $`e^{-1/t}z`$ with order at least $`m-1`$. At each round $`j=1,\ldots,\max l_z`$, first apply $`\mathcal T`$. For each $`z`$ with $`k(z)\ge2j`$, the new polynomial has a zero at $`a=e^{-j/t}z`$ of order at least $`k(z)-2(j-1)-1\ge1`$. Divide out one Blaschke factor $`(Z-a)/(1-\bar a Z)`$. The result is a polynomial of degree at most $`t`$, its norm on the unit circle is unchanged and the modulus of its constant term increases by a factor $`|a|^{-1}\ge e^{j/t}`$. The designated zeros remain distinct, and the new factor $`1-\bar a Z`$ cannot remove a designated zero. This proves the induction on remaining orders. At the end the norm is at most the initial norm and at least the modulus of the final constant. Multiplying the gains gives (2), which also holds if $`f(0)=0`$.


## Prediction on either orientation of the same physical word

For $`t\ge d`$ let $`V`$ be the real row space of the remainder map on sites $`0,\ldots,t`$ in $`\mathbb R[T]/P`$. Let $`\lambda`$ be the squared length of the orthogonal projection of the first coordinate unit vector onto $`V`$. Then $`1-\lambda`$ is the maximum of $`|f(0)|^2/\|f\|^2`$ over nonzero real polynomials of degree at most $`t`$ divisible by $`P`$. By (2) it is at most $`\exp[-\sum_{|z|\le1}l_z(l_z+1)/t]`$. The optimal reciprocal denominator in the one-bit tilted-atom estimate is $`s_t=\lambda/(1-\lambda)`$, since the vector in $`V`$ with first component one and least squared norm has squared norm $`1/\lambda`$. The first component is nonzero on some vector of $`V`$, and the powers at sites $`1,\ldots,t`$ span the real algebra because $`T`$ is a unit. Thus $`0\lt\lambda\lt1`$.

The same estimate applies to the monic reciprocal $`P^*`$. Reversing each finite word exchanges divisibility by $`P`$ and by $`P^*`$, so their entropies coincide at every width. Since $`l_z(l_z+1)\ge(k(z)^2-1)/4`$, one of the two orientations, fixed once for $`P`$, has $`\ln(1+s_t)\ge(K-v)/(8t)`$ for every $`t\ge d`$, where $`v`$ is the number of distinct roots. Circle roots count in both orientations.

The dimension gives $`\ln(1+s_t)\ge d\ln2/t`$ in that same orientation. Let $`A`$ represent multiplication by $`T`$ in the power basis, $`u`$ represent one, and $`G_t=\sum_{i=0}^{t-1}A^i uu^\top(A^i)^\top`$. It is positive definite for $`t\ge d`$. The variational formula gives $`s_t=u^\top(AG_tA^\top)^{-1}u`$, nonincreasing in $`t`$. The determinant lemma and $`|\det A|=1`$ give $`\det G_{t+1}/\det G_t=1+s_t`$. Concavity of log determinant on $`G_{2t}=G_t+A^tG_t(A^t)^\top`$ gives $`\det G_{2t}\ge2^d\det G_t`$. Multiplying the $`t`$ nonincreasing ratios proves the dimension estimate. Since $`v\le d`$, the chosen orientation satisfies

```math
 \ln(1+s_t)\ge\frac{K}{(8+1/\ln2)t}\ge\frac K{10t},
 \qquad t\ge d.                                                       \tag{3}
```

For independent fair signed differences on sites $`1,\ldots,t`$ let $`\nu`$ be their endpoint law. The unit $`T`$ gives $`\nu(0)=\exp(-E_t)`$, and adding site zero gives $`\exp(-E_{t+1})=[\nu(0)+\nu(1)]/2`$. For a real functional $`y`$ with $`y(1)=1`$ and a parameter $`u'\gt0`$, the tilted-atom estimate gives $`\nu(1)/\nu(0)\le e^{-u'}\prod_{i=1}^t\cosh(u'y(T^i))`$. Apply $`\cosh x\le\exp(x^2/2)`$, minimize in $`u'`$ and optimize $`y`$ to obtain $`\nu(1)/\nu(0)\le\exp(-s_t/2)`$. The one-bit increment is therefore at least $`\ln[2/(1+\exp(-(\exp(K/(10t))-1)/2))]`$ for $`t\ge d`$. This is at least an absolute multiple of $`\min(1,K/t)`$. For $`t\lt d`$ the word through $`t+1`$ sites is injective and the increment is $`\ln2`$. Summing $`cK/(K+t)`$ and bounding the sum below by its integral gives (1). [One bit after an arbitrary prefix, (4)](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#one-bit-after-an-arbitrary-prefix)

In particular, if $`E=E_n(P)`$ and $`E/n`$ is sufficiently small, then $`K\ll E/\ln(2+n/E)`$. Indeed $`K\ge n`$ would give $`E\gg n`$. Otherwise (1) first gives $`K\ll E`$ and then $`\ln(1+n/K)\gg\ln(2+n/E)`$. For an original slow prime mark with full native plateau polynomial $`D`$, the comparison for every subset of sites bounds $`E_J(x)`$ between $`E_J(D)-C\deg(D)\varepsilon(h)`$ and $`E_J(D)`$. Applying the lower comparison at the larger endpoint and the upper one at the smaller endpoint transfers the contiguous-block inequality in (1) to the prime observation with that single additive error for $`m+n`$ at most the original width. Here $`K`$ is computed from the full characteristic-zero $`D`$. Squarefree polynomials can still have growing degree, and the existence of a uniform positive entropy rate remains open. [The all-mask comparison at a slow prime](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial)
