# Uniform sets with fewer progressions than every fixed power

## Statement

Fix $`k\ge4`$ and a nonempty finite family $`\mathcal A`$ of increasing integer $`k`$-tuples. Write $`G_N=\mathbb Z/N\mathbb Z`$, $`s=k-2`$ and

```math
\Lambda_a(A)=\frac1{N^2}\sum_{n,d\in G_N}
\prod_{i=1}^k 1_A(n+a_i d).
```

There exists $`c_{\mathcal A}>0`$ such that for each sufficiently small fixed $`\alpha>0`$ there are sets $`A_N\subseteq G_N`$ with

```math
\begin{aligned}
|A_N|&=\lceil\alpha N\rceil,\qquad
\|1_{A_N}-\alpha\|_{U^s}=o_{N\to\infty}(1),
\\ \limsup_{N\to\infty}\max_{a\in\mathcal A}\Lambda_a(A_N)
&\le \alpha^{c_{\mathcal A}\log\log(1/\alpha)}.
\end{aligned}
```

The Gowers norm uses normalized averages. The progression count includes every step, even zero. One sequence works for the entire fixed family.

The [coloring theorem](proof.md) and [Deng–Tidor–Zhao, Theorems 1.7, 1.15 and 1.22](https://doi.org/10.1017/S0305004125000106) already yield the qualitative conclusions in their formulation. We give the quantitative transfer here. We use their two-dimensional torus construction and two ingredients from the [earlier sixth-power proof](https://github.com/1337isnot1337/solved-conjectures/blob/b27fb6165c636f0c21f315427c28b21d3e76e2fc/research/deng-tidor-zhao-symmetric-progressions/proof.md) in this project. We replace its field norm by the new coloring and a finite assignment of interval heights.

## 1. A coloring on the circle

Represent $`\mathbb T=\mathbb R/\mathbb Z`$ by $`[0,1)`$, write $`\{x\}`$ for fractional part and $`\|x\|_{\mathbb T}`$ for distance to an integer. Let $`H`$ be the maximum span of a tuple, $`L`$ the least common multiple of all positive within-tuple differences, and $`B=4H`$. For each tuple fix nonzero integers

```math
\lambda_i=\frac{D}{\prod_{j\ne i}(a_i-a_j)}
```

with $`D`$ a positive common multiple of the absolute values of the denominator products. They annihilate every polynomial in $`a_i`$ of degree at most $`s`$ upon weighted summation, by interpolation. Every nonempty proper prefix has nonzero sum of weights. This is the [separation property, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/b27fb6165c636f0c21f315427c28b21d3e76e2fc/research/deng-tidor-zhao-symmetric-progressions/proof.md#1-weights-and-a-separation-property). Indeed, up to the factor $`D`$, the sum through $`t`$ is the divided difference at the first $`t`$ nodes of $`\prod_{j>t}(z-a_j)^{-1}`$. Its derivative of order $`t-1`$ has constant nonzero sign there, so the divided difference is nonzero.

For a large integer $`M`$ take the coloring $`\chi`$ of $`[0,M-1]`$ from the theorem with parameter $`H`$. Give $`x\in\mathbb T`$ the label

```math
F(x)=\left(b(x),b(Mx),\chi(\lfloor M\{Lx\}\rfloor)\right),
\qquad b(x)=\lfloor LB\{x\}\rfloor .
```

Its number $`R`$ of labels satisfies $`\log R=O_{\mathcal A}(\log M/\log\log M)`$.

**Claim.** Suppose $`x_i=x+a_i t`$ on the circle and for every label the sum of $`\lambda_i`$ over the indices carrying that label is zero. Then

```math
\|(a_2-a_1)Lt\|_{\mathbb T}\lt 1/M .
\tag{1}
```

Here and below the weights are those of the tuple under consideration.

For clarity we recall the lifting argument of [Section 2 of the earlier proof](https://github.com/1337isnot1337/solved-conjectures/blob/b27fb6165c636f0c21f315427c28b21d3e76e2fc/research/deng-tidor-zhao-symmetric-progressions/proof.md#2-keeping-the-digits-affine). At either scale $`u=1,M`$, the weight sum in every bin $`b(ux_i)`$ vanishes. There are two indices in a common bin, since no individual weight is zero. If their node difference is $`q`$ then $`\|qut\|_{\mathbb T}\lt1/(LB)`$, so $`\|Lut\|_{\mathbb T}\lt1/B`$ as $`q\mid L`$. Using the shortest signed lift of this step, the points $`Lux_i`$ lift to a monotone affine sequence in the nodes with total span less than $`1/4`$. If the integer part changes, the two groups on opposite sides of that cut have fractional parts in opposite halves of the circle. Each half is determined by the bin since $`B`$ is even. This would give a nonempty proper prefix of weight zero. Thus $`\{Lux_i\}`$ is affine over the reals in $`a_i`$ at both scales.

It follows by subtraction that the integers

```math
z_i=M\{Lx_i\}-\{MLx_i\}=\lfloor M\{Lx_i\}\rfloor
```

are affine in the nodes. If nonconstant, these are terms of a progression of nonzero integer step at indices in $`[0,H]`$. Indeed divide all $`a_i-a_1`$ by their positive greatest common divisor and multiply the slope by it. The new slope is integral by Bézout's identity. The coloring theorem gives at least $`k-1`$ distinct colors on the $`z_i`$. There is a singleton, which cannot have weight zero even after refining the color to $`F`$. Thus the $`z_i`$ are constant and the $`\{Lx_i\}`$ occupy one interval of length $`1/M`$. This proves (1).

## 2. Encoding the labels

Let $`W=\max_{a\in\mathcal A}\sum_i|\lambda_i|`$ and $`J=1+|\mathcal A|R^k`$. Assign an integer $`h(f)\in[0,J-1]`$ to each label $`f`$ such that, for every tuple and every ordered string of labels $`f_1,\ldots,f_k`$,

```math
\sum_i\lambda_i h(f_i)=0
\quad\Longrightarrow\quad
\sum_{i:\,f_i=f}\lambda_i=0\quad\text{for every } f .
\tag{2}
```

Choose the integers independently and uniformly. If one coefficient after grouping is nonzero, fix all other integers. The probability of the equality is at most $`1/J`$. There are fewer than $`J`$ tests, giving (2).

Put $`T=\log(1/\alpha)`$ and $`M=\lfloor\exp(\eta T\log T)\rfloor`$ for a sufficiently small fixed $`\eta>0`$ depending on the family. Since $`\log J\le O_{\mathcal A}(1)+k\log R`$ and $`\log\log M\sim\log T`$, we can take $`J\le e^{T/2}`$ for large $`T`$. Put $`D_0=2WJ`$ and

```math
I_x=[h(F(x))/D_0,\ h(F(x))/D_0+\alpha).
```

These intervals are inside $`[0,1)`$ and $`D_0 W\alpha\lt1`$ for small $`\alpha`$. If $`y_i\in I_{x_i}`$ satisfy $`\sum_i\lambda_i y_i=0`$ on the circle then the integer $`\sum_i\lambda_i h(F(x_i))`$ has distance less than one from a multiple of $`D_0`$. Its absolute value is at most $`W(J-1)\lt D_0`$. It is zero. By (2) the hypothesis of (1) holds.

## 3. Passing to finite cyclic groups

Use the preliminary sets

```math
A'_N=\{n\in G_N:\ \{n^s/N\}\in I_{n/N}\}.
```

These are well defined since changing an integer representative leaves both coordinates unchanged on the circle. If all $`n+a_i d`$ belong to the set, take $`x_i=(n+a_i d)/N`$ and $`y_i=(n+a_i d)^s/N`$ modulo one. The vertical relation holds by interpolation. By (1),

```math
\|(a_2-a_1)Ld/N\|_{\mathbb T}\lt1/M.
```

The fraction of such steps is at most $`2/M+O_{\mathcal A}(1/N)`$, by the equally spaced image of multiplication by a fixed nonzero integer on $`G_N`$. This bounds $`\Lambda_a(A'_N)`$ for every tuple, irrespective of the starting point.

The region $`y\in I_x`$ is a finite union of rectangles with constant vertical slice length $`\alpha`$. The [cube equidistribution argument, Section 5](https://github.com/1337isnot1337/solved-conjectures/blob/b27fb6165c636f0c21f315427c28b21d3e76e2fc/research/deng-tidor-zhao-symmetric-progressions/proof.md#5-equidistribution-and-uniformity), applies unchanged. In brief, for uniform $`n,h_1,\ldots,h_s\in G_N`$ the joint vector

```math
\left(\frac nN,\frac{h_1}N,\ldots,\frac{h_s}N,
\left(\frac{(n+\omega\cdot h)^s}{N}\right)_{\omega\in\{0,1\}^s}\right)
\pmod 1
```

converges in distribution to Haar measure on the full torus. A nontrivial character yields a nonconstant integer polynomial in the numerator. Indeed, in a linear combination of the degree-$`s`$ forms, comparing coefficients of $`n^{s-|S|}\prod_{j\in S}h_j`$ for subsets $`S`$ in descending size forces each coefficient of the combination to vanish if the forms cancel. Since $`s\ge2`$, the linear terms are separate. The exponential average of any fixed nonconstant such polynomial divided by $`N`$ tends to zero. For degree one this is orthogonality. Otherwise average over a fixed number $`Q`$ of translates along a variable present in the highest part, then apply Cauchy–Schwarz. The squared mean is bounded by $`1/Q+o(1)`$ by induction on degree applied to the nonconstant differences of distinct translates. Let $`Q`$ grow after $`N`$.

The rectangle boundaries have Haar measure zero. Conditional on the limiting horizontal coordinates, the vertical coordinates are independent uniform points. This gives density $`\alpha+o(1)`$ and a vanishing centered cube average, so $`\|1_{A'_N}-\alpha\|_{U^s}=o(1)`$. Altering $`o(N)`$ points to obtain $`\lceil\alpha N\rceil`$ points preserves both limits and changes each pattern density by $`o(1)`$, since every individual vertex in the averages is uniform. Finally $`2/M\le\alpha^{(\eta/2)\log\log(1/\alpha)}`$ for all sufficiently small $`\alpha`$. This proves the statement.

## Consequences and quantifiers

For $`k=4`$ and $`a=(0,1,2,3)`$ the centered $`U^2`$ fourth power bounds the sum of the fourth powers of the nonzero Fourier coefficients normalized by $`N`$. Thus the sets meet [Ruzsa’s uniformity requirement, Problem 3.2 in Croot and Lev](https://ecroot.math.gatech.edu/E2S-01-11.pdf). For each fixed power choose the density sufficiently small that the displayed upper bound is strictly less than that power of the density. Discarding finitely many orders gives the requested coefficient one. In particular, taking densities tending to zero and sufficiently large orders at each density makes the ratio to the hundredth power tend to zero while all nonconstant normalized Fourier coefficients tend uniformly to zero. This answers [Green’s Problem 13](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9) negatively.

In the notation of [Deng, Tidor and Zhao](https://arxiv.org/pdf/2307.06914v2), this proves Conjectures 1.4, 1.12 and 1.18. Each upper bound on the limit superior bounds the corresponding guaranteed density from above, by applying the guarantee with arbitrarily small fixed error and then taking $`N`$ large. The previously open cases in the extension to general patterns were the even symmetric ones. Their Theorem 1.20 already covers odd or nonsymmetric patterns individually. We claim no new individual resolution in those cases.
