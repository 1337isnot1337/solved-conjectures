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

We give the quantitative transfer from the [coloring theorem](proof.md). The qualitative implications are due to [Deng, Tidor and Zhao, Theorems 1.7, 1.15 and 1.22](https://doi.org/10.1017/S0305004125000106). We use their idea of a vertical interval over each point of the circle and the interpolation weights from our [earlier sixth-power construction](../proof.md). Two choices of cut at each scale let us dispense with the prefix-sum lemma. Averaging a polynomial coefficient makes it possible to prove uniformity for arbitrary choices of the interval centers.

The [Lean proof](../../../lean/Conjectures/RuzsaUniform.lean) supplies [the coloring](../../../lean/Conjectures/RuzsaUniformColoringStatement.lean) to [`density_of_coloring`](../../../lean/Conjectures/RuzsaUniformDensity.lean), proving `Conjectures.Ruzsa.uniformProgressions`. Its conclusion [`Realizes`](../../../lean/Conjectures/RuzsaUniformDensityTransfer.lean) uses order $`N=n+1`$ and the normalized cube average, the $`2^s`$-th power of the displayed norm. It also gives the stated bound simultaneously for all patterns at all sufficiently large orders.

## 1. Two cuts at two scales

Translate each tuple so its first entry is zero. This just translates the starting point for each fixed step. Let $`H`$ be three plus the maximum translated entry, $`L=H!`$ and $`B=4HL`$. Write $`\{x\}`$ for fractional part. For a sufficiently large integer $`M`$, apply the coloring on $`[1,M+1]`$ and translate it to a coloring $`\chi`$ of $`[0,M]`$ with $`K`$ colors. In any nonconstant affine copy of a tuple inside this interval, at least one term has a color appearing exactly once. Otherwise at least two distinct pairs repeat, which the coloring excludes. This is [`separates_of_coloring`](../../../lean/Conjectures/RuzsaUniformDensityColor.lean).

Label a real number $`x`$ by the two bins $`b(x),b(Mx)`$, where $`b(x)=\lfloor B\{x\}\rfloor`$, and the four colors

```math
\chi(z_{e,f}(x)),\qquad
z_{e,f}(x)=\left\lfloor M\{Lx+e\}+f\right\rfloor,\qquad
e,f\in\{0,1/2\}.
```

The digits are in $`[0,M]`$ and the labels are periodic modulo one. Denote the label by $`F(x)`$. Allowing one spare value per bin gives a label space of size $`R=(B+1)^2K^4`$.

**Claim.** If no label occurs just once on $`x+a_i t`$, then for some integer $`p`$,

```math
M|Lt-p|\lt 1.
```

Take a repeated label and let $`q`$ be the positive difference of its indices in the pattern, meaning the difference of the corresponding integers $`a_i`$. At either scale $`u=1,M`$, equality of bins gives an integer within $`1/B`$ of $`qut`$. Multiplying by $`L/q`$ gives integers $`p,r`$ with

```math
H|Lt-p|\lt 1/4,\qquad H|LMt-r|\lt 1/4.
```

Choose $`e`$ so that $`\{Lx+e\}`$ lies in $`[1/4,3/4]`$. Then $`\{L(x+a_i t)+e\}`$ equals $`\{Lx+e\}+a_i(Lt-p)`$ for every index. Choose $`f`$ so that $`\{M\{Lx+e\}+f\}`$ lies in the same middle half. Now the fractional parts at this second scale vary by $`a_i(LMt-r)`$. Subtraction gives

```math
z_{e,f}(x+a_i t)=z_{e,f}(x)+a_i(r-Mp).
```

If the integer step were nonzero, a singleton color in this chart would give a singleton full label. Thus $`r=Mp`$, proving the claim. See [`affine_digits`](../../../lean/Conjectures/RuzsaUniformDensityCharts.lean) and [`smallStep`](../../../lean/Conjectures/RuzsaUniformDensityLabels.lean).

## 2. Weights, heights and the choice of scale

For each tuple use nonzero integer weights

```math
c_i=\prod_{j\ne i}(a_i-a_j),\qquad \lambda_i=\prod_{j\ne i}c_j .
```

Lagrange interpolation at the distinct nodes gives $`\sum_i\lambda_i(n+a_i d)^s=0`$. Indeed, divide by $`\prod_j c_j`$ to get the coefficient of degree $`k-1`$ in a polynomial of degree at most $`k-2`$. See [`interpolationWeights`](../../../lean/Conjectures/RuzsaUniformDensityWeights.lean).

Let $`W=1+\max_a\sum_i|\lambda_i|`$, $`U=1+|\mathcal A|(B+1)^{2k}`$ and $`J=UK^{4k}`$. Assign to each label an integer height in $`[0,J-1]`$ so that for every tuple and every string of labels,

```math
\sum_i\lambda_i h(f_i)=0
\quad\Longrightarrow\quad
\sum_{i:\,f_i=f}\lambda_i=0\quad\text{for every }f .
```

There are $`|\mathcal A|R^k\lt J`$ tests. For a test with a nonzero grouped coefficient, fix such a label. Once the other heights are given, at most one value of this height can make the sum zero. Thus each test excludes at most $`1/J`$ of all assignments. This is the counting argument in [`chooseHeights`](../../../lean/Conjectures/RuzsaHeights.lean).

Take $`D=2WJ`$. We need $`DW\alpha\lt1`$ and a bound on the fraction of permitted steps. Write $`T=\log(1/\alpha)`$, let $`C>0`$ be the coloring constant for $`H`$, and take

```math
\eta=\frac1{4C(4k+1)},\qquad X=\eta T\log T,\qquad M=\lceil\exp X\rceil .
```

For large $`T`$, we have $`T\le X\le\log(M+1)\le2X`$. Hence $`\log K\le2C\eta T`$ and $`K^{4k}\le e^{T/2}`$. Consequently $`DW\alpha\le 2W^2Ue^{-T/2}\lt1`$ and

```math
(L+1)\frac2M\lt e^{-X/2}=\alpha^{(\eta/2)\log\log(1/\alpha)}.
```

These inequalities are [`densityBudget`](../../../lean/Conjectures/RuzsaUniformDensityBudget.lean). From now on fix such an $`\alpha`$.

## 3. Counting progressions in the preliminary sets

For any $`b\in G_N`$ take the set of $`n\in G_N`$ satisfying

```math
\left\|\frac{bn^s}{N}-c(n)\right\|_{\mathbb R/\mathbb Z}\lt\frac{\alpha}{2},
\qquad c(n)=\frac{h(F(n/N))}{D}+\frac{\alpha}{2}.
```

Here the double bars mean distance to the nearest integer. Take a copy of a pattern in this set. For each term choose a real lift $`y_i`$ of $`b(n+a_i d)^s/N`$ in the open interval of length $`\alpha`$ starting at $`h_i/D`$, where $`h_i=h(F((n+a_i d)/N))`$. Interpolation makes $`\sum_i\lambda_i y_i`$ an integer. Hence $`\sum_i\lambda_i h_i`$ is an integer at distance less than $`DW\alpha\lt1`$ from a multiple of $`D`$. Its absolute value is less than $`D`$, so it is zero. Every grouped coefficient vanishes, and no label is a singleton. By Section 1 the step satisfies $`M|Ld/N-p|\lt1`$ for some integer $`p`$. See [`patternStep`](../../../lean/Conjectures/RuzsaUniformDensityPatterns.lean).

For $`0\le d\lt N`$, this forces $`0\le p\le L`$. The pair $`(p,Ld-pN)`$ determines $`d`$, and the second entry lies between $`-\lceil N/M\rceil`$ and $`\lceil N/M\rceil`$. Allowing every starting point gives the bound $`(L+1)(2/M+3/N)`$ on every pattern density. This [count](../../../lean/Conjectures/RuzsaUniformDensityCount.lean) includes zero steps and requires no coprimality.

## 4. Simultaneous density and uniformity

Here $`c:G_N\to\mathbb R/\mathbb Z`$ can be arbitrary, even varying with $`N`$. Take two independent random cubes with independent uniform origins and steps,

```math
v_{j,\omega}=n_j+\sum_{i=1}^s\omega_i h_{j,i},
\qquad j\in\{0,1\},\quad\omega\in\{0,1\}^s .
```

Choose one independent uniform $`b\in G_N`$ for both cubes. We show that the joint vector with entries $`bv_{j,\omega}^s/N-c(v_{j,\omega})`$ converges in law to Haar measure on the full torus.

For a fixed nonzero integer frequency vector $`w`$, averaging the character over $`b`$ gives zero unless

```math
\sum_{j,\omega}w_{j,\omega}v_{j,\omega}^s=0\pmod N .
```

The center factors have modulus one. We prove that the exceptional probability tends to zero. Fix a vertex with nonzero weight. For each coordinate $`i`$, a translation by $`q`$ can add $`q`$ to exactly the vertices in its cube with the same bit at $`i`$. For a one bit increase the step by $`q`$. For a zero bit increase the origin by $`q`$ and decrease the step by $`q`$.

For any congruence test, if every two distinct fixed translates in a direction have vanishing collision probability, the zero probability tends to zero. Indeed among $`Q`$ translates the number of zeros is at most one plus the number of ordered collisions of distinct translates. Take expectations, divide by $`Q`$, let $`N`$ grow and then let $`Q`$ grow. See [`rare_of_differences`](../../../lean/Conjectures/RuzsaUniformDensityRare.lean).

Apply this argument successively in the $`s`$ directions above. Each collision tests the difference of two translates. Unselected vertices cancel and the common integer polynomial at the selected vertices changes from $`P(z)`$ to $`P(z+q)-P(z+q')`$. For distinct fixed shifts its degree decreases by exactly one, since the new leading coefficient is the old one times the old degree times $`q-q'`$. After all directions only the chosen vertex survives and its contribution is a fixed nonzero integer. This cannot vanish modulo any sufficiently large $`N`$. This proves [`rareCube`](../../../lean/Conjectures/RuzsaUniformDensityCube.lean) and thus [character convergence](../../../lean/Conjectures/RuzsaUniformDensityFourier.lean).

Uniform density of trigonometric polynomials on the torus gives [weak convergence](../../../lean/Conjectures/RuzsaUniformDensityWeyl.lean). The interval about zero of radius $`\alpha/2`$ has Haar measure $`\alpha`$ and null boundary. The probability that any fixed subset of coordinates lies in this interval therefore tends to $`\alpha`$ raised to the number of selected coordinates. Expanding products shows that every nonempty product of distinct centered indicators has expectation tending to zero. See [`centeredMoments`](../../../lean/Conjectures/RuzsaUniformDensityMoments.lean).

Given $`b`$, the cubes are independent. Taking one origin from each cube gives the mean square over $`b`$ of the density error. Taking every vertex gives the mean square of the centered cube average. Both tend to zero, so choose one coefficient at each order for which the sum of the squares is at most its mean. This gives density $`\alpha+o(1)`$ and centered $`U^s`$ norm tending to zero by [`sampleUniform`](../../../lean/Conjectures/RuzsaUniformDensitySample.lean).

Finally add or remove points to reach $`\lceil\alpha N\rceil`$. The changed fraction tends to zero. For products of factors of absolute value at most one, the change is bounded by the sum of the individual changes. Every vertex is uniform, so each cube average changes by at most $`2^s`$ times the changed fraction and each pattern density by at most $`k`$ times that fraction. These [bounds](../../../lean/Conjectures/RuzsaUniformDensityAdjust.lean) preserve uniformity and the strict slack from Section 2 gives the required simultaneous upper bound with $`c_{\mathcal A}=\eta/2`$.

## Consequences and quantifiers

Take $`k=4`$ and $`a=(0,1,2,3)`$. For real $`f=1_A-\alpha`$ define

```math
\widehat f(r)=\mathbb E_x f(x)\exp(2\pi i xr/N),\qquad
R(d)=\mathbb E_x f(x+d)f(x).
```

Changing variables from $`(x,d)`$ to $`(x,x+d)`$ gives $`\widehat R(r)=|\widehat f(r)|^2`$. Character orthogonality gives Parseval for $`R`$, and centering leaves the nonzero frequencies unchanged. Therefore

```math
\sum_{r\ne0}|\widehat{1_A}(r)|^4
\le \sum_r|\widehat R(r)|^2
=\mathbb E_d R(d)^2=\|f\|_{U^2}^4.
```

For the last equality expand the square using two independent starting points, written as $`x`$ and $`x+h`$. This is [`fourth_moment`](../../../lean/Conjectures/RuzsaUniformDensityFourTerm.lean). Thus the entire sum tends to zero as required in [Ruzsa’s Problem 3.2 in Croot and Lev](https://ecroot.math.gatech.edu/E2S-01-11.pdf).

For each fixed real $`b`$ choose the density sufficiently small that $`c_{\mathcal A}\log\log(1/\alpha)>b`$. Then for all sufficiently large orders the four-term density is strictly less than $`\alpha^b`$. This is [`Conjectures.Ruzsa.ruzsa`](../../../lean/Conjectures/RuzsaUniform.lean). In particular, taking densities tending to zero and sufficiently large orders at each density makes the ratio to the hundredth power tend to zero while all nonconstant normalized Fourier coefficients tend uniformly to zero. This answers [Green’s Problem 13](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9) negatively.

In the notation of [Deng, Tidor and Zhao](https://arxiv.org/pdf/2307.06914v2), this proves Conjectures 1.4, 1.12 and 1.18. Each upper bound on the limit superior bounds the corresponding guaranteed density from above, by applying the guarantee with arbitrarily small fixed error and then taking $`N`$ large. The previously open cases in the extension to general patterns were the even symmetric ones. Their Theorem 1.20 already covers odd or nonsymmetric patterns individually. We claim no new individual resolution in those cases.
