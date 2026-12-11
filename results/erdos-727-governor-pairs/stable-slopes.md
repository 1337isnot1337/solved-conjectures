# Mixed moments at distinct prime slopes

Here is an averaged substitute for the smoothness hypothesis in the [carry transfer](dilation-transfer.md). The slopes vary. This does not prove a joint Dickman law for four specified shifts.

## Statement

Let $`F:\mathbb N\to\{0,1\}`$ be stable, meaning $`F(dm)=F(m)`$ off a set of natural density zero for each fixed positive integer $`d`$. Assume it is uniformly distributed in short intervals with density $`\sigma`$ in the sense of [Tao and Teräväinen, Definition 1.7](https://arxiv.org/abs/1904.05096). In particular for each fixed positive integer $`d`$,

```math
\lim_{H\to\infty}\limsup_{X\to\infty}
\frac1X\sum_{m\le X}
\left|\frac1H\sum_{j=1}^H F(m+dj)-\sigma\right|=0. \tag{1}
```

For each residue of $`m`$ use that definition on intervals of length $`dH`$ in the same residue class. Endpoints cost $`O_d(1/H)`$.

Use normalized logarithmic averages on $`Y\lt m\le X`$ with $`X/Y\to\infty`$, $`Y\ge1`$. Fix any subsequence along which the joint process of rational affine evaluations of $`F`$ and all finite residues of $`m`$ converges in distribution. Such further subsequences always exist by compactness. Write $`\mathbb E`$ for this limiting expectation.

**Theorem.** Fix $`r\ge1`$ and nonzero integer shifts $`j_1,\ldots,j_r`$. There is a set $`\mathcal G`$ of primes with

```math
\sum_{p\le B,\ p\notin\mathcal G}\frac1p
=o\left(\sum_{p\le B}\frac1p\right)
```

such that, for distinct $`p_1,\ldots,p_r\in\mathcal G`$,

```math
\mathbb E\prod_{i=1}^r (F(p_i m+j_i)-\sigma)
\longrightarrow 0
\quad\text{as}\quad \min_i p_i\to\infty. \tag{2}
```

There is no separation condition on their ratios. The good set can depend on the limiting process. A finite list of such requirements can be imposed together by intersection. It is essential here to have **one** shift per prime.

## The probability system

Use the compact metrizable space with a profinite integer coordinate and binary coordinates indexed by $`(a,b)\in\mathbb Q_{>0}\times\mathbb Q`$. At the integer $`m`$ the latter have values $`F(am+b)`$, taken as zero for arguments outside the positive integers. Substitution of $`m+1`$ and $`dm`$ defines maps $`T,D_d`$ on the space. For example $`D_d`$ multiplies the profinite integer by $`d`$ and reads coordinate $`(ad,b)`$ at $`(a,b)`$. Let $`E_d`$ denote divisibility by $`d`$ of the profinite coordinate.

In the limit measure $`\mu`$, $`T`$ is invertible and measure preserving. The map $`D_d`$ is an isomorphism from $`(X_0,\mu,T)`$ to $`(E_d,d\mu|_{E_d},T^d)`$, where $`X_0`$ denotes the process space. Indeed $`D_d T=T^dD_d`$, and the inverse on $`E_d`$ divides the profinite coordinate by $`d`$ and replaces $`a`$ by $`a/d`$ on the evaluation coordinates. The measure identity follows by substituting $`m=dt`$ in the logarithmic average over multiples and comparing the endpoints, of total logarithmic cost $`O_d(1)`$ before normalization. All fixed shifts also cost $`O_d(1)`$. A bounded sequence with vanishing ordinary mean absolute value has vanishing logarithmic mean absolute value on these windows by partial summation.

Write $`f=F-\sigma`$ using coordinate $`(1,0)`$. Then $`f\circ D_d=f`$ almost everywhere. By (1) and partial summation, the mean ergodic projection of $`f`$ for $`T^d`$ is zero for all $`d`$. In detail, an upper bound on the limsup of the ordinary mean of the absolute value in (1) also bounds its limiting logarithmic mean on our windows. Thus on almost every ergodic component the rational Kronecker projection of $`f`$ is zero.

Every ergodic component $`C`$ of $`T`$, outside a common null set, gives each residue modulo $`d`$ mass $`1/d`$ by invariance. The restriction to residue zero is ergodic under $`T^d`$, since its $`d`$ translates partition the space and a nontrivial invariant set there would give one for $`T`$. Hence $`D_d`$ sends $`C`$ isomorphically to the residue-zero part of another component $`\phi_d C`$. The map $`\phi_d`$ on components preserves their distribution by uniqueness of ergodic decomposition. We write $`\mu_C`$ for component probabilities and $`\tau`$ for their law. All these assertions can be imposed at once for countably many $`d`$.

## Averaging the shifts

For fixed $`A`$ and fixed integer shifts $`b_i`$ put $`G=A\mathbf{1}_{E_A}`$. Then

```math
\int G(x)\prod_i f(T^{b_i}x)\,d\mu(x)
=\lim_{B\to\infty}
\frac{\sum_{\ell\le B,\ \ell\ \mathrm{prime}} \ell^{-1}
  \int G(x)\prod_i f(T^{\ell b_i}x)\,d\mu(x)}
 {\sum_{\ell\le B,\ \ell\ \mathrm{prime}}\ell^{-1}}. \tag{3}
```

We give the entropy argument to clarify the residue weight and the order of limits. It follows the method of [Tao and Teräväinen, Section 3](https://arxiv.org/abs/1708.02610) and their [weak stability correspondence, Section 2](https://arxiv.org/abs/1904.05096). For $`\ell\nmid A`$, inserting $`\ell\mathbf{1}_{E_\ell}`$ in the integral on the right gives the left side exactly by $`D_\ell`$. We show that the weighted effect of subtracting one from this inserted factor averages to zero.

For $`P=2^a`$ consider $`P\le\ell<2P`$. Record a block $`U_a`$ of the finite alphabet process $`(f,G)`$ on $`[-MP,MP)`$, with fixed integer $`M>2\max_i|b_i|+2`$. Let $`V_a`$ be the residues for the primes of this block, and $`V_{\lt a}`$ all earlier prime residues. These residue coordinates have independent uniform laws by the Chinese remainder theorem. Put

```math
I_a=I(U_a;V_a\mid V_{\lt a}).
```

The conditional entropy $`H(U_{a+1}\mid V_{\lt a+1})`$ is at most twice $`H(U_a\mid V_{\lt a})-I_a`$ with the subtraction made **before** doubling. Indeed the two halves are translates of the old block, and translations permute the conditioning residues. Dividing by $`2^{a+1}`$ and telescoping gives $`\sum_a I_a/2^a<\infty`$.

By stationarity one may replace each integral error by the expectation of the average over $`1\le h\le P`$ of

```math
(\ell\mathbf{1}_{\ell\mid x+h}-1)G(T^h x)
\prod_i f(T^{h+\ell b_i}x).
```

For fixed block data this average is a function of the single residue modulo $`\ell`$ and has absolute value at most $`3A`$. Under a comparison law keeping $`(U_a,V_{\lt a})`$ unchanged and making $`V_a`$ independent uniform, these variables are conditionally independent and centered. The logarithm of the exponential moment at real $`t`$ of their sum with weights $`1/\ell`$ is at most $`O_A(t^2/(Pa))`$ by the bounded-variable exponential moment bound and the prime counting upper bound. The relative entropy of the actual law from the comparison law is $`I_a`$. By the entropy inequality $`t\mathbb E Z\le I_a+\log\mathbb E_{\mathrm{comp}}\exp(tZ)`$ for the weighted sum $`Z`$ (Jensen applied with the likelihood ratio), optimizing in $`t`$ bounds the absolute block error by $`O_A(\sqrt{I_a/(Pa)})`$. Cauchy–Schwarz sums this to $`O_A(\sqrt{\log(2+\log B)})`$, negligible relative to the prime reciprocal sum. A partial last block satisfies the same bound. This proves (3).

By [Tao and Teräväinen, Proposition 2.6](https://arxiv.org/abs/1904.05096), the right side of (3) equals the iterated limit of the same correlations with $`\ell`$ replaced by $`n`$ averaged logarithmically up to $`N`$ subject to $`(n,W)=1`$, first $`N\to\infty`$ and then $`w\to\infty`$, where $`W=\prod_{p\le w}p`$. To match that proposition, translate all coefficients, including zero for $`G`$, by the same integer to make them positive and insert constant functions at missing positions. Invariance of the integral permits this translation separately for each averaging index.

## Characteristic factors and powers

We record details because the passage to a residue class changes the transformation. Write $`U^k(T)`$ for the usual Host–Kra seminorms, starting with the $`L^2`$ norm of the invariant projection at $`k=1`$. We use the recursion

```math
\|u\|_{U^{k+1}(T)}^{2^{k+1}}
=\lim_{H\to\infty}\frac1H\sum_{h=1}^H
\|(T^hu)\bar u\|_{U^k(T)}^{2^k}.
```

For an ergodic system and $`d\ge1`$, the null spaces of $`U^k(T)`$ and $`U^k(T^d)`$ agree for $`k\ge2`$. For one direction, express the cube integral as iterated averages in the $`k`$ increments, splitting each increment into residue classes modulo $`d`$. Each term is a mixed cube integral for $`T^d`$ with translates of $`u`$ at the vertices, bounded in modulus by $`\|u\|_{U^k(T^d)}^{2^k}`$ by cube Cauchy–Schwarz. For the reverse bound at $`k=2`$, the $`T^d`$-invariant subspace has an orthonormal basis of at most $`d`$ unit eigenfunctions $`\psi`$ for $`T`$. For each,

```math
\lim_{H\to\infty}\frac1H\sum_{h=1}^H
 |\langle T^{dh}u,u\psi\rangle|^2
\le d\sum_\alpha |\widehat u(\alpha)|^2
                      |\widehat{u\psi}(\alpha)|^2
\le d\|u\|_{U^2(T)}^4.
```

The first inequality drops the multiples restriction in a nonnegative sum and uses the spectral theorem. Hats denote coefficients against normalized eigenfunctions. Multiplication by $`\psi`$ permutes their frequencies, giving the second inequality by Cauchy–Schwarz. Sum over $`\psi`$ and use the recursion, dropping the multiples restriction at each higher step. This gives the reverse bound with constants depending on $`k,d`$. In particular, on each ergodic component here, projection to $`Z_s`$ restricts on $`E_d`$ to the corresponding projection for $`T^d`$, for $`s\ge1`$. The latter seminorms split over the finite residue partition, as is immediate from the recursion.

For distinct nonzero coefficients $`b_i`$, in the coprime averages following (3) one may replace every $`f`$ by its projection $`h`$ to $`Z_r`$ on the ergodic components, where $`r`$ is the number of moving terms. Indeed fix $`W`$ and one admissible residue. The moving functions have fixed initial shifts and distinct nonzero speeds $`W b_i`$. An ordinary average of their product with one input perpendicular to $`Z_r`$ tends to zero in $`L^2`$ on each component. For clarity, its limiting upper norm is bounded by a constant depending on the speeds times the $`U^{r+1}`$ seminorm of that input when all inputs are bounded by one. For one term use the mean ergodic theorem and the finite eigenbasis just used. For the induction average over $`H`$ fixed translates of the index before squaring the norm. In each mixed inner product translate away a speed other than the chosen one. This leaves a bounded fixed weight and $`r-1`$ moving functions with speeds the corresponding differences and inputs $`(T^{a u}g)\overline{T^{a v}g}`$ for their original speed $`a`$ and $`1\le u,v\le H`$. Apply the preceding bound at order $`r-1`$, use the power mean inequality, then the seminorm recursion, majorizing the difference weights by $`1/H`$ and dropping the restriction to multiples of the target speed. The diagonal costs $`O(1/H)`$. This proves the bound. Partial summation, a telescoping expansion, and integration over components give the stated replacement. In particular a fixed bounded weight such as $`G`$ causes no problem.

By conjugating the projection on the zero residue class with $`D_d`$, stability of $`f`$ now gives the exact identity

```math
h\circ D_d=h
```

almost everywhere for each fixed $`d`$. Also $`P h=0`$ componentwise for the rational projection $`P`$.

## Transfer to roots on one component

For distinct large primes $`p_i`$ put $`A=\prod_i p_i`$ and $`b_i=A j_i/p_i`$. These are distinct by $`p_i>\max_u |j_u|`$. The left side of (2) is the left side of (3), by $`D_A`$ and stability under each $`D_{A/p_i}`$. After (3), passage to the coprime averages and the characteristic replacement, substitute $`D_A x`$ again. The resulting expression is the iterated coprime average of

```math
\int \prod_i h(T^{j_i n}D_{p_i}x)\,d\mu(x), \tag{4}
```

since $`T^{b_i n}D_A=D_{A/p_i}T^{j_i n}D_{p_i}`$. The fixed integer $`A`$ no longer weights the integral.

We need control of the approximation on residue zero, which can be very small. For a component $`C`$ and prime $`p`$, let $`e_p(C)`$ be the infimum of

```math
\int |h-g|^2\,d\mu_C
 +p\int_{E_p}|h-g|^2\,d\mu_C \tag{5}
```

over functions $`g`$ bounded by one whose orbit factor (generated by all their integer translates) is ergodic under $`T^p`$. On an ergodic component this condition is equivalent to independence of that factor from the residue modulo $`p`$. Indeed a nonconstant $`T^p`$-invariant function on the factor gives a nonconstant residue eigenfunction there. Conversely, a nonzero projection of any nonconstant residue character onto the factor puts that character in the factor, by simplicity of the eigenspace. In particular the distribution of a whole orbit in such a factor is unchanged by conditioning on $`E_p`$.

For almost every fixed $`C`$,

```math
\frac1{R_B}\sum_{p\le B}\frac{e_p(C)}p\longrightarrow0,\qquad
R_B=\sum_{p\le B}\frac1p . \tag{6}
```

In fact approximate $`h`$ on this component in $`L^2`$ by a single bounded conditional expectation $`g`$ on a finite-dimensional nilsystem factor. This uses the structure theorem as stated in [the roots lemma](prime-roots.md). That factor has finite rational spectrum, so $`g`$ is admissible for all sufficiently large primes. For the fixed error $`u=|h-g|^2`$, the weighted average of the second term in (5) is

```math
\int u\,\frac{\sum_{p\le B}\mathbf{1}_{E_p}}{R_B}\,d\mu_C
\longrightarrow \int u\,d\mu_C
```

by the second moment for independent residues. The finitely many exceptional primes have negligible weight, and the approximation can be arbitrarily accurate. This proves (6).

The quantities here can be taken measurable in the completed component measure. We give the details below. Integrate (6), use $`e_p\le2`$ and the invariance of $`\tau`$ under $`\phi_p`$. It follows that

```math
a_p=\int e_p(\phi_p C)\,d\tau(C)
```

tends to zero along a set $`\mathcal G`$ as in the theorem. To see the extraction, choose increasing cutoffs $`B_j`$ so that for all $`B\ge B_j`$ the weighted mean of $`a_p`$ is at most $`j^{-2}`$. Retain primes of $`[B_j,B_{j+1})`$ with $`a_p\le1/j`$. Up to any $`B`$ in this block all discarded primes beyond the initial cutoff have $`a_p>1/j`$, and Markov's inequality applies.

Take any sequence of tuples in $`\mathcal G`$ as in (2). Pass to a subsequence for which the integrals $`a_{p_i}`$ are summable over all tuples and indices. Then for almost every fixed $`C`$, each $`e_{p_i}(\phi_{p_i} C)`$ tends to zero. Work on this fixed component. For each $`i`$ choose approximations $`g_i`$ on $`C_i=\phi_{p_i}C`$ with both errors in (5) tending to zero. No measurable choice of these approximations is needed.

In the averages of (4) on $`C`$, replacing $`h`$ by $`g_i`$ in position $`i`$ costs at most

```math
\frac{p_i}{p_i-1}\int |h-g_i|\,d\mu_{C_i}
```

in the iterated upper limit. Indeed $`D_{p_i}x`$ has the conditional distribution on residue zero there. Once $`w\ge p_i`$ the allowed $`j_i n`$ range uniformly over nonzero residues in the limiting average for fixed $`W`$, since $`p_i\nmid j_i`$. The bound follows by averaging their conditional errors.

Pull back the orbit factor of $`g_i`$ by $`D_{p_i}`$ to a factor $`\mathcal A_i`$ of $`C`$. The pullback preserves its measure by the residue independence above, and intertwines $`T^{p_i}`$ on that factor upstairs with $`T`$ on the pulled-back factor. Transporting the **single** step upstairs therefore defines an invertible transformation $`R_i`$ of $`\mathcal A_i`$ with $`R_i^{p_i}=T|_{\mathcal A_i}`$. The individual inputs $`g_i\circ D_{p_i}`$ converge in $`L^2(C)`$ to $`h|_C`$ by the second term of (5) and $`h\circ D_{p_i}=h`$. The translated inputs in (4) are exactly $`R_i^{j_i n}(g_i\circ D_{p_i})`$ after replacement.

The [roots lemma](prime-roots.md) now applies on this one fixed component, with $`s=r`$. Each rational projection tends to zero in $`L^2(C)`$. Hence the iterated upper absolute average of (4) on $`C`$ tends to zero along the subsequence. Boundedness and reverse Fatou applied successively to the two averaging limits allow integration over $`C`$. Dominated convergence then gives zero along this subsequence for the original correlations. Every sequence has such a further subsequence, proving (2).

## Measurability detail

One can work on the compact process space above, with components viewed as Borel probability measures. Code functions of modulus at most one by sequences from a countable dense family of continuous unit-disk-valued functions, Cauchy in component $`L^2`$. These codes include every bounded input needed here. The Cauchy condition and distances between coded functions are Borel in the component and the codes. The same holds for integrals of products of their translates, and for the fixed-order seminorms by the iterated average formula.

Here is one way to obtain the measurable representative of $`h`$. On each component the condition $`\|f-g\|_{U^{r+1}}=0`$ defines the bounded functions with the same $`Z_r`$ projection as $`f`$. The minimum $`L^2`$ norm over these codes is $`\|h\|_2`$. For each continuous test from the countable family, consider also the infimum with the extra constraint that the code be within a fixed closed ball of rational radius around that test. Each infimum is universally measurable, since its strict sublevel sets are projections of Borel sets, hence analytic. We use the classical universal measurability of analytic sets, for example [Kechris, *Classical Descriptive Set Theory*, Theorem 21.10](https://doi.org/10.1007/978-1-4612-4190-4). By orthogonality the constrained infimum equals the minimum exactly when the ball contains $`h`$. This determines measurable approximations to $`h`$ by choosing the first such test for radii $`2^{-j}`$. The summable error gives a jointly measurable limit almost everywhere after completion, for which a Borel version can be used.

Finally, independence of the orbit factor of a code from the finite residue is a countable family of integral identities, using polynomials with rational complex coefficients in finitely many translates and their conjugates. Thus the same analytic projection argument applies to strict sublevel sets of (5), giving the measurability used in (6).
