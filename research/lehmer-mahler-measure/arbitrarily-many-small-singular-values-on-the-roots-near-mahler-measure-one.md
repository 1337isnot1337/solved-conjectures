# Arbitrarily many small singular values on the roots near Mahler measure one

Suppose monic integer polynomials with nonzero constant term have Mahler measures tending to one from above. At each fixed positive threshold, the number of singular values below it in the square matrix sampling powers on the roots tends to infinity. This persists after deleting the same bounded number of arbitrarily chosen roots and frequency columns. In particular it holds on the compact conjugates of a Salem number, in arbitrarily large degree and at every coefficient height. The proof below uses the rigidity of integral coefficients under bounded-degree filtering. The following estimate also gives a rate in terms of coefficient height.

Let $`P=\sum_{j=0}^n p_j X^j`$ be the minimal polynomial of a Salem number $`\lambda`$. Write $`h=\log\lambda`$ and $`A=\max_j |p_j|`$. Form the square matrix $`V_{\zeta,j}=\zeta^j/\sqrt{n-2}`$ on the compact conjugates, with $`0\le j<n-2`$. Order its singular values increasingly. For every $`1\le d\le n-2`$ put
```math
 K=\frac18\sqrt{\frac{n}{(n+d-1)h}},\qquad
 D=\frac{(d+2)(dA)^d}{\sqrt K}.
```
Whenever $`D<1`$,
```math
                         \sigma_d(V)\le\frac{D}{1-D}.                 \tag{1}
```
In particular, if a sequence of Salem numbers tends to one with $`\log(2A)=o(\log(1/h))`$, **every fixed singular value counted from the bottom tends to zero**. If the heights $`A`$ stay bounded, take $`L=\log(1/h)`$. For each fixed $`0<\epsilon<1/4`$, at least $`\lfloor(1/4-\epsilon)L/\log L\rfloor`$ singular values are at most $`h^{\epsilon-o(1)}`$. No bounded-rank perturbation can restore a fixed positive lower sampling bound along such a sequence. This is a statement about the square matrix on the original compact roots. The rate here is explicit in the coefficient height. A qualitative argument below removes that dependence for each fixed index. [Unconditional two-direction estimate](compact-fourier-sampling-and-powered-angular-discrepancy-for-salem-numbers.md#two-small-singular-values-on-the-original-sampling-space).

## Many disjoint integer minors

For $`r\in\mathbb C^d`$ write $`R(X)=\sum_{j=0}^{d-1}r_j X^j`$, and let $`T r`$ be the coefficient vector of $`Q=P R`$ through degree $`E=n+d-1`$. The entries of $`T`$ are integers of absolute value at most $`A`$. For each $`r\ne0`$ the coefficient concentration inequality applied to $`Q`$ implies that $`T r`$ has at least $`K`$ nonzero coordinates. Indeed the ratio of the largest absolute coefficient to the sum of the absolute coefficients is at least the reciprocal of the support size. Thus deleting any strictly fewer than $`K`$ rows of $`T`$ preserves its column rank over $`\mathbb C`$. [Coefficient concentration inequality (1)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

Select $`d`$ independent rows, remove them, and repeat as long as the number already removed is less than $`K`$. This produces at least $`\lceil K/d\rceil`$ disjoint square nonsingular submatrices. For each such matrix $`U`$, integrality gives $`|\det U|\ge1`$ and its Frobenius norm is at most $`dA`$. Bounding the largest $`d-1`$ singular values by $`dA`$ gives $`\|U r\|_2\ge(dA)^{1-d}\|r\|_2`$. Summing squares on the disjoint row sets proves
```math
                \|P R\|_2\ge \sqrt{K/d}\,(dA)^{1-d}\|r\|_2.         \tag{2}
```
Polynomial norms with subscript two are Euclidean coefficient norms.

## Transfer to the original square matrix

Let $`b=d+2`$ and let $`F`$ consist of the terms of $`Q`$ of degrees less than $`b`$. Every coefficient of $`Q`$ has absolute value at most $`\sqrt d\,A\|r\|_2`$. Hence $`\|F\|_1\le b\sqrt d\,A\|r\|_2\le D\|Q\|_2`$ by (2). The polynomial $`U_R=X^{-b}(Q-F)`$ has degree at most $`n-3`$. Its norm is at least $`(1-D)\|Q\|_2`$, so $`R\mapsto U_R`$ is injective when $`D<1`$. At a compact conjugate $`\zeta`$ one has $`|U_R(\zeta)|=|F(\zeta)|\le\|F\|_1`$. Consequently the whole $`d`$-dimensional space of coefficient vectors of the $`U_R`$ satisfies
```math
             \|V U_R\|_2\le D\|Q\|_2\le\frac{D}{1-D}\|U_R\|_2 .
```
The singular-value min-max principle proves (1). For the bounded-height count, $`\log D\le -L/4+d\log(dA)+\log(d+2)+O(1)`$. The indicated $`d`$ is admissible eventually, since the effective degree bound gives $`h\gg 1/(\log(3n))^3`$. For a perturbation of rank less than $`d`$, its kernel meets the constructed space in a nonzero vector. [Degree bound (4)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md#one-angular-coefficient-at-the-degree-of-the-actual-power).

For fixed $`d`$, the converse quantifies the height cost of confining the small singular values to fewer than $`d`$ dimensions. If $`\sigma_d(V)\ge\delta>0`$, (1) forces $`D\ge\delta/(1+\delta)`$, including when $`D\ge1`$. In particular $`A\ge c_{d,\delta} h^{-1/(4d)}`$ for a positive constant depending only on $`d,\delta`$.

The same bound permits an integer multiple $`B`$ of $`P`$ of degree $`n+a`$. Use the coefficient height of $`B`$, replace $`n+d-1`$ in $`K`$ by $`n+a+d-1`$, and replace $`d+2`$ in $`D`$ by $`a+d+2`$. In the proof take $`Q=B R`$ and discard the first $`a+d+2`$ terms. The resulting sampling matrix still uses the original conjugates. In particular, a fixed amount of cyclotomic padding is allowed at any degree.

## Every fixed index tends to zero in every signature

Let $`P_i`$ be monic integer polynomials of degrees $`n_i`$ with nonzero constant term and $`0<h_i=\log M(P_i)\to0`$. Fix nonnegative $`s`$ and a positive integer $`d`$. Keep **any** $`m_i=n_i-s`$ of the roots, counting multiplicity. Use the square sampling matrix
```math
             V_{z,j}=z^j/\sqrt{m_i},\qquad 0\le j\lt m_i .
```
Then $`\sigma_d(V)\to0`$. This includes the actual compact sampling matrix with $`s=2`$ for Salem numbers and the full square matrix with $`s=0`$ in every signature. Multiplying any rows by factors of modulus at most one also preserves the conclusion. In particular, along any such sequence the number of singular values below each fixed positive threshold tends to infinity. This statement does not give a rate without information on the coefficients. One can also delete any bounded number of columns of the full matrix, at arbitrary positions, together with the same number of rows. Indeed a subspace of dimension $`d+s`$ intersects the coordinate subspace with those $`s`$ columns deleted in dimension at least $`d`$. Deleting rows only decreases the output norm before the new normalization, which costs the factor $`\sqrt{n/(n-s)}`$. The same intersection argument with the kernel of any bounded-rank matrix proves that even a perturbation of unbounded norm and bounded rank cannot restore a uniform lower sampling bound.

Here is the uniform estimate that transfers the arithmetic to the sampling matrix. For one $`P`$, set
```math
 I_d(P)=\inf_{\substack{0\ne R\in\mathbb C[X]\\ \deg R\lt d}}
                       \frac{\|PR\|_2}{M(PR)} .
```
Along the sequence $`I_d(P_i)\to\infty`$ for every fixed $`d`$. Indeed for each $`R`$ there is a polynomial $`R_o`$ of the same or smaller degree, constant coefficient one and no zeros in the open disk, such that $`|R_o|=|R|/M(R)`$ on the unit circle. Reflect the interior roots across the circle, removing powers of $`X`$, and normalize at zero. Parseval then gives $`\|PR\|_2/M(PR)=\|P R_o\|_2/M(P)`$. If the left side stayed bounded for some choices, the bounded-energy filter theorem would bound the integer coefficient length of $`D_{d-1}P_i`$ for a fixed cyclotomic multiplier $`D_{d-1}`$. The number of nonzero terms would be bounded, so their Mahler measures would have a uniform gap above one by the fixed-term bound. This also covers inputs with cyclotomic factors of arbitrary degree. [Bounded-degree filter theorem](bounded-degree-filters-of-bounded-energy-force-a-mahler-gap.md).

To bound both the loss of dimension and the sampling error when truncating, write $`Q=PR`$, $`H=\|Q\|_2`$. On the unit circle use normalized arc measure. The mean of $`\log|Q/H|`$ is $`\log(M(Q)/H)`$ and the mean of its positive part is at most one, since $`\int |Q/H|^2=1`$. At radius $`1/2`$ the Poisson kernel lies between $`1/3`$ and three. Subharmonicity, followed by Cauchy's coefficient bound, gives
```math
     \sup_{|z|=1/2}|Q(z)|/H\le e^3 (M(Q)/H)^{1/3},\qquad
     |[X^j]Q|/H \le 2^j e^3 I_d(P)^{-1/3} .
```
To see the first inequality, split off the constant $`1/3`$ from the Poisson kernel and bound the remaining integral by three times the mean of the positive part. This argument also covers zeros on the circle since the boundary logarithm is integrable.

Take $`b=d+s`$. The first $`b`$ coefficients form a polynomial $`F`$ with $`\|F\|_1\le\eta H`$, where $`\eta=e^3(2^b-1) I_d(P)^{-1/3}`$. The coefficient vector of $`U_R=X^{-b}(Q-F)`$ fits in the $`m=n-s`$ sample columns and has norm at least $`(1-\eta)H`$. For small $`h`$ the constant coefficient of $`P`$ has modulus one. The sum of the negative log radii in absolute value equals $`h`$, hence every root satisfies $`|z|\ge e^{-h}`$. At any sampled root,
```math
               |U_R(z)|=|z^{-b}F(z)|\le e^{bh}\|F\|_1 .
```
Thus $`\sigma_d(V)\le e^{bh}\eta/(1-\eta)`$ whenever $`\eta<1`$, using the same $`d`$-dimensional space and min-max argument as above. The bound tends to zero at every fixed $`d,s`$. For compact roots the factor $`e^{bh}`$ may be replaced by one.

The same subspace works simultaneously for every probability distribution on the sampled roots. Indeed the proof bounds the absolute value at each root separately, so replacing the uniform weights by any $`w_z\ge0`$ with $`\sum_z w_z=1`$ leaves the upper estimate valid for $`(\sqrt{w_z}z^j)_{z,j}`$. On the compact roots all these choices have the same Gram trace $`m`$. Consequently even optimizing the sampling weights separately at each degree cannot prevent the fixed-index collapse.

This leaves a specific spectral question for the unrestricted gap. To exclude a sequence with $`h_i\to0`$ by this theorem, it suffices to bound a single fixed-index singular value below away from zero along a subsequence of each proposed sequence. Such a lower bound for algebraic root sampling is open. The growing number of small singular values alone is compatible with an increasing matrix dimension.
