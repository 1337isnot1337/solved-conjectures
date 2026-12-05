# Fourier sampling on compact Salem conjugates and angular discrepancy after powering

Let $`S`$ be the minimal polynomial of a Salem number $`\lambda`$. Put $`h=\log\lambda`$, $`n=\deg S`$ and $`m=n-2`$. Its $`m`$ compact conjugates $`\zeta_i=e^{2\pi i x_i}`$ are distinct. The following statements hold along any hypothetical sequence with $`h\to0`$. The angular coordinates $`x_i`$ are in turns.

* The smallest singular value of the square Fourier sampling matrix on the compact conjugates is at most $`\exp(-c h^{-1/3}\log(1/h))`$ for an absolute $`c>0`$. The same exponent bounds the geometric mean of all its singular values from above.
* In each rotated mesh of $`m`$ equally spaced points, the fraction of conjugates within $`a/m`$ of a mesh point tends to $`2a`$ for every fixed $`0<a<1/2`$. The limit holds locally on any macroscopic arc, uniformly over its phase shift. It extends to piecewise choices of phase and to equicontinuous phase profiles.
* If replacing $`r`$ compact nodes restores a uniformly separated, well-conditioned sampling array and $`r`$ is bounded, then the least chord between actual nodes is smaller than $`\exp(-A m)`$ for every fixed $`A`$ eventually. This last implication applies to reference arrays beyond rotated meshes.

## An integral moment certificate from the compact sampling matrix

Put $`C(z)=\prod_{i=1}^m(z-\zeta_i)`$ and define $`V_{ij}=\zeta_i^j/\sqrt m`$, $`0\le j<m`$. The characteristic polynomial is $`S(z)=(z-\lambda)(z-\lambda^{-1})C(z)`$. For each root $`z`$ of $`S`$ assign weight $`w_z=(z-1)^2/S'(z)`$. The moments $`\sum_z w_z z^j`$ are integers for $`j\ge0`$. They are the coefficients of degree $`n-1`$ in the remainders of $`(X-1)^2X^j`$ modulo the monic integer polynomial $`S`$, by Lagrange interpolation. Every weight is nonzero. In fact

```math
 \sum_{S(z)=0}|w_z|\ \le\ 2\sum_{i=1}^m\frac1{|C'(\zeta_i)|}
 \ \le\ \frac2{\sigma_{\min}(V)} .
```

At each compact root the ratio of $`|\zeta_i-1|^2`$ to $`|(\zeta_i-\lambda)(\zeta_i-\lambda^{-1})|`$ is at most one, since the denominator equals $`|\zeta_i-1|^2+\lambda+\lambda^{-1}-2`$. Evaluate the partial fractions of $`1/C`$ at $`\lambda`$ and $`\lambda^{-1}`$. The distance from either point to a compact root is at least its distance to $`1`$. The two resulting bounds on the exterior and interior masses have factors $`\lambda/(1+\lambda)`$ and $`1/(1+\lambda)`$, respectively, multiplying the same sum over compact roots. The last row of $`V^{-1}`$ consists of the leading Lagrange coefficients $`\sqrt m/C'(\zeta_i)`$. Cauchy–Schwarz bounds the displayed sum by its Euclidean row norm.

Write $`G(h)=h^{-1/3}\log(1/h)`$. The unpadded discriminant bound gives $`\log D_S\gg G(h)`$, where $`D_S=n/|\mathop{\mathrm{disc}}S|^{1/n}`$. For these particular weights one also has directly $`\sum_z |w_z|\ge D_S`$. Indeed, the product of their absolute values is $`|S(1)|^2/|\mathop{\mathrm{disc}}S|`$ and $`S(1)`$ is a nonzero integer. This proves the first singular-value estimate. The polynomial theorem of Marzo and Seip gives a uniform lower sampling bound for any fixed perturbation fraction strictly below $`1/4`$ of a rotated regular mesh, excluding such an array. [Discriminant estimate and Salem power stability](matveev-bound-along-the-salem-axis.md#the-discriminant-bound-in-the-geometric-inequality). [Marzo and Seip, Theorem 1.1](https://arxiv.org/abs/0712.3478).

## The determinant and the cost of changing a few rows

Let $`\Delta_C=|\mathop{\mathrm{disc}}C|`$. Reciprocity of $`C`$ gives

```math
 |\mathop{\mathrm{disc}}S|
 = \Delta_C(\lambda-\lambda^{-1})^2\lambda^{-2m}C(\lambda)^4,
 \qquad
 |\det V|^2=\frac{\Delta_C}{m^m}.
```

For $`|\zeta|=1`$, the identity $`|\lambda-\zeta|^2=\lambda|1-\zeta|^2+(\lambda-1)^2`$ gives $`C(\lambda)\ge\lambda^{m/2}C(1)`$. Also $`C(1)=|S(1)|/(2\cosh h-2)`$. The factor multiplying $`\Delta_C`$ in the first identity is therefore at least $`(2\sinh h)^2/(2\cosh h-2)^4`$, of order $`h^{-6}`$. For small $`h`$ it exceeds one. It follows that

```math
 -\frac1m\log|\det V|\ \ge
 \frac{n}{2m}\log D_S-\frac{n\log n-m\log m}{2m}
 \ \gg\ G(h).
```

Here $`m\to\infty`$ by finiteness of monic integer polynomials of bounded degree and bounded Mahler measure. The subtracted term is $`O(\log m/m)`$. This bound controls the geometric mean even if several sampling directions become nearly singular.

Suppose changing $`1\le r\le m`$ rows restores a sampling matrix with smallest singular value at least $`b>0`$. Its unchanged rows form a submatrix with all $`m-r`$ singular values at least $`b`$, by interlacing of their row Gram matrices. Adding back the actual rows preserves these lower bounds on the largest $`m-r`$ singular values. Consequently

```math
 \log\frac1{\sigma_{\min}(V)}
 \ \ge\ \frac{-\log|\det V|+(m-r)\log b}{r}.
```

There is also a geometric bound on the actual nodes. Assume the unchanged nodes have mutual separation at least $`b_0/m`$ in chord distance and put $`s=\min(1,\min_{i\ne j}|\zeta_i-\zeta_j|)`$. Then

```math
 -\log|\det V|\ \le
 O_{b,b_0}\big(m(r+1)\big)+\frac{r(r+1)}2\log(1/s).
```

To see this, compare the two Vandermonde products. For each actual changed node the closest unchanged node contributes a chord at least $`s`$, if there is any unchanged node. In increasing order the remaining chords are at least $`c k/m`$ for $`k=1,2,\ldots`$ and some $`c=c(b_0)>0`$. An arc of chord radius $`u`$ centered at the changed node has length at most a constant times $`u`$, so at most $`1+O(mu/b_0)`$ unchanged nodes lie in it. Taking $`0<c\le1`$, the product of those remaining chord bounds is at least $`e^{-O_{b_0}(m)}`$ because $`\sum_{k=1}^m\log(m/k)\le m`$. There are at most $`r(r-1)/2`$ additional chords between two changed nodes, each at least $`s`$. All replaced factors of the reference product are at most two, and its normalized determinant is at least $`b^m`$. Combining these estimates proves the bound, including the case with no unchanged rows. In particular, with uniform reference constants and $`r=o(G(h))`$,

```math
 \log(1/s)\ \gg\ \frac{mG(h)}{r(r+1)} .
```

## A finite-row repair forces a large degree for a quotient of two compact conjugates

There is an arithmetic obstruction to concentrating the sampling defect on a bounded number of nodes. Suppose the same uniform separation and lower singular-value bounds hold after replacing $`r\ge1`$ rows. Take any nearest pair of actual compact roots, put $`\beta=\zeta_i/\zeta_j`$, and write $`D=[\mathbb Q(\beta):\mathbb Q]`$. Along a sequence with $`h\to0`$ and $`r=o(G(h))`$, the preceding geometric estimate implies
```math
 D\gg_{b,b_0}
 \frac{n^{3/2} G(h)}{r(r+1)\sqrt{h\log n}} .
```
In particular, if every quotient of distinct compact roots has degree $`O(n^{3/2}/\sqrt{\log n})`$, the number of rows required to restore such an array must tend to infinity. This applies if, for every ordered pair of distinct compact roots, the orbit of the second root under the Galois stabilizer of the first has cardinality $`O(\sqrt{n/\log n})`$. Indeed the orbit of the ordered pair has size at most $`n`$ times that cardinality and maps onto the conjugates of its quotient. Without a restriction on these degrees, the issue is open.

Here is an explicit separation estimate. For any $`K\ge1`$ and a unit-circle conjugate $`\beta`$ of a nontorsion algebraic unit of degree $`D`$,
```math
 \log\frac1{|1-\beta|}
 \le \log K+\frac{K+2}{3}\log M(\beta)
 + (D-1)\left(\frac12\log(1+1/K)+\frac{\log(K+1)}K\right).
```
Give $`1\le j\le K`$ weights $`p_j=2(1-j/(K+1))/K`$ of total one and mean $`(K+2)/3`$. Nonnegativity of the Fejér kernel gives $`\mathop{\mathrm{Re}}\sum_j p_j z^{j\ell}\ge-1/K`$ on the circle for every integer $`\ell\ge1`$. The harmonic minimum principle extends this to the disk. For $`|w|\le1`$ and $`\rho=K/(K+1)`$ one has $`|1-w|\le\rho^{-1/2}|1-\rho w|`$. Expanding the latter logarithm on applying this bound to $`w=z^j`$ yields
```math
 \sum_jp_j\log|1-z^j|
 \le-\tfrac12\log\rho+\frac1K\sum_{\ell\ge1}\frac{\rho^\ell}{\ell}
 =\tfrac12\log(1+1/K)+K^{-1}\log(K+1).
```
Every norm of $`1-\beta^j`$ is a nonzero integer. At the distinguished conjugate use $`|1-\beta^j|\le j|1-\beta|`$. At every other embedding use the disk estimate, inverting the conjugate if its modulus exceeds one and adding back $`j`$ times its positive logarithmic radius. The weighted sum of the nonnegative logarithms of the absolute norms gives the asserted separation.

The same order of separation follows from the classical distance-to-one estimates of Mignotte, Waldschmidt and Dubickas. For Weil height $`H_\beta\to0`$ Dubickas gives $`\log |1-\beta|^{-1}\le(\pi/4+o(1))D\sqrt{H_\beta\log(1/H_\beta)}`$. The deduction here combines this distance estimate with the upper bound on the closest chord forced by a sampling repair. [Dubickas, *On algebraic numbers close to 1*, equation (3)](https://doi.org/10.1017/S0004972700032408).

For the chosen Salem quotient, its logarithmic Weil height is at most $`2h/n`$, so $`\log M(\beta)\le2Dh/n`$. It is nontorsion since all powers of the Salem number preserve degree. Take $`K=\lceil\sqrt{(n/h)\log(n/h)}\rceil`$. This gives
```math
 \log(1/s)\ll\log(n/h)+D\sqrt{h\log(n/h)/n}.
```
Here $`G(h)\ll\log n`$ by Matveev's bound and the nonzero integer discriminant, so $`\log(n/h)\sim\log n`$. For $`r=o(G(h))`$ the preceding lower bound for $`\log(1/s)`$ dominates $`\log n`$. Combining the two inequalities proves the degree bound. In particular an inverse pair alone, whose quotient has degree at most $`n`$, cannot supply the nearest chord in a bounded-row repair.

The degree condition on all pair quotients is automatically unavailable in the large-degree bounded-measure Salem case. The inverse-pair representatives are multiplicatively independent modulo torsion. For two roots from different inverse pairs, the ordinary alternating permutations supported in a block give at least $`\binom b2`$ distinct quotients when the pairs lie in the same block, and at least $`b^2`$ when they are in different blocks. Distinct unordered supports give distinct quotients by independence. The block size satisfies $`b\gg_B n/(\log(3n))^{212}`$ at bounded measure. Thus the preceding conditional estimate helps to exclude an inverse pair as the closest pair, while the large noninverse quotient degrees are already forced by Galois theory. [Alternating block theorem](independent-alternating-actions-on-all-blocks.md). [Independence of Salem coordinates](fixed-points-in-short-windows-and-the-sharp-salem-threshold.md#exactly-how-many-offsets-a-salem-automorphism-needs).

## Two small singular values on the original sampling space

There is an unconditional rank-two conclusion. Order the singular values of $`V`$ increasingly. Along every hypothetical Salem sequence $`h\to0`$ its **second** singular value obeys
```math
 \log(1/\sigma_2(V))\ \ge
       \ (2^{1/3}/6-o(1))\,h^{-1/3}\log(1/h).
```
In particular no additive matrix correction of rank one can restore a uniformly positive least singular value, even if the correction changes every row. The statement applies to the compact Fourier sampling matrix of each input.

To prove it, write $`m=2s`$ and choose the $`s`$ compact representatives $`e^{i\theta_i}`$ with $`0<\theta_i<\pi`$. Center the exponents $`0,\ldots,2s-1`$ at $`s-1/2`$ by multiplying the rows by phases. Take the unitary sums and differences of the two columns at each frequency $`\pm(j+1/2)`$ and of the two rows at each angle $`\pm\theta_i`$. Up to unit column factors the resulting matrix is block diagonal. Its square blocks of order $`s`$ have entries
```math
 \sqrt{2/s}\cos((j+1/2)\theta_i),\qquad
 \sqrt{2/s}\sin((j+1/2)\theta_i)
                  \quad(0\le j\lt s).
```
Divide each cosine by $`\cos(\theta_i/2)`$ and each sine by $`\sin(\theta_i/2)`$. In either case the remaining column is a monic polynomial of degree $`j`$ in $`2\cos\theta_i`$: the zeroth column is one, the first columns are $`2\cos\theta_i\mp1`$, and the recurrence is $`p_{j+2}=2\cos\theta_i\,p_{j+1}-p_j`$. Their Vandermonde determinants therefore coincide. If $`D_c,D_s`$ are the absolute block determinants, this gives
```math
 D_cD_s=|\det V|,\qquad D_c/D_s=\sqrt{|C(-1)|/|C(1)|}.
```
Each endpoint value is at most $`4^s`$. Since $`S(1)S(-1)`$ is a nonzero integer with each factor integral and the two real roots are $`e^{\pm h}`$, both $`|C(1)|`$ and $`|C(-1)|`$ are bounded below by an absolute positive constant when $`h\le1`$. Hence $`|\log D_c-\log D_s|=O(s)`$. The determinant estimate above and Matveev's inverted bound give $`-\log|\det V|/(2s)\ge(2^{1/3}/6-o(1))G(h)`$. Each block inherits this geometric-mean bound for its singular values, up to an additive $`O(1)`$ in the negative logarithm. Each has a least singular value at most its geometric mean. The two corresponding right singular vectors are orthogonal in the original space after the unitary transformations. Their span has a nonzero vector in the kernel of any rank-one correction; on a unit vector in that intersection the corrected matrix is as small as claimed. [Matveev's bound and its constant](frobenius-and-cyclotomic-padding-in-an-integral-moment-certificate.md#counting-the-primes-in-the-torsion-orders).

## The angular law on grids and on arcs

For every positive integer $`k`$, the powers of all $`n`$ conjugates of $`\lambda`$ are distinct. The unique conjugate of largest modulus is the only one above $`\lambda^k`$ under powering. Thus $`[\mathbb Q(\lambda):\mathbb Q(\lambda^k)]=1`$ by separability. The absolute logarithmic Weil height of $`\lambda^k`$ equals $`kh/n`$. If $`k=k(h)`$ satisfies $`kh/n\to0`$, Bilu's theorem implies that the compact arguments $`kx_i`$ equidistribute modulo one. The varying degrees tend to infinity and the two discarded real conjugates have total mass $`2/n`$. Arc discrepancies then tend to zero, uniformly over arcs, by partitioning the circle into finitely many equal intervals before taking the limit. [Bilu, *Limit distribution of small points on algebraic tori*](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf).

Taking $`k=m`$ proves the mesh fraction in the statement. More precisely, the pairs $`(x_i,mx_i)`$ equidistribute on the two-torus. For any nonzero integer Fourier mode $`(a,b)`$, the corresponding average uses frequency $`a+bm`$. Its absolute value is eventually positive, and the height of that power of $`\lambda`$ tends to zero. The preceding argument gives decay of the Fourier average, using complex conjugation for a negative frequency. Weyl's criterion proves the claim. For every arc $`J`$, every phase $`\phi`$ and each fixed $`0<\theta<1/2`$ this gives

```math
 \frac1m\#\{i:x_i\in J,\ \|mx_i-\phi\|_{\mathbb R/\mathbb Z}\le\theta\}
       = 2\theta |J|+o(1).
```

The error is uniform in the arc and phase, by rectangular grid approximation. Summing over a bounded number of disjoint arcs allows the phase to change separately on each. If a family of phases $`\phi(x)`$ is equicontinuous, approximate it uniformly on finitely many arcs by constants, apply the estimate at widths $`\theta\pm\varepsilon`$, then let $`\varepsilon`$ decrease to zero. In particular, on any hypothetical sequence with $`h\to0`$, at least $`(1-2\theta-o(1))m`$ compact conjugates miss a regular mesh's windows of radius $`\theta/m`$, even with a bounded number of phase changes.

An unknown common step can also be tested at a finer tolerance. Suppose at least a fixed positive fraction of the compact arguments lie within $`\varepsilon_m=o(1/m)`$ of points in one arithmetic progression $`a+j\beta`$ modulo one, with $`0\le j\le Bm`$ for fixed $`B`$. Choose positive integers $`L\to\infty`$ so slowly that $`Lh\to0`$ and $`Lm\varepsilon_m\to0`$. Dirichlet approximation gives $`1\le k\le Lm`$ with $`\|k\beta\|\le1/(Lm)`$. All selected powered angles now lie within $`B/L+Lm\varepsilon_m=o(1)`$ of $`ka`$, contradicting their uniform arc discrepancy. Consequently a fixed number of such progressions cannot cover a positive fraction.

## An effective discrepancy estimate from the discriminant

Let $`C_k`$ be the monic polynomial of the compact powers $`\zeta_i^k`$, and let $`\widehat\mu_k(j)=m^{-1}\sum_i\zeta_i^{kj}`$. The full polynomial of $`\lambda^k`$ has nonzero integral discriminant. Its two real roots have distance at most $`e^{kh}`$. Their distances to a compact root are at most $`2e^{kh}`$ and two, respectively. Removing their factors gives

```math
 -\log|\mathop{\mathrm{disc}} C_k|\le 2(m+1)kh+m\log 16.
```

Take $`\rho=1-1/m`$. Expanding $`-\log|1-\rho z|`$ on the circle and summing over ordered pairs of nodes gives

```math
 m^2\sum_{j\ge1}\frac{\rho^j}{j}|\widehat\mu_k(j)|^2
 \ \le\ m\log m-\log|\mathop{\mathrm{disc}} C_k|
                  -\tfrac12 m(m-1)\log\rho .
```

The diagonal contributes $`m\log m`$. For two distinct nodes use $`|1-\rho z|\ge\sqrt\rho\,|1-z|`$. Since $`\rho^m\ge1/4`$ for $`m\ge2`$, this bounds $`\sum_{j=1}^m|\widehat\mu_k(j)|^2/j`$ by an absolute constant times $`\epsilon=(kh+\log m)/m`$. The Erdős–Turán discrepancy inequality followed by Cauchy–Schwarz now gives a bound $`O(H^{-1}+\sqrt{\epsilon\log(eH)})`$ for the supremum over arcs of the absolute difference between empirical mass and length, for $`1\le H\le m`$. Taking $`H`$ comparable to $`1/\sqrt\epsilon`$ gives

```math
 \sup_J\left|\frac1m\#\{i:kx_i\in J\bmod 1\}-|J|\right|
    \ll\sqrt{\epsilon\log(e/\epsilon)}
    \qquad(0<\epsilon\le 1/2).
```

Thus the one-dimensional mesh fraction and the power estimates admit direct quantitative proofs, including when the frequency increases with the degree. A lower bound for the smallest singular value that decays only polynomially in $`1/h`$ would imply the Salem gap. Such a bound remains open.
