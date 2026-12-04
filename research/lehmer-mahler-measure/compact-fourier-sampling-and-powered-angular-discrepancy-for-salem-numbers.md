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
