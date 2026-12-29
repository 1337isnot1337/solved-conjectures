# Sampling unions of arcs on powered conjugates

Let $`P`$ be a monic integral unit polynomial of degree $`d`$ without roots of unity, and set $`h=\log M(P)`$. Let $`m\ge1`$ be an integer and let $`\mu_m`$ place mass $`1/d`$ at the argument of $`z^m`$ for each root $`z`$ of $`P`$, with multiplicity. Use turns and normalized Haar measure. For irreducible factors $`P_i`$ of degrees $`d_i`$ and multiplicities $`a_i`$, set $`w_i=a_i d_i/d`$. If $`\alpha_i`$ is a root, define
```math
 b_i=[\mathbb Q(\alpha_i^m):\mathbb Q],\qquad
 X=\frac{mh}{d}+\sum_i w_i\frac{\log(2b_i)}{b_i}.
 \tag{1}
```
For any $`0<\delta\le1`$ and any union $`J`$ of at most $`H\ge1`$ arcs whose total length is at most $`\delta/16`$,
```math
         H X\le c\delta^2\qquad\Longrightarrow\qquad
                             \mu_m(J)\le\delta/2
 \tag{2}
```
with an absolute $`c>0`$. Both the arcs and the exponent may be chosen after seeing all the roots. Estimate (2) uses the combined length. It permits unions consisting of a growing number of individual arcs with arbitrary locations and spacings.

## Discriminant energy after Poisson smoothing

Write $`h_i=\log M(P_i)`$. For the $`b_i`$ distinct conjugates $`y`$ of $`\alpha_i^m`$, put $`v_y=y/|y|`$ and $`t_y=e^{-|\log|y||}v_y`$. Let $`\nu_i`$ be the average of the circle Poisson probability measures at $`e^{-1/(2b_i)}t_y`$. Its Fourier coefficients are averages of powers of these interior points, up to conjugation. The integral discriminant of the powered minimal polynomial gives
```math
           \sum_{k\ge1}\frac{|\widehat\nu_i(k)|^2}{k}
                \le C\left(\frac{m h_i}{d_i}
                             +\frac{\log(2b_i)}{b_i}\right).
 \tag{3}
```
In detail, expand the squared sums and sum $`\sum_{k\ge1} z^k/k`$ on the open disk. The unnormalized energy is the sum of $`-\log|1-\rho t_y\overline{t_{y'}}|`$ over ordered pairs, with $`\rho=e^{-1/b_i}`$. The diagonal contributes at most $`b_i\log(2b_i)`$. For distinct roots use
```math
 |y-y'|\le \max(1,|y|)\max(1,|y'|)|1-t_y\overline{t_{y'}}|,
 \qquad |1-z|\le \rho^{-1/2}|1-\rho z|\quad(|z|\le1).
```
Their log differences sum to the log absolute discriminant and hence to a nonnegative number. The two radial terms contribute at most $`2(b_i-1)b_i m h_i/d_i`$, since absolute logarithmic height multiplies by $`m`$ and $`\alpha_i`$ is a unit. The smoothing costs at most $`b_i/2`$. Dividing by $`b_i^2`$ gives (3). Averaging $`\nu=\sum_i w_i\nu_i`$ and using convexity of the squared norm shows that its energy is at most $`CX`$. [Radial comparison and passage to the actual powered field](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md#one-angular-coefficient-at-the-degree-of-the-actual-power).

## A test for all the intervals together

Set $`\sigma=\delta/(128H)`$. Thicken $`J`$ by $`2\sigma`$ in both directions and convolve its indicator with a nonnegative smooth probability density supported in $`[-\sigma,\sigma]`$, scaled from a fixed density. The resulting function $`f`$ takes values in $`[0,1]`$, equals one on the $`\sigma`$-neighborhood of $`J`$, and has support of measure at most $`|J|+6H\sigma<\delta/8`$. Its derivative has $`L^1`$ norm at most $`2H`$ by the variation of the indicator and supremum norm at most $`C/\sigma`$ by differentiating the density in convolution. Parseval and Cauchy–Schwarz give
```math
        \sum_{k\ge1} k|\widehat f(k)|^2
               \le C\|f\|_2\|f'\|_2
               \le C\sqrt\delta\sqrt{H/\sigma}\le CH .
```
Pairing this estimate with (3) bounds $`|\int f\,d\nu-\int f\,dm_{\mathbb T}|\le C\sqrt{HX}`$.

A Poisson measure at radius $`r`$ gives mass at most $`C(1-r)/\sigma`$ outside the arc of radius $`\sigma`$ about its argument. This follows by integrating the Poisson kernel, with the trivial bound one for $`r\le1/2`$. For the swept root $`y`$ its deficit $`1-r`$ is at most $`|\log |y||+1/(2b_i)`$. The mean of the first summand over the entire mixture is $`2mh/d`$ by the unit norm. The weighted mean of the second is bounded by $`CX`$. Therefore
```math
          \mu_m(J)\le \int f\,d\nu + C X/\sigma
                   \le \delta/8+C\sqrt{HX}+CHX/\delta.
```
This proves (2).

## Arithmetic progressions of exponents after arbitrary row deletion

Retain any set of at least $`\delta d`$ root rows. Take columns at exponents $`a,a+m,\ldots,a+Hm`$, where $`a\ge0`$ and $`a+Hm\le E`$. On these rows and columns use the matrix $`A_{z,j}=z^j/(\sqrt d\max(1,|z|)^E)`$. If $`HX\le c'\delta^2`$, the least eigenvalue satisfies
```math
            \lambda_{\min}(A^*A)
            \ \ge\ \frac{\delta}{2}
                  \exp\!\left(-\frac{C E h}{\delta d}\right)
                  (c'\delta)^{2H}.
 \tag{4}
```
To prove it take a nonzero polynomial $`Q(Z)=Z^a R(Z^m)`$ on those columns and let $`\ell(R)`$ be the sum of its coefficient magnitudes. Factor off zero roots, absorbing their monomial in $`a`$, and write $`K\le H`$ for the remaining degree. With $`\beta`$ running over its nonzero roots define the monic circle polynomial $`B(Y)=\prod_\beta(Y-\beta/|\beta|)`$. Put $`u=z/|z|`$. The inequality
```math
  |s v-\beta|\ge \frac{s+|\beta|}{2}|v-\beta/|\beta||\qquad(s>0,\ |v|=1)
```
follows on squaring. Use $`s+|\beta|\ge \min(1,s)(1+|\beta|)`$ at $`s=|z|^m`$. Multiplication, together with $`\ell(R)\le |\mathop{\mathrm{lc}}(R)|\prod_\beta(1+|\beta|)`$, gives
```math
          \frac{|Q(z)|}{\max(1,|z|)^E\ell(R)}
                    \ge e^{-E|\log|z||}\,2^{-K}|B(u^m)|.
```
For $`K\ge1`$, the set where $`2^{-K}|B(v)|\le (c_0\delta)^K`$ has at most $`2K`$ arc components and total length at most $`\delta/32`$. Indeed its boundary is defined by a trigonometric polynomial of degree $`K`$, and the measurable-set Turán–Nazarov inequality with $`\sup|B|\ge1`$ bounds its measure by $`C(2^K(c_0\delta)^K)^{1/K}`$ when the base is smaller than one. This also holds if some intermediate coefficients vanish, by weakening the exponent. Apply (2) at $`\delta/2`$ with at most $`2H`$ components. The exceptional root fraction is at most $`\delta/4`$. A monomial has no circle exceptions. At most another $`\delta/4`$ have $`|\log|z||>8h/(\delta d)`$. At least $`\delta d/2`$ retained rows consequently satisfy the displayed lower bound with $`(c_0\delta)^H`$ in its last factor. A unit coefficient vector has $`\ell(R)\ge1`$. This proves (4). [Nazarov's local estimates for exponential polynomials](https://www.mathnet.ru/eng/aa397).

For fixed $`\delta`$ and $`E\le A_0 d`$, (4) applies along $`h\to0`$ to any $`H\le h^{-B_0}`$ for any fixed $`B_0`$, whenever the indicated exponents fit. Indeed $`Hmh/d\le A_0h`$, and the [relative-norm degree bound](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md#one-angular-coefficient-at-the-degree-of-the-actual-power) gives $`\log(2b_i)/b_i=o(h^D)`$ for every fixed $`D`$, uniformly in all factors and all powers. For an irreducible input whose chosen power still has degree $`d`$, (1) allows $`H`$ up to $`c_\delta d/\log(2d)`$ in (4). A [selected Vandermonde bound](linear-dimensional-power-progressions-after-arbitrary-conjugate-erasures.md) gives an exponential lower bound on a linear fraction of the powered degree for irreducible inputs. These bounds decay with the number of columns and do not establish a Mahler gap.

## Concentration of the squared singular values

Use all the root rows first and let $`G=A^*A`$, with $`D=H+1`$ columns. Put $`L=Eh/d`$ and let $`\|\cdot\|_1`$ denote the matrix trace norm in this section. The same energy calculation gives
```math
             \frac{\|G-I\|_1}{D}
                     \le C\bigl(\sqrt{HX}+\sqrt L\bigr).
 \tag{5}
```
In particular, when $`HX,L\to0`$, the mean absolute deviation of the squared singular values from one tends to zero. This controls the fraction of values outside each fixed neighborhood of one independently of the growing matrix dimension.

To prove (5), choose an original root $`z`$ uniformly with multiplicity. Given that root, choose a random circle point $`\xi`$ from the Poisson measure at the swept point for $`y=z^m`$ in (3). Write $`u=z/|z|`$. In the resulting probability space form two operators with columns
```math
       F_j=\frac{z^{a+mj}}{\max(1,|z|)^E},\qquad B_j=u^a\xi^j,
                                  \qquad 0\le j\le H .
```
Then $`F^*F=G`$ and $`T=B^*B`$ is the Toeplitz Gram matrix of $`\nu`$. Its diagonal entries are one. In the Hilbert–Schmidt norm,
```math
    \frac{\|T-I\|_{\rm HS}^2}{D}
       \le 2\sum_{k=1}^H|\widehat\nu(k)|^2\le C H X .
```
The mean square difference between $`F_j`$ and $`u^{a+mj}`$ is at most $`2L`$, since the radial multiplier lies in $`[0,1]`$ and differs from one by at most $`E|\log|z||`$. Conditional on $`z`$, the mean square difference between $`\xi^j`$ and $`u^{mj}`$ is $`2(1-r_z^j)\le2j(1-r_z)`$ at swept radius $`r_z`$. The preceding estimate on the average radius deficit bounds this by $`CHX`$ after averaging. Thus $`\|F-B\|_{\rm HS}^2\le CD(L+HX)`$, and each operator has squared Hilbert–Schmidt norm at most $`D`$. Factoring the difference of their Gram matrices bounds its trace norm by $`(\|F\|_{\rm HS}+\|B\|_{\rm HS})\|F-B\|_{\rm HS}`$. The trace norm of $`T-I`$ is at most $`\sqrt D\|T-I\|_{\rm HS}`$. This proves (5).

For any retained set $`S`$ of at least $`\delta d`$ rows, write $`G_S`$ for the corresponding Gram matrix with the original normalization by $`d`$. Its normalized trace is at least $`\delta-4L`$, by the same radial estimate on the squared column magnitudes. Since $`0\le G_S\le G`$, its eigenvalues in decreasing order are bounded above by those of $`G`$. In particular their total excess above one is at most $`\|G-I\|_1`$. For any fixed $`0<\tau<\delta`$, writing $`f_\tau`$ for the fraction of eigenvalues of $`G_S`$ above $`\tau`$ gives
```math
  \delta-4L\ \le\ D^{-1}{\rm tr}(G_S)
     \ \le\ \tau(1-f_\tau)+f_\tau+D^{-1}\|G-I\|_1 .
```
Consequently at least $`(\delta-\tau-o(1))/(1-\tau)`$ of the squared singular values remain above $`\tau`$ when $`HX,L\to0`$, simultaneously for every retained set. The fraction above $`1+\tau`$ tends to zero. For an irreducible degree-preserving power these conclusions allow $`H=o(d/\log d)`$ at $`E=O(d)`$ and $`h\to0`$. The conclusions concern the root-sampling operator. An operator-norm estimate for the outermost spectral values is still missing.

For step one, zero shift and $`E=H=o(d/\log d)`$, (5) already concentrates the spectrum for **every** sequence of irreducible units of growing degree with bounded total logarithmic measure. Here $`b=d`$ and both $`L`$ and $`HX`$ tend to zero. If $`H\to\infty`$, $`0<\eta<1`$ is fixed and $`R`$ has rank at most $`(1-\eta)D`$, then
```math
                         \|G-R\|_{\mathrm{op}}\ge 1-o(1).
```
Indeed for each fixed $`\varepsilon>0`$ more than $`(1-\eta)D`$ eigenvalues are at least $`1-\varepsilon`$ eventually. Their span meets the kernel of $`R`$, giving the claimed bound. This obstruction to discarding spectral directions occurs on the actual [bounded-measure Salem family](every-cyclic-sampling-mean-can-diverge-on-bounded-salem-numbers.md), whose measures tend to the golden ratio. It therefore requires no hypothetical sequence tending to one. Whether the geometric period operator admits a different approximation requires an estimate for that operator itself.
