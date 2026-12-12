# When one slow residue class remains slow at all prime-power lifts

Let $`p`$ be prime and $`2\le r\le p`$. At a fixed $`x\bmod p`$ evaluate the same fair binary word $`W(T)=\sum_{i=0}^{N-1}B_iT^i`$ at all lifts $`y\bmod p^r`$. Let $`Y(y)`$ be its support size and $`E(y)=-\ln\Pr(W(y)=W'(y))`$ its collision cost, with $`W'`$ an independent copy. Write $`Y_*`$ and $`E_*`$ for the support size and collision cost of the **joint** observation on the entire residue class. Two distinct second digits determine this observation when $`r=2`$. The discriminant of a marked algebraic unit gives a separate way to control every lift starting from the original residue.

## How many cheap lifts suffice?

For any $`r`$ lifts $`y_j=a+pz_j`$ of an integer representative $`a`$ of $`x`$, with the $`z_j`$ distinct modulo $`p`$, one has

```math
 Y_*\le\prod_{j=1}^rY(y_j),\qquad
 \max_j E(y_j)\le E_*\le\coth(1/2)\sum_{j=1}^rE(y_j).                  \tag{1}
```

In particular all but at most $`r-1`$ second-digit classes have **every** lift of collision cost at least $`\tanh(1/2)E_*/r`$. For fixed $`r`$, if $`r`$ different second digits each admit a lift of cost $`o(N)`$, all $`p^{r-1}`$ lifts have cost $`o(N)`$. There is no order or degree assumption. Indeed $`W(a+pZ)\bmod p^r`$ is represented by a polynomial of degree below $`r`$. The Vandermonde matrix at the $`z_j`$ has unit determinant modulo $`p^r`$, so the selected observations and the full observation have exactly the same fibers.

The collision inequality holds for any number of lists on the same fair bits with values in finite abelian groups. For one list let $`\theta_i`$ be the character angles at a uniform dual variable and set $`s_i=(1-\cos\theta_i)/2`$. Its collision probability is $`u=\mathbb E\prod_i(1-s_i)`$. The softened product $`Z=\mathbb E\exp(-\sum_i s_i)`$ satisfies

```math
                         u\le Z\le u^{\tanh(1/2)}.                       \tag{2}
```

For the upper bound use $`e^{-s}\le e^{-1}+(1-e^{-1})(1-s)`$ on the unit interval. The mean of the product of these chords is the probability of equal outputs of two fair words whose corresponding bits have correlation $`e^{-1}`$, independently across sites. On each endpoint fiber of mass $`b`$, noise hypercontractivity bounds its contribution by $`b^{2/(1+e^{-1})}`$. Interpolating between $`\sum b=1`$ and $`\sum b^2=u`$ gives (2). [Cube noise and endpoint fibers](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md#visits-to-the-antipode-under-the-collision-law)

For the joint list the character angle at a site is the sum of the separate angles. Tilt each dual law by its softened product divided by $`Z_j`$, independently across lists. Each one-site expectation of $`e^{i\theta_i}`$ under that tilt is real in $`[0,1]`$. Indeed $`e^{-s_i}=e^{-1/2}\exp(\cos\theta_i/2)`$ has nonnegative Fourier coefficients, and so does the product over all sites. By independence and $`1-\prod b_j\le\sum(1-b_j)`$ on $`[0,1]`$, the mean joint potential under the product tilt is at most the sum of the separate means. The relative entropies of the tilted laws add. Jensen's inequality $`\ln\mathbb E_\mu e^{-V}\ge-\mathbb E_\nu V-D(\nu\Vert\mu)`$ thus gives $`Z_{\mathrm{joint}}\ge\prod Z_j`$, with equality in the individual variational formulas. Apply (2) to the joint and the separate lists to obtain (1).

For the collision probability $`u_0`$ downstairs and $`w=e^{-E_*}`$ one also has

```math
  0\le p^{1-r}\sum_{y\equiv x\bmod p}e^{-E(y)}-w
        \le (r-1)(u_0-w)/p .                                          \tag{3}
```

Sum over lifts modulo $`p^r`$. A word difference either vanishes throughout the class, fails already downstairs, or has a nonzero reduced polynomial in the second digit after division by its common coefficient valuation. In the third case the reduced polynomial has degree below $`r`$, so at most $`r-1`$ second digits can succeed. [Full residue classes in the prime-power mean](when-one-average-of-binary-collisions-modulo-a-prime-power-detects-the-mahler-gap.md#which-random-polynomials-control-the-fixed-precision-estimate)

## A moving-source bound from the discriminant

Let $`P`$ be monic irreducible with unit constant coefficient, degree $`d`$, $`H=\ln M(P)`$, discriminant $`\mathfrak d_P`$, and $`P(x)=0\bmod p`$. Set $`D=rd\le N`$ and $`\Delta(P)=d\ln d-\ln|\mathfrak d_P|`$. At the actual prime, including ramified and index primes,

```math
 \begin{aligned}
 \ln Y_*\le {}&r(N-1)H+\ln\binom{N+D}{D}+\tfrac D2\ln r
 \\ &+\tfrac{dr(r-1)}2\ln(N/d)+\tfrac{r^2}2\Delta(P).
 \end{aligned}                                                        \tag{4}
```

Every lift kills $`P^r`$ modulo $`p^r`$. Count native remainders in the rank-$`D`$ lattice $`\mathbb Z[T]/P^r`$. For each conjugate $`z`$ and $`0\le j\lt r`$ use the coordinate $`z^jW^{[j]}(z)`$, where brackets denote the Hasse derivative. In the first $`D`$ power columns the unweighted Hasse determinant is the confluent Vandermonde, of modulus $`|\mathfrak d_P|^{r^2/2}`$. Indeed, let $`r`$ distinct evaluation points approach each root, dividing out their within-cluster Vandermondes by divided differences. Each pair of different roots contributes its distance to power $`r^2`$. The factors $`z^j`$ preserve the absolute determinant by the unit norm. For each complex pair replace its conjugate rows by $`\sqrt2`$ times their real and imaginary coordinates, also preserving the absolute determinant.

Scale coordinate $`(z,j)`$ by $`N^{-j}\max(1,|z|)^{-(N-1)}`$. The scaled covolume is $`|\mathfrak d_P|^{r^2/2}e^{-r(N-1)H}N^{-dr(r-1)/2}`$. At a word column $`T^i`$ the jet coordinate before scaling is $`\binom ij z^i`$. Hence each scaled column has Euclidean norm at most $`\sqrt D`$. This includes the first $`D`$ power columns of a fundamental parallelepiped. Translate that half-open cell to every distinct remainder. Their interiors are disjoint and their union lies in the sum of the $`N+D`$ unit-coefficient segments supplied by the word and cell columns. Its volume is the sum of the absolute determinants over all sets of $`D`$ columns, at most $`\binom{N+D}{D}D^{D/2}`$. Dividing by the covolume and collecting terms gives (4).

Take $`n=\lceil\log_2 p\rceil`$, $`N=\lceil r\log_2 p\rceil`$ and fix $`r`$. Suppose $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$ and the ordinary binary collision cost at length $`n`$ is $`o(n)`$. The observed-atom inverse supplies a marked nontorsion unit with $`H=o(1)`$ and $`d=o(n)`$. For any such source, (4) gives

```math
 \max(0,\Delta(P))=o(n)\quad\Longrightarrow\quad
                          \ln Y_*=o(n),\qquad E_*=o(n).                 \tag{5}
```

In particular $`|\mathfrak d_P|^{1/d}\ge cd`$ suffices for any fixed $`c>0`$, irrespective of $`d\ln n/n`$. Conversely a scalar lift of cost at least $`\epsilon n`$ on a sequence forces $`\Delta(P)\ge(2\epsilon/r^2-o(1))n`$ for each such source. The implication uses $`d\ln(eN/d)=o(n)`$. [The inverse at the observed atom](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

The same test can use a varying integer stride $`1\le k\le N`$. Let $`P_k`$ be any marked unit polynomial as above at $`x^k`$, of degree $`d_k`$ and log measure $`H_k`$. Split the word into the $`k`$ exponent classes modulo $`k`$. In each class the native remainder modulo $`P_k^r`$ determines its contribution at every lift, since $`P_k(y^k)^r=0\bmod p^r`$. Thus (4) at width $`\lceil N/k\rceil`$, multiplied by $`k`$, bounds $`\ln Y_*`$ whenever $`rd_k\le\lceil N/k\rceil`$. In particular $`H_k=o(1)`$, $`kd_k=o(n)`$ and $`k\max(0,\Delta(P_k))=o(n)`$ suffice for (5). The binomial and dimension errors are $`O_r(kd_k\ln(eN/(kd_k)))=o(n)`$.

## Agreement of sources and a separation at the second digit

Suppose $`r`$ **distinct** marked monic irreducibles admit native word supports of size $`\exp(o(n))`$ at width $`N`$. Their product kills every lift, and its native remainders are determined by the separate remainders. Thus $`Y_*=\exp(o(n))`$. This also tests the source labels at every fixed stride $`k`$. The support of the first $`n`$ powers of $`x^k`$ lies in the first $`kn`$ powers of $`x`$, of support size at most $`Y_n(x)^k=\exp(o(n))`$. Here the downstairs rank is $`o(n)`$ by conditioning on a dissociated sublist, and the binary Sauer bound gives $`\ln Y_n(x)=o(n)`$. The rank inverse at $`x^k`$, whose order exceeds $`\sqrt p/k`$, gives a marked $`P_k`$ of native rank $`o(n)`$ and hence native support $`\exp(o(n))`$ at length $`n`$. The support stays subpower at any fixed multiple of this length by concatenation. Each marked irreducible factor of $`P_k(T^k)`$ has this same support bound at width $`N`$ by splitting the word into its $`k`$ residue classes. At least one factor marks $`x`$. For $`r=2`$, a sequence with $`E_*\ge\epsilon n`$ therefore requires the same unique marked irreducible among all these pullbacks, simultaneously for any fixed finite list of strides at all sufficiently large indices. [Native rank in the same window](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md)

At precision two the only further scalar observation needed at a specified lift $`y`$ is $`W^{[1]}(x)\bmod p`$. Indeed $`W(y+pz)=W(y)+pzW^{[1]}(x)\bmod p^2`$, and two distinct second digits recover both quantities. If $`E_{\partial}`$ denotes the collision cost of the scalar list $`(ix^{i-1})_{1\le i\lt N}`$ modulo $`p`$, the general inequality proved in (1) gives

```math
 \max(E(y),E_{\partial})\le E_*\le\coth(1/2)(E(y)+E_{\partial}).          \tag{6}
```

At a simple marked root with subpower native support, the coherent lift has $`E(y)=o(n)`$. For such marks the same-prime all-lifts assertion is equivalent to $`E_{\partial}=o(n)`$. If $`E_{\partial}\ge\epsilon n`$, every other second digit costs at least $`\tanh(1/2)\epsilon n-o(n)`$ by (1) applied with the coherent lift.

A simple marked root has one coherent Hensel lift at each precision, whose scalar support is at most the native support modulo $`P`$. The other lifts can have a strictly larger exponential rate. Take Lehmer's Salem unit $`\tau=1.17628\ldots`$, $`H=\ln\tau`$ and $`r=2`$. At each sufficiently large reducing prime the coherent lift costs at most $`NH+O_P(\ln N)`$. At the other $`p-1`$ lifts the exact partition is native reduction modulo $`P^2`$, since $`v_p(P(y))=1`$ and $`2d\ln N+NH\lt\ln p`$. Every residue atom there is at most $`\exp[-NI(2H)]`$, where $`I(s)=v\,\mathop{\mathrm{arctanh}}v-s`$, $`v=\sqrt{1-e^{-2s}}`$. Here $`H\lt0.163`$ and $`I(2H)>0.262`$. This separates the two costs on a positive proportion of primes in each sufficiently large dyad at marks of order above $`\sqrt p`$. Whether an ordinary $`o(n)`$ cost alone forces $`E_*=o(n)`$ at the same prime remains open. [Exact partitions at a lift](when-one-average-of-binary-collisions-modulo-a-prime-power-detects-the-mahler-gap.md) · [Largest atom for a repeated polynomial](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber) · [High-order reductions](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)
