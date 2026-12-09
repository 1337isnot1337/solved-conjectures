# How binary occupancy in one interval controls Mahler measure

Fix $`h,\eta>0`$. A degree-independent constant $`C`$ in the following finite counting problem would imply Lehmer’s conjecture. For a nontorsion algebraic unit $`\beta`$ of degree $`d`$, take the binary sums $`S_m(\beta)=\{\sum_{j=0}^{m-1}\epsilon_j\beta^j:\epsilon_j\in\{0,1\}\}`$. Let $`K_m(\beta)`$ count the points of $`\mathbb Z[\beta]`$ in the convex hull of these sums in the real vector space of its integral power basis. Call $`\beta`$ power-stable if every positive power generates $`\mathbb Q(\beta)`$.

**Single-interval criterion.** Suppose that every power-stable nontorsion unit with $`h\le\ln M(\beta)\le h+\eta`$ occupies at least the fraction $`e^{-Cd}`$ of these points at $`m=2d`$. Then every nontorsion algebraic unit $`\alpha`$ satisfies

```math
 \ln M(\alpha)\ge\frac{\eta}{256}e^{-4C}.                             \tag{1}
```

This criterion also holds within the Salem class. The uniform occupancy hypothesis remains open. Two estimates below relate it to the size of the minimal polynomial on the unit circle and the traces of its folded roots.

One nonzero integral recurrence of bounded Fourier interpolation norm on $`3d-1`$ consecutive sites would give the required occupancy bound for that unit. The converse estimate obtained from the native lattice loses a factor of $`\sqrt d`$. [Interpolation and the native Hankel determinant](what-bounded-fourier-interpolation-of-a-native-recurrence-forces.md#comparison-with-the-one-band-occupancy-criterion).

## Congruences between powers and their binary zonotopes

For a power-stable $`\alpha`$, let $`H=\ln M(\alpha)`$ and let $`P_j`$ be the monic minimal polynomial of $`\alpha^j`$. Each has degree $`d`$ and $`\ln M(P_j)=jH`$. Write $`O_j=\mathbb Z[\alpha^j]`$, $`K_j=K_{2d}(\alpha^j)`$, $`S_j=S_{2d}(\alpha^j)`$ and $`L_j=d^{-1}\ln(K_j/|S_j|)`$ within this section. For a prime $`p`$ and integers $`s,a\ge1`$, set $`i=ap^{s-1}`$ and $`j=ap^s`$. Then

```math
 K_iK_j\ge|\mathrm{Res}(P_i,P_j)|\ge p^{sd},
 \qquad L_i+L_j\ge s\ln p-4\ln 2.                                    \tag{2}
```

The polynomial $`P_{ap^s}`$ agrees with $`P_{ap^{s-1}}`$ coefficientwise modulo $`p^s`$. Each coefficient of $`P_{ap^s}`$ is, up to sign, the trace of the $`p^s`$th power of an integer matrix $`B`$, the corresponding exterior power of the companion matrix raised to $`a`$. The power-degree hypothesis identifies the characteristic and minimal polynomials. In the trace expansion of $`B^{p^s}`$ an orbit of closed index words under rotation with least period $`p^b`$ contributes $`p^b w^{p^{s-b}}`$ for its primitive integer weight $`w`$. Orbits with $`b=s`$ contribute zero modulo $`p^s`$. Each shorter orbit occurs at the preceding level, and $`w^{p^v}\equiv w^{p^{v-1}}\pmod{p^v}`$ for every integer $`w`$ and $`v\ge1`$. This proves the congruence for every prime. [Prime-power coefficient congruence](primitive-units-in-salem-boyd-families.md#a-bound-on-each-prime-power-in-the-index).

Let $`A(P)`$ send the coefficients of polynomials of degree below $`2d`$ to the $`d`$ coefficients of their remainder modulo the monic degree-$`d`$ polynomial $`P`$. Stack $`A(P_i)`$ above $`A(P_j)`$ to form a square integer matrix $`J`$. Its two row blocks agree modulo $`p^s`$ by monic division, so $`p^{sd}\mid\det J`$. Its determinant has absolute value $`|\mathrm{Res}(P_i,P_j)|`$. Indeed the domain has a unimodular basis consisting of the first $`d`$ monomials and their products by $`P_i`$. In this basis the diagonal blocks are the identity and multiplication by $`P_i`$ modulo $`P_j`$, and the upper right block vanishes. The latter diagonal block has determinant $`\prod_{P_j(z)=0}P_i(z)`$. The irreducibles are distinct since their logarithmic measures are $`iH`$ and $`jH`$.

The parallelotope $`J[0,1]^{2d}`$ lies in the product of the two binary zonotopes. Its half-open version has one lattice point from each coset of $`J\mathbb Z^{2d}`$ in $`\mathbb Z^{2d}`$. This proves the bound on $`K_iK_j`$. Each binary support has at most $`2^{2d}`$ points, giving (2).

There is also a finite convolution determinant certificate. Write $`T(P)`$ for the $`2d`$ by $`d`$ matrix of coefficient columns of the first $`d`$ monomial multiples of $`P`$, and $`D(P)=\det(T(P)^*T(P))`$. The square matrix formed by adjoining $`T(P_i)`$ to $`T(P_j)`$ is a Sylvester matrix. Orthogonal projection of the second block onto the complement of the first gives
```math
 D(P_i)D(P_j)\ge |\mathrm{Res}(P_i,P_j)|^2\ge p^{2sd}.              \tag{3}
```

For $`k\ge1`$ let $`D_k(P)`$ denote the Gram determinant of the first $`k`$ coefficient shifts of $`P`$, so $`D_d(P)=D(P)`$. Write $`A_{d+k}(P)`$ for the power-coordinate matrix of width $`d+k`$. The same complementary-minor argument gives $`D_k(P)=\det(A_{d+k}(P)A_{d+k}(P)^*)`$. In fact the number of order points in this zonotope is at least $`\sqrt{D_k(P)}`$. The lattice zonotope Ehrhart formula includes the absolute determinants of all full-rank column bases as summands, and their sum bounds the square root of their squared sum. [D’Adderio and Moci, Theorem 3.1](https://arxiv.org/pdf/1102.0135).

Fix $`i=a2^{s-1}`$. The even columns of $`A_{4d}(P_i)`$ form $`U A_{2d}(P_{2i})`$, where $`U`$ is the matrix of the order inclusion $`O_{2i}\subset O_i`$ in their power bases. Its determinant is a nonzero integer since both orders span the same field. Cauchy–Binet over the even columns, followed by the full Gram identity, gives $`D_d(P_{2i})\le D_{3d}(P_i)`$. The $`3d`$ shifts of $`P_i`$ split into three consecutive blocks of $`d`$, all with Gram determinant $`D_d(P_i)`$. Successively projecting off the preceding blocks gives $`D_{3d}(P_i)\le D_d(P_i)^3`$. Equation (3) therefore yields an estimate for the earlier power itself.
```math
 D_d(P_i)\ge 2^{sd/2},\qquad
 L_i\ge \tfrac14s\ln2-2\ln2.                                     \tag{4}
```

For a power-stable source with $`H\le\eta`$ choose $`s\ge1`$ so that $`\eta\lt2^sH\le2\eta`$, and take $`a=\lceil 2h/(2^sH)\rceil`$. The earlier measure $`a2^{s-1}H`$ lies in the prescribed interval. Equation (4) bounds $`2^s`$ by $`256e^{4C}`$, giving (1). The case $`H>\eta`$ is immediate. On a hypothetical sequence with $`H\to0`$, the choice $`2^s\asymp1/(H\ln(1/H))`$ instead gives an earlier measure tending to any prescribed $`h>0`$ and an occupied fraction at most $`\exp[-(1/4-o(1))d\ln(1/H)]`$.

For a general unit choose $`m`$ divisible by the orders of all root-of-unity ratios between its conjugates and put $`K_0=\mathbb Q(\alpha^m)`$. Every positive power of $`\alpha^m`$ generates $`K_0`$, since two conjugate powers at any multiple of $`m`$ coincide precisely when their original conjugates differ by a root of unity. If $`e=[\mathbb Q(\alpha):K_0]`$ then $`\nu=N_{\mathbb Q(\alpha)/K_0}(\alpha)=\zeta\alpha^e`$ with $`\zeta^m=1`$. Each $`\nu^k`$ lies in $`K_0`$ and its $`m`$th power generates $`K_0`$. The absolute logarithmic Weil height of $`\nu`$ is $`e`$ times that of $`\alpha`$ and its degree is $`[K_0:\mathbb Q]`$. Thus $`\ln M(\nu)=\ln M(\alpha)`$ and applying (1) to $`\nu`$ proves it in general. Primitive irreducible polynomials of nonzero constant term having a nonunit leading or constant coefficient already have Mahler measure at least two. This gives the implication for Lehmer's conjecture. [Normalization to the stable power field](sparse-multiples-and-primitive-unit-lines.md#the-primitive-unit-in-the-field-generated-by-stable-powers).

The hypothesis restricted to Salem numbers gives (1) for Salem numbers. Their positive powers are Salem and preserve degree. If two distinct conjugates had the same power, an automorphism carrying one to the unique expanding conjugate would give a second conjugate of the same modulus.

The same earlier power also gives a bound at every width $`d+k`$ with $`1\le k\le d`$. Put $`D_0=1`$. The ratio $`D_j/D_{j-1}`$ is the squared distance of the newest shift from the span of the preceding shifts. Translating an optimal approximation by one site shows that these ratios decrease. Hence $`D_k(P_i)\ge D_d(P_i)^{k/d}`$. The per-degree logarithmic loss at width $`d+k`$ is at least $`(k/(4d))s\ln2-(1+k/d)\ln2`$. In particular, the single-interval implication holds at any fixed width $`d+\lceil\epsilon d\rceil`$ with $`0\lt\epsilon\le1`$. A uniform occupied-fraction lower bound in such an interval remains open.

## A spectral tail bound for the actual binary occupancy

Let $`P`$ be any monic integer polynomial of degree $`d\ge1`$ and take binary subset sums $`S_m`$ of the first $`m`$ powers of $`T`$ in $`O=\mathbb Z[T]/(P)`$. Write $`K_m`$ for the number of order points in their closed zonotope, using the integral power basis. For $`m\ge d`$ put $`k=m-d`$. At every real threshold $`a`$ we have

```math
 0\le\ln\frac{K_m}{|S_m|}
 \le ka+m\int_0^1\bigl(\ln|P(e^{2\pi it})|-a\bigr)_+\,dt.              \tag{5}
```

Taking the infimum selects the upper $`k/m`$ fraction of the logarithmic spectrum, with an appropriate fraction of any tied level. In particular, taking $`a=0`$ gives a loss at most $`m\lambda(P)`$, where $`\lambda(P)=\int_0^1\ln^+|P(e^{2\pi it})|\,dt`$ and $`\ln^+x=\max(0,\ln x)`$. At $`m\le d`$ every order point is a binary sum.

To control the actual finite support, first consider any integer matrix $`A`$ of full row rank $`d`$. For each rationally independent subset $`I`$ of its column list let $`\mu(I)`$ be the index of the subgroup generated by $`I`$ in its saturation in $`\mathbb Z^d`$. The empty subset has index one. The zonotope Ehrhart formula gives $`K=\sum_I\mu(I)`$. The binary support has at least as many elements as the number of independent subsets. To see this, delete a nonzero column $`v`$ and project the remaining columns to the real quotient by its line. Adding $`v`$ increases the cardinality in each nonempty projected fiber by at least one, as translation moves a maximal point of that finite fiber to a new position. Induction now counts the independent subsets omitting $`v`$ by deletion and those containing it by contraction. A zero column can be deleted. Each independent $`I`$ extends to a full column basis over $`\mathbb Q`$ whose absolute determinant is a multiple of $`\mu(I)`$, by taking an integral basis adapted to its saturated span. Thus $`K/|S|`$ is at most the largest absolute full minor. [D’Adderio and Moci, Theorem 3.1 and its second proof](https://arxiv.org/pdf/1102.0135).

For the power matrix $`A`$, an integral basis of the kernel consists of the coefficient columns of $`P,TP,\ldots,T^{k-1}P`$. Write $`U`$ for this $`m`$ by $`k`$ matrix. Its maximal minors and the complementary maximal minors of $`A`$ agree up to sign. Indeed the two rational spaces are orthogonal complements, and the identity minor on the first $`d`$ power columns and the complementary triangular minor of the monic shifts both have determinant one. Consequently $`K_m/|S_m|\le\det(U^*U)^{1/2}`$ by Cauchy–Binet, including $`k=0`$ with the empty determinant equal to one.

For $`|w|=1`$, multiplication by $`T`$ modulo $`T^m-w`$ is a unitary cyclic shift $`C_w`$ on the complex coefficient space. Its eigenvalues are the $`m`$ roots of $`w`$. The first $`k`$ columns of $`P(C_w)`$ are exactly $`U`$ since their degrees stay below $`m`$. Their volume is bounded by the operator norm on the $`k`$th exterior power, the product of the $`k`$ largest singular values. Unitary diagonalization gives the complete list $`|P(z)|`$ for $`z^m=w`$. The sum of the largest $`k`$ logarithms is at most $`ka+\sum_{z^m=w}(\ln|P(z)|-a)_+`$. Averaging in the phase of $`w`$ proves (5). The finitely many grids meeting a zero may be omitted.

For monic $`P`$ with $`|P(0)|=1`$, $`\lambda(P)`$ is the angular height used by Mignotte and Soundararajan in discrepancy estimates. It gives a single-interval criterion independently of any cofactor presentation. For the stable powers above, $`P_{2i}(z^2)=(-1)^dP_i(z)P_i(-z)`$. Taking positive logarithms and integrating gives $`\lambda(P_{2i})\le2\lambda(P_i)`$. The exterior-power estimate gives $`\tfrac12\ln D_d(P)\le2d\lambda(P)`$ at width $`2d`$. Taking logarithms in (3) therefore yields

```math
 s\ln2\le 2\{\lambda(P_i)+\lambda(P_{2i})\}\le6\lambda(P_i),
 \qquad i=a2^{s-1}.                                                   \tag{6}
```

If $`\lambda(P)\le B`$ throughout the prescribed interval of power-stable units, the same choice of $`i`$ as in (1) gives $`\ln M(\alpha)\ge\eta e^{-6B}`$ for every nontorsion algebraic unit. The argument restricted to Salem numbers gives the same conclusion for that class. The general interval bound remains open. [Soundararajan, introduction and Theorem 2](https://arxiv.org/abs/1802.06506). For the stated CC and monic CS interlacing families, the angular-height bound holds in every degree and gives an occupancy bound at every width. [The interlacing theorem](binary-occupancy-for-salem-numbers-from-cyclotomic-interlacing.md).

One can use large presenting polynomials without paying their coefficient norm directly. For any nonzero polynomial $`G`$ let $`E(G)=\int_0^1\ln^+(|G(e^{2\pi it})|/M(G))\,dt`$. The normalized logarithm has mean zero, so its positive and negative parts have the same integral. For any factorization $`F=PR`$ this gives

```math
 \lambda(P)\le \ln M(P)+E(F)+E(R),\qquad
 E(G)\le\tfrac12\ln\!\left(1+\frac{\|G\|_2^2}{M(G)^2}\right).          \tag{7}
```

The first bound follows by subtracting the normalized logarithms and using $`M(P)\ge1`$. The second uses $`\ln^+y\le\tfrac12\ln(1+y^2)`$, Jensen and Parseval, with $`\|G\|_2`$ the Euclidean coefficient norm. Bounded $`M(P)`$ and bounded ratios $`\|F\|_2/M(F)`$ and $`\|R\|_2/M(R)`$ therefore give occupied fraction at least $`e^{-Cm}`$ at every width, independently of the cofactor degree or multiplicity. For example these ratios are bounded when both $`F`$ and $`R`$ have bounded coefficients, $`M(P)`$ is bounded and $`M(F)\gg\sqrt{1+\deg F}`$ with a fixed positive implied constant. Uniform control of $`\lambda(P)`$ for arbitrary small Salem sources remains open here.

## Finite bounds from traces of roots

For a monic integer $`P`$, its power matrix $`A_m`$ and $`D_k(P)`$ are as above, with $`m=d+k`$. At $`1\le k\le C d`$ one has $`\ln(K_m/|S_m|)=\tfrac12\ln D_k(P)+O_C(d)`$. For the lower bound, $`K_m\ge\sqrt{D_k}`$ and $`|S_m|\le2^m`$. The upper bound $`K_m/|S_m|\le\sqrt{D_k}`$ follows from the deletion and contraction proof of (5). Write $`H=\ln M(P)`$.

List the complex roots $`\alpha_i`$ with multiplicity. Put $`b_i=1/\overline{\alpha_i}`$ when $`|\alpha_i|>1`$, and $`b_i=\alpha_i`$ otherwise. Write $`p_j=\sum_i b_i^j`$. For any $`0\lt\rho\lt1`$ and any positive integers $`J,t`$ with $`Jt\le k`$,
```math
 2kH+\ln\!\left(\frac{1}{t!}
       \left(\sum_{j=1}^J\frac{|p_j|^2}{j}\right)^t\right)
 \le\ln D_k(P)\le 2kH-kd\ln\rho+
       \sum_{j\ge1}\frac{\rho^{2j}}j |p_j|^2 .                         \tag{8}
```
The lower estimate can also use zero instead of the logarithmic term.

On the unit circle, $`|P|`$ equals $`e^H`$ times the absolute value of the monic polynomial with roots $`b_i`$. The convolution Gram is the Gram of the monomials of degrees below $`k`$ for the weight $`|P|^2`$ on the circle, with normalized Haar measure. For distinct complex numbers $`a_i`$ the complementary minors above, now taken over the complex numbers, give the identity
```math
 D_k\left(\prod_i(T-a_i)\right)
    =\sum_{\lambda_1\le k,\ \ell(\lambda)\le d}|s_\lambda(a)|^2 .
```
Here $`s_\lambda`$ is the Schur polynomial given by the quotient of its alternant by the ordinary Vandermonde. Evaluating the power basis at the nodes multiplies the remainder matrix by the ordinary Vandermonde. Each maximal minor of the remainder matrix is therefore the corresponding generalized Vandermonde determinant divided by the ordinary one. The strictly increasing column indices selected from $`0,\ldots,d+k-1`$ index exactly these partitions. The identity holds at repeated roots by polynomial continuity.

For $`|a_i|\le1`$ and $`0\le x\lt1`$, infinite Cauchy–Binet applied to the monomial matrix on $`\sqrt x\,a_i`$, followed by the ordinary Cauchy determinant on the geometric kernel, gives
```math
 \sum_{\ell(\lambda)\le d}x^{|\lambda|}|s_\lambda(a)|^2
 =\prod_{i,h}(1-xa_i\overline a_h)^{-1}
 =\exp\left(\sum_{j\ge1}\frac{x^j}{j}\left|\sum_i a_i^j\right|^2\right).
```
Finite truncation and an increasing limit justify the first sum, and coincident nodes follow by continuity of each homogeneous coefficient. All power-series coefficients are nonnegative. Partitions of total size at most $`k`$ obey the rectangle cutoff. In the last exponential keep the term with exactly $`t`$ factors from indices $`j\le J`$. Its total degree is at most $`Jt`$. Summing its coefficients gives the lower estimate in (8).

For the upper use $`|1-\overline a z|\le\rho^{-1/2}|1-\rho\overline a z|`$ for $`|a|\le1`$ and $`|z|=1`$, by squaring. Comparison of Gram matrices costs $`\rho^{-kd}`$ in determinant. For the roots $`\rho b_i`$ enlarge the finite rectangle to the entire sum and apply the identity at $`x=\rho^2`$. This proves (8).

At $`k=d`$, if $`D_d(P)\le e^{L d}`$, take $`t=\lfloor d/J\rfloor`$ in (8). For each $`1\le J\le d`$ this gives the necessary joint bound
```math
 \sum_{j=1}^J \frac{|p_j|^2}{j}\le\frac{d}{J}e^{2LJ}.                  \tag{9}
```
The transport estimate (14) below gives a linear bound in the degree for the sum through $`J=\lfloor\sqrt d\rfloor`$ when the normalized log determinant is bounded. Indeed $`t!\le t^t`$ and $`d/t\le2J`$. For every $`j\ge1`$ the ordinary integral power sum satisfies
```math
 \left|\sum_i\alpha_i^j-p_j\right|\le2\sinh(jH).                    \tag{10}
```
Indeed, write each expanding root as $`\alpha_i=e^{h_i}u_i`$ with $`h_i>0`$ and $`|u_i|=1`$. Its contribution is $`2 u_i^j\sinh(jh_i)`$. Since $`\sinh(v+w)\ge\sinh v+\sinh w`$ for nonnegative $`v,w`$, the triangle inequality gives (10), including the empty sum. Newton's identities show that the sum of the original powers is an integer also at repeated roots. Thus every fixed initial integral trace is $`O_{L,j}(\sqrt d)`$ along a sequence with bounded normalized determinant and $`H\to0`$. Conversely if the smoothed trace energy in (8) at $`\rho=e^{-1/d}`$ is $`O(d)`$ and $`H=O(1)`$, then $`D_k(P)\le e^{O_C(d)}`$ throughout $`k\le Cd`$.

## Retaining the spectral cancellation

The trace-energy bound in (8) discards a finite correction. With the folded roots above and $`0\lt\rho\lt1`$, define
```math
 f_\rho(z)=\prod_{i=1}^d(1-\rho\overline{b_i}z),\qquad
 s_\rho(z)=\frac{\overline{f_\rho(z)}}{f_\rho(z)}\quad(|z|=1),\qquad
 \Gamma_\rho=(\widehat s_\rho(u+v+1))_{u,v\ge0},\qquad
 W_\rho=\Gamma_\rho\Gamma_\rho^* .
```
Here $`\widehat s(n)=\int_0^1s(e^{2\pi it})e^{-2\pi int}\,dt`$. Let $`Q_k`$ project onto coordinates with indices at least $`k`$ in $`\ell^2(\mathbb Z_{\ge0})`$, and set $`W_{\rho,k}=Q_kW_\rho Q_k`$. Both positive operators have rank at most $`d`$ and norm strictly less than one. Let $`N_W(t)`$ count eigenvalues strictly larger than $`t`$, with multiplicity. Then
```math
 I_{\rho,k}:=\int_0^1\frac{N_{W_\rho}(t)-N_{W_{\rho,k}}(t)}{1-t}\,dt
 =\ln\frac{\det(I-W_{\rho,k})}{\det(I-W_\rho)}
 =\ln D_k\left(\prod_i(T-\rho b_i)\right).                          \tag{11}
```
The operator determinants are finite products over nonzero eigenvalues. The last equality is the classical Borodin–Okounkov–Geronimo–Case identity for the positive symbol $`|f_\rho|^2`$, whose geometric mean is one. Its Hankel factors are adjoints, and the section of size zero supplies the denominator. [Basor and Widom, identity (1) and its second proof](https://arxiv.org/pdf/math/9909010).

Rationality gives a recurrence of order at most $`d`$ for the positive Fourier coefficients of $`s_\rho`$, proving the rank bound. The Toeplitz identity gives $`I-W_\rho=T(s_\rho)T(s_\rho)^*`$. Moreover $`T(s_\rho)=T(\overline{f_\rho})T(1/f_\rho)`$ is invertible because $`f_\rho`$ has no zeros in the closed disk. This proves strict contraction. Compression interlacing gives $`0\le N_{W_\rho}(t)-N_{W_{\rho,k}}(t)\le k`$. Integrating $`-\ln(1-u)=\int_0^u(1-t)^{-1}\,dt`$ proves the first equality in (11).

Continuity of the finite Gram determinant and the earlier Schur and pointwise factor comparisons give
```math
 \ln D_k(P)-2kH=\lim_{\rho\uparrow1}I_{\rho,k},\qquad
 0\le\ln D_k(P)-2kH-I_{\rho,k}\le-kd\ln\rho .                     \tag{12}
```
Indeed the nonnegative Schur sum increases under radial dilation, and $`|1-\overline b z|\le\rho^{-1/2}|1-\rho\overline b z|`$ bounds the reverse comparison. No interchange with a singular integral is needed. Taking $`\rho=e^{-1/d}`$ and $`k=d`$ consequently gives
```math
 H+\frac{I_{e^{-1/d},d}}{2d}-2\ln2
 \le\frac1d\ln\frac{K_{2d}}{|S_{2d}|}
 \le H+\frac{I_{e^{-1/d},d}}{2d}+\frac12 .                          \tag{13}
```
On a bounded measure interval, a uniform bound on actual occupancy loss is therefore equivalent, up to absolute additive constants, to a bound of $`O(d)`$ for this weighted spectral shift. The trace energy in (8) equals $`-\ln\det(I-W_\rho)`$; dropping $`\ln\det(I-W_{\rho,k})`$ loses the cancellation.

For the single folded root $`b_1=1`$, the only nonzero eigenvalues are $`\rho^2`$ and $`\rho^{2k+2}`$. Their separate logarithmic determinants diverge, whereas
```math
 I_{\rho,k}=\ln\frac{1-\rho^{2k+2}}{1-\rho^2}\longrightarrow\ln(k+1).
```
The required uniform bound for power-stable units remains unproved.

## A joint trace estimate through the square root of the degree

With the folded power sums of (8), put $`S_J=\sum_{j=1}^J|p_j|^2/j`$, $`T_J=\sum_{j=1}^J|p_j|`$ and $`B=\ln D_k(P)-2kH+k\ln3`$. For all integers $`k,J\ge1`$,
```math
 S_J\le\max\{B,16J^2B^2/k^2\}.                                       \tag{14}
```
In particular $`\ln D_d(P)\le Ld`$ implies $`S_{\lfloor\sqrt d\rfloor}\le16(L+\ln3)^2d`$. This bound uses the finite determinant of the original polynomial, including roots on the unit circle.

All circle integrals below use $`dt/(2\pi)`$. The joint law $`\mu_k`$ of the $`k`$ labelled eigenangles of a Haar unitary matrix has density $`\prod_{a<b}|e^{it_a}-e^{it_b}|^2/k!`$. Expanding the two Vandermonde determinants and integrating gives $`D_k(P)=\mathbb E_{\mu_k}\prod_a|P(e^{it_a})|^2`$. The one-point intensity is $`k`$ and the ordered two-point intensity is $`k^2-|V_k(t-s)|^2`$, where $`V_k(t)=\sum_{j=0}^{k-1}e^{ijt}`$. Indeed the joint density is $`\det(V_k(t_a-t_b))/k!`$, and integrating out all but two variables gives the two by two minor since the kernel is an orthogonal projection of rank $`k`$. Also $`\int|V_k|^2=k`$.

Take $`0\le\varepsilon\le1`$ with $`4\varepsilon T_J\le k`$. The circle density
```math
 g(t)=1-\frac{\varepsilon}{k}
 \sum_{j=1}^J(p_j e^{-ijt}+\overline p_j e^{ijt})
```
has integral one and lies in $`[1/2,3/2]`$. The increasing circle map $`\phi`$ taking uniform measure to $`g`$ is the inverse of its integrated density, with $`2/3\le\phi'\le2`$. The ratio $`R(t,s)=|e^{i\phi(t)}-e^{i\phi(s)}|/|e^{it}-e^{is}|`$ lies in $`[1/2,2]`$. Indeed the map and its inverse have arclength Lipschitz constant at most two. The chord estimate follows from concavity of sine on $`[0,\pi/2]`$ applied to the shorter arclength and its image distance.

Let $`\nu`$ be the image of $`\mu_k`$ by $`\phi`$ in each coordinate. The density ratio and the two intensities give the relative entropy
```math
 \mathop{\mathrm{KL}}(\nu\Vert\mu_k)
 =-k\int\ln\phi'-k^2\iint\ln R(t,s)
 +\iint |V_k(t-s)|^2\ln R(t,s).
```
The first and third terms together are at most $`k\ln3`$. In the middle term change variables to density $`g`$. The kernel $`\ln|e^{it}-1|`$ has mean zero and Fourier coefficients $`-1/(2|j|)`$ for $`j\ne0`$. Thus $`-\iint\ln R=\sum_{j\ge1}|\widehat g(j)|^2/j=(\varepsilon/k)^2S_J`$. The kernels are integrable and only the finitely many Fourier coefficients present in $`g`$ are needed.

Likewise $`\ln|P(e^{it})|^2-2H`$ has the Fourier coefficients of $`-\sum_{j\ge1}(p_j e^{-ijt}+\overline p_j e^{ijt})/j`$. Hence $`\mathbb E_\nu\sum_a\ln|P(e^{it_a})|^2=2kH+2\varepsilon S_J`$. Jensen's inequality after changing measure gives
```math
 \ln D_k(P)\ge 2kH+(2\varepsilon-\varepsilon^2)S_J-k\ln3 .
```
Choose $`\varepsilon=\min(1,k/(4T_J))`$, using one for $`T_J=0`$. This gives $`\varepsilon S_J\le B`$. The Cauchy–Schwarz bound $`T_J\le\sqrt{J(J+1)S_J/2}\le J\sqrt{S_J}`$ now gives (14).

For a slow original fair binary walk of width $`m`$ and native rank $`d`$, retain the modular differences with fair relative overlap below $`e^{-cd/2}`$. The log determinant of the retained Gram matrix $`G_{\mathrm{keep}}`$, minus $`2(m-d)H`$, recovers the limiting scattering integral to absolute error $`O(d e^{-cd/4})`$ as $`d\to\infty`$. Each retained residue contributes its conditional native second moment. [Determinant estimate and modular hypotheses](which-binary-differences-carry-the-native-covariance-determinant.md#fair-modular-overlaps-with-native-pair-labels).
