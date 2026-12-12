# A global upper bound for the Salem genus multiplication operator

Fix a Mahler measure ceiling $`B>1`$. Let $`\lambda\le B`$ run over Salem numbers whose totally real trace field $`F=\mathbb Q(\lambda+\lambda^{-1})`$ has even degree $`d`$. Choose the quaternion algebra over $`F`$ ramified at every real place and split at every finite place. For its probability genus mean and the original binary packet, the normalized positive multiplication operator satisfies, uniformly for all sufficiently large $`d`$,
```math
 A=hL T_{\rm m}^*T_{\rm m},\qquad \|A\|\le 25^{-d}.                 \tag{GU1}
```
Here $`h`$ is the order of the binary class group and $`L`$ is the logarithm of its primitive positive relative norm-one unit. The previously proposed sufficient lower scale was $`16^{-d}\exp(-o(d))`$. The upper bound includes all input directions and the entire Hilbert modular quotient. The proof also gives an infinite family of fields to which GU1 applies. [Choice of quaternion source](quaternion-ramification-source-choice.md). [Original multiplication normalization](spectrum-after-removing-the-deep-cusp.md).

## 1. Binary probability norm with a moving Euler parameter

Write $`D=|D_F|`$, $`r=D^{1/d}`$, $`E=F(\lambda)`$, and $`R=N_F\mathfrak d_{E/F}`$, so $`D_E=D^2 R`$. In the unitarily shifted model let $`\mathcal B:x\mapsto b_x`$ be the invariant weight-one binary map and $`G`$ the invariant modulus of the weight-two genus form. Set $`m=hL\|\mathcal B\|^2`$. For any measurable set $`V`$, in the original probability measure $`\mu`$,
```math
 \langle A_V x,x\rangle
  =\frac{hL}{D^2}\int_V G^2 |b_x|^2\,d\mu,\qquad A=A_{\rm whole}.     \tag{GU2}
```
LF2, LF6, LF12 and RC3 give $`D\le(4d)^d B^{2d-2}`$, $`D\ge58.6^d e^{-70}`$, $`R=\exp(o_B(d))`$, and at most $`q+O_B(\sqrt{qd\log d})`$ prime ideals of any prime-power norm $`q`$. The number of primes over two is $`o_B(d)`$. In particular $`58\le r\le4B^2d`$ eventually. The estimates below are uniform for fixed $`B`$. [Discriminants and small residue degrees](relative-lvalue-damping.md).

Take $`\epsilon=1/\log d`$. Orthogonality up to inversion, AC3, and the explicit conductor bound UL6 give
```math
 mD\le 2^{-d}\exp(o_B(d))\,D^\epsilon\zeta_F(1+\epsilon)^2.          \tag{GU3}
```
Indeed $`D_E^{-(1-\epsilon)/2}\le D^{-1+\epsilon}`$, the explicit factor $`K_\epsilon=4^\epsilon(48\sqrt2)^{2\epsilon/(1+2\epsilon)}`$ tends to one, and the remaining dyadic and inversion factors are subexponential. [Binary Gram estimate AC3](all-binary-genus-covariance.md). [Uniform conductor estimate UL4–UL6](uniform-hilbert-packet-damping.md).

Put $`Y=d/(\log d)^4`$. The Euler logarithms from $`q\le Y`$ total $`O_B(Y+\sqrt{dY\log d})=o(d)`$, by summing the prime count against $`O(1/q)`$. For $`q=p^f>Y`$ with $`f\ge2`$, the sum of $`p^{-f}`$ is $`O(Y^{-1/2})`$. Indeed for $`p\le\sqrt Y`$ each geometric tail is at most $`2/Y`$, and for $`p>\sqrt Y`$ one sums $`2/p^2`$. Each norm has multiplicity at most $`d`$. For $`p>Y`$ of residue degree one, the higher Euler powers cost $`O(d/Y)`$. Abel summation of the remaining prime tail gives
```math
 \limsup_{d\to\infty}\frac{\log\zeta_F(1+\epsilon)}d
 \le 2E_1(1),\qquad E_1(1)=\int_1^\infty\frac{e^{-t}}t\,dt .
```
Here $`\pi(x)\le2x/\log x`$ eventually suffices. For an elementary verification, the central binomial coefficient bounds $`\vartheta(2n)-\vartheta(n)\le2n\log2`$. Dyadic summation gives $`\vartheta(x)\le(\log4+o(1))x`$, and separating the primes below $`x^{3/4}`$ yields the stated bound. The Abel integral is at most $`2(1+\epsilon)\int_{\epsilon\log Y}^{\infty}e^{-t}dt/t`$, with $`\epsilon\log Y\to1`$. By LF2, $`\limsup \epsilon\log D/d\le1`$. Finally $`1/(1+s)\le(1+e^{-2s})/2`$ for $`s\ge0`$, since $`s\ge\tanh s`$. Integration gives $`E_1(1)\le 2/(3e)`$. Thus
```math
 \limsup (mD)^{1/d}\le \tfrac12\exp(1+4E_1(1))<4.                   \tag{GU4}
```

## 2. Fourier mass at a rational cusp

The shifted genus lattice is twice the full lattice. Consequently $`G(z)=4^{-d}G_{\rm full}(4z)`$. In a signed Hilbert chart for $`z'=4z`$ at any rational line $`v'=(a',c')`$, put $`I=(a',c')`$, choose a determinant-one second column in $`I^{-1}`$, and write $`w`$ for the resulting cusp coordinates, $`y_j=|\mathop{\rm Im} w_j|`$. With $`H=N(I)^2\prod_j y_j`$, the [full-level genus calculation EF1–EF8](full-level-genus-fourier-coefficients.md) gives
```math
 G(z)=4^{-d}H
 \left|1+C_F\sum_\xi \sigma_1(\mathfrak n_\xi)e_F(\xi w)\right|,
 \qquad C_F=\frac{(4\pi^2)^d}{D^{3/2}\zeta_F(2)}.                    \tag{GU5}
```
The indices lie in the prescribed open sign cone of $`\mathcal J=\mathfrak D_F^{-1}I^2`$, and $`\mathfrak n_\xi=(\xi)\mathcal J^{-1}`$. Here $`\sigma_1`$ is the sum of the absolute norms of the ideal divisors. The formula retains the cusp ideal and the class weights of the proper-genus mean.

Put $`\omega=(H/D)^{1/d}`$ and $`x_{\xi j}=y_j|\sigma_j(\xi)|/\omega`$. Then $`\prod_j x_{\xi j}=N\mathfrak n_\xi`$. For distinct indices in this sign cone,
```math
 \prod_j |x_{\xi j}-x_{\xi'j}|
 = |N(\xi-\xi')|/N\mathcal J\ge1.                                   \tag{GU6}
```
Every axis-parallel cube of side $`b=15/4`$ contains at most 127 of these vectors. Otherwise use 128 vectors. At each real coordinate compute their Vandermonde determinant in monic shifted Chebyshev polynomials. On an interval of length $`b`$ the degree-$`k`$ polynomial has supremum norm at most $`2(b/4)^k`$ for $`k\ge1`$, with constant column one. Hadamard's inequality bounds the determinant in absolute value by $`128^{64}2^{127}(15/16)^{8128}<1`$. The strict inequality is the integer comparison $`128^{64}2^{127}15^{8128}<16^{8128}`$. Multiplication over the coordinates contradicts GU6 applied to every pair.

For $`\eta=2/(\sqrt d\log d)`$, the divisor bound
```math
 \sigma_1(\mathfrak n)\le \exp(o_B(d))(N\mathfrak n)^{1+\eta}
```
is uniform in the ideal. The Euler logarithms at $`q\le\sqrt d`$ cost $`O_B(\sqrt d+d^{3/4}\sqrt{\log d})`$, as in Section 1. For $`q>\sqrt d`$ and valuation $`k`$, use $`1+\cdots+q^{-k}\le(1+q^{-1})^k\le q^{\eta k}`$, where the left sum is $`\sum_{j=0}^k q^{-j}`$.

Tile the positive orthant by cubes indexed by $`(k_1,\ldots,k_d)\in\mathbb Z_{\ge0}^d`$. Write $`q_0=\exp(-2\pi b\omega)`$. On each cube bound its frequency exponential using the lower endpoints and its ideal norm using the upper endpoints. The full absolute sum in GU5, before multiplication by $`C_F`$, is at most
```math
 127\exp(o_B(d))
 \left[b^{1+\eta}\sum_{k\ge0}(k+1)^{1+\eta}q_0^k\right]^d
 \le \exp(o_B(d))\left[\frac{b}{(1-q_0)^2}\right]^d                 \tag{GU7}
```
whenever $`\omega\ge\pi/(4r^2)`$. Indeed, under the probability weights $`(k+1)q_0^k(1-q_0)^2`$, the mean of $`k+1`$ is $`(1+q_0)/(1-q_0)`$. Jensen's inequality for $`t^\eta`$ costs at most $`(2b/(1-q_0))^\eta=\exp(o_B(1))`$ per degree, uniformly since $`r=O_B(d)`$ and $`(1-e^{-t})^{-1}\le1+1/t`$.

## 3. The region outside all deep cusps

For a rational line $`v=(a,c)`$ in the original coordinates write $`H_v(z)=N(a,c)^2\prod_j\bigl(|\mathop{\rm Im}z_j|/|a_j-c_jz_j|^2\bigr)`$. Define $`Q_v=4^{-d}H_{(a,c/4)}(4z)`$ and let $`\mathcal U`$ be the union of all $`Q_v\ge D^{3/5}`$. This union descends to the actual $`\Gamma_0(\mathfrak n)`$ quotient since conjugation by $`\mathop{\rm diag}(4,1)`$ maps that group into full level.

At every $`z'`$ some rational line has $`H\ge(\pi/4)^d/D`$. For integral $`a',c'`$, the vectors of pairs $`((a'_j-\mathop{\rm Re}(z'_j)c'_j)/\sqrt{|\mathop{\rm Im}z'_j|},c'_j\sqrt{|\mathop{\rm Im}z'_j|})_j`$ form a rank-$`2d`$ lattice of covolume $`D`$. Minkowski's theorem on a product of $`d`$ disks of radius $`t`$ supplies a nonzero pair at $`t^{2d}=4^dD/\pi^d`$ by passage to the limit. Its integral coordinate ideal has norm at least one. This proves the claim for every horizontal point and height shape. [Hilbert cusp-distance geometry](https://arxiv.org/pdf/2111.13274).

At $`z\notin\mathcal U`$, use this cusp for $`4z`$. Its parameter satisfies $`\pi/(4r^2)\le\omega\le4r^{-2/5}`$. The constant term of GU5 divided by $`D^{3/2}`$ has degree-root at most $`r^{-9/10}`$. By GU7 the corresponding nonconstant absolute sum has degree-root at most
```math
 \exp(o_B(1))\frac{\pi^2 b\omega}{r^2(1-e^{-2\pi b\omega})^2}
 \le \exp(o_B(1))
 \left(\frac{4\pi^2 b}{r^{12/5}}+\frac{\pi}{r^2}+\frac1{\pi b}\right).
                                                                         \tag{GU8}
```
This follows by applying $`(1-e^{-t})^{-1}\le1+1/t`$ and using the two endpoints on the resulting linear and inverse terms. The parenthesis is less than $`19/200`$ for $`r\ge58`$, by $`58^{2/5}>5`$ and $`157/50<\pi<22/7`$. Also $`58^{-9/10}<19/200`$. GU2 and GU4 therefore give
```math
 \limsup \|A_{\mathcal U^c}\|^{1/d}\le 4(19/200)^2=0.0361.           \tag{GU9}
```

## 4. All deep cusps in the binary probability norm

In the full-level chart of any deep end, $`\omega\ge4r^{-2/5}`$. GU7 bounds the degree-root of the nonconstant part of the bracket in GU5 by
```math
 \exp(o_B(1))\,4\pi^2 b r^{-3/2}
           \left(1+\frac{r^{2/5}}{8\pi b}\right)^2.
```
The three powers of $`r`$ after expansion all decrease, and at $`r=58`$ their sum is below $`2/5`$. Thus $`G\le2Q_v`$ throughout every deep end for sufficiently large $`d`$.

For its binary Fourier expansion use the *original* coordinates $`v=(a,c)`$. Write $`J=(a,c)`$ and at a finite prime put $`e=v_{\mathfrak p}(2)`$, $`\Delta=v_{\mathfrak p}(\mathfrak d_{E/F})`$, and $`s=v_{\mathfrak p}(c)-v_{\mathfrak p}(J)`$, including $`s=\infty`$ at $`c=0`$. The [actual level](projected-cusp-coefficients-and-petersson-diagonal.md) has exponent $`n=4e+\Delta+1_{\Delta>0}`$. Define ideals $`\mathfrak r_v`$ and $`\mathfrak u_v`$ by their exponents $`(2e-s)_+`$ and $`(n-2s)_+`$. Direct comparison gives
```math
 (a,c/4)=J\mathfrak r_v^{-1},\quad
 Q_v=H_v(z)/(N\mathfrak r_v)^2,\quad
 1\le N\mathfrak u_v/(N\mathfrak r_v)^2\le R^2.                     \tag{GU10}
```
For the last bound the exponent difference lies between zero and $`\Delta+1_{\Delta>0}\le2\Delta`$. The original translation lattice is $`J^{-2}\mathfrak u_v`$. Indeed in $`g n(x)g^{-1}`$ the off-diagonal entries are $`a^2x,-c^2x`$ and the diagonal deviations are $`\pm acx`$. The actual quadratic line character is trivial on these translations by $`v_{\mathfrak p}(acx)\ge s+(n-2s)_+\ge2e`$ when $`c\ne0`$, and is trivial when $`c=0`$. Thus the cuspidal binary frequencies lie in the prescribed open cone of $`\mathfrak D_F^{-1}J^2\mathfrak u_v^{-1}`$. [Cusp-width and character calculation EF9–EF10](full-level-genus-fourier-coefficients.md).

With original cusp heights $`y_j`$, the arithmetic–geometric mean gives $`\sum_j y_j|\xi_j|\ge dp`$ for each such frequency, where
```math
 p=\left(\frac{H_v(z)}{D\,N\mathfrak u_v}\right)^{1/d},\qquad
 Q_v=D\,\frac{N\mathfrak u_v}{(N\mathfrak r_v)^2}\,p^d .
```
For a fixed unit input $`x`$ let $`I_x(y)`$ be the horizontal average of its squared *classical* binary form in this chart. Parseval yields $`I_x(y)\le e^{-2\pi dp} I_x(y/2)`$. After horizontal integration the weight-one Petersson measure is a chart constant times $`\prod_j dy_j/y_j`$. The change $`y\mapsto y/2`$ preserves it and commutes with the cusp stabilizer, including its diagonal-unit action. For distinct rational lines the determinant inequality gives $`H_v H_w\le1`$, since the coordinate-ideal product contains their nonzero determinant (EF9). Even after this change the original height is at least $`D^{3/5}/2^d>1`$. Hence the scaled ends, taken once per cusp orbit with their own stabilizers and probability factors, are disjoint in the quotient. Their summed binary integral is bounded by $`\|\mathcal B x\|^2`$.

Use $`G^2\le4Q_v^2`$, GU10 and $`p^2e^{-2\pi p}\le1/(\pi^2e^2)`$ in GU2. This gives
```math
 \|A_{\mathcal U}\|\le4mR^4(\pi^2e^2)^{-d},\qquad
 \limsup\|A_{\mathcal U}\|^{1/d}\le\frac4{58\pi^2e^2}<0.001.        \tag{GU11}
```
The last inequality uses $`R=\exp(o_B(d))`$ and GU4. The two positive pieces sum to $`A`$. By GU9 and GU11 its degree-root limsup is at most $`0.0361<1/25`$, proving GU1.

## 5. Toric spectrum and an explicit family

In the [original toric realization](fourier-tail-of-the-full-toric-operator.md), $`P=\mathop{\rm tr}(W^*S)>0`$ and $`S=D T_{\rm m}`$ up to isometries. Set $`B_*=4^d\sqrt{hL}\,P/D`$. Trace-norm duality and GU1 give
```math
 P\le\|W\|_1\frac{D}{\sqrt{hL}}\,5^{-d},\qquad
 \frac{\mathop{\rm tr}\sqrt{W^*W}}{B_*}\ge(5/4)^d.                 \tag{GU12}
```
This bounds the sum of the singular values from below. Their distribution by rank remains open. A lower bound for $`A`$ restricted specifically to Salem numbers tending to one could coexist with GU1 only by ruling out such a sequence of even trace degrees.

For explicit examples take $`d=2^k`$, $`k\ge1`$, and the integral monic polynomial
```math
 Q_d(t)=2T_d(t/2)-2U_{d-1}(t/2)
```
in the Chebyshev polynomials of the first and second kinds. Writing $`C_d=2T_d(t/2)`$ gives $`C_1=t`$, $`C_{2d}=C_d^2-2`$. Hence $`C_d\equiv t^d\bmod 2`$ and its constant is $`\pm2`$ for these degrees. The second polynomial $`U_{d-1}(t/2)`$ has integral coefficients and is odd. Thus $`Q_d`$ is Eisenstein at two. At $`t=2\cos(j\pi/d)`$ for $`1\le j\le d-1`$ its values are $`2(-1)^j`$, while $`Q_d(-2)=2+2d`$ and $`Q_d(2)=2-2d`$. The intermediate signs give $`d-1`$ distinct roots in $`(-2,2)`$. There is one root above two by monicity.

Let this last root be $`\lambda_d+\lambda_d^{-1}`$, $`\lambda_d>1`$. The quadratic for $`\lambda_d`$ is irreducible over the totally real trace field because its discriminant is negative at each interior conjugate. It gives a Salem number of degree $`2d`$. If $`u=\log\lambda_d`$, the exterior root equation reads $`\sinh u=\tanh(du)`$. At $`\lambda=2`$ the left side is $`3/4`$ and the right exceeds $`3/4`$ for $`d\ge2`$. At $`1+\sqrt2`$ the left side is one and the right is smaller. Consequently
```math
 2<\lambda_d<1+\sqrt2,\qquad \lambda_d\longrightarrow 1+\sqrt2,
 \qquad R\le |Q_d(2)Q_d(-2)|=4(d^2-1).
```
The limit follows since $`d u\ge d\log2`$. GU1 applies along this unbounded sequence of even trace degrees using the actual primitive $`L`$ in each field. The displayed Salem generators themselves have Mahler measures tending to $`1+\sqrt2`$. Lehmer's problem asks whether measures of noncyclotomic integer polynomials can tend to one.

## 6. All joint binary and quaternion coefficients

Let $`\mathcal T`$ be the actual synthesis map on the tensor product of the binary and quaternion class spaces. This allows a separate coefficient for each pair of classes. The orthogonal splitting of its domain into the genus mean and its orthogonal complement gives $`\mathcal T\mathcal T^*=T_{\rm m}T_{\rm m}^*+T_{\rm c}T_{\rm c}^*`$. On the same even-degree source the centered operator already satisfies $`hL\|T_{\rm c}\|^2\le(3/80)^d\exp(o_B(d))`$. Combining GU9–GU11 with this identity gives
```math
 \limsup_{d\to\infty}\bigl(hL\|\mathcal T\|^2\bigr)^{1/d}
 \le \max(0.0361,3/80)=3/80<1/25.                                   \tag{GU13}
```
Thus even the full choice of joint coefficients gives $`hL\|\mathcal T\|^2\le25^{-d}`$ eventually. The identity acts on the common output space and allows the two images to overlap. [Centered estimate AC9 and adjoint identity AC10](all-binary-genus-covariance.md).

The literal geometric cost estimate used the exponential base $`3/(2\pi^3)>1/25`$ before rounding up the sufficient target to $`1/16`$. On fields with sufficiently ramified dyadic places a [smaller finite frame](dyadic-conductor-and-smaller-orthogonal-frame.md) reduces that cost. Subsequent bounds on the entire joint packet exclude the smaller target too, and retain a reciprocal power of the absolute discriminant. [Discriminant-sensitive bounds](discriminant-decay-of-the-full-multiplication-packet.md).

## Written proof and checks

Three independent readers checked the complete saved GU1–GU12 argument at SHA-256 b2b95d309a2afffc002690837822c1ca93ffbd7dfb25ee0c2093b81b7f8e0666. Their checks included the moving Euler estimate, the Fourier coefficient and cusp-width dependencies, probability pooling, trace duality and the explicit family. The height product in Section 3 now has explicit parentheses. The centered-operator consequence uses the previously reviewed AC9–AC10 and the separate check of that addition. The integer Vandermonde comparison and rational ceiling in GU8 were checked directly. Exact polynomial root counts for degrees 2, 4, 8, 16, 32 and 64 provide supplementary checks on the example. Verification is by written proof.
