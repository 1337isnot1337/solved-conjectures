# The delayed scattering intensity in an angular window

Let $`D`$ be the transition matrix of $`y\mapsto xy+B-B'`$ on $`\mathbb F_p`$, where $`x\ne0`$ and $`B,B'`$ are independent fair bits. Delete the row and column of zero to obtain $`K`$. Write $`u_n=D^n(0,0)`$. This is the probability that two independent binary words on $`1,x,\ldots,x^{n-1}`$ have the same endpoint. Put $`E_n=-\ln u_n`$. All spectral sums below count algebraic multiplicities, including for nonnormal matrices.

The single return channel at zero gives two different angular measurements. The undelayed scattering phase has uniformly bounded discrepancy on every arc. After delaying the logarithmic response by $`n`$ steps, the intensity integrated over **any** fixed angular window recovers $`E_n`$ to additive error $`O(\ln(2n))`$. For the second assertion define
```math
 H_n(w)=\mathrm{Tr}\big[D^n(I-wD)^{-1}\big]
          -\mathrm{Tr}\big[K^n(I-wK)^{-1}\big],\qquad
 I_n(A,r)=\frac1a\int_A |H_n(re^{-i\theta})|^2\,\frac{d\theta}{2\pi}.
```
Here $`A`$ is any measurable set of angles of relative measure $`a>0`$. It can depend on the prime, the mark and the full spectrum. For all $`0\le r<1`$ and $`n\ge1`$, let $`M=n/(1-r)+r/(1-r)^2`$. Then
```math
 u_n^2 M^{-2(1-a)/a}\le I_n(A,r)\le M^2 u_n^2.                         \tag{1}
```
In particular $`r=1-1/n`$ gives $`-\tfrac12\ln I_n(A,r)=E_n+O(a^{-1}\ln(2n))`$ at every prime. With any fixed $`0<r<1`$ the aperture loss can be reduced to
```math
 \left|-\tfrac12\ln I_n(A,r)-E_n\right|
          \ll_r \ln(2n)\ln(2/a).                                        \tag{2}
```
The angular integral is a positive observable of a relative resolvent. Its size controls the binary collision probability. It permits eigenvalues at all angles to contribute.

## The undelayed phase

Let $`f_j`$ be the probability that the first positive return to zero is at time $`j`$. With zero as the first coordinate, write $`D=\begin{pmatrix}d&b\\c&K\end{pmatrix}`$. For $`|w|<1`$ the scalar return amplitude and Green function are
```math
 F(w)=\sum_{j\ge1}f_j w^j=w\big[d+w b(I-wK)^{-1}c\big],\qquad
 U(w)=\sum_{j\ge0}u_j w^j=\frac1{1-F(w)}
       =\frac{\det(I-wK)}{\det(I-wD)} .
```
The middle identity follows by splitting at the first return; the determinant identity follows by the scalar Schur complement. Since $`|F(w)|\le |w|<1`$, we have $`\mathrm{Re}\,U(w)>1/2`$. These identities use the physical return channel, which is contractive on the disk. [Exact cofactor for the punctured affine walk](isospectral-binary-affine-walks-with-different-logarithmic-growth.md#which-spectral-moment-detects-the-slow-generator) · [Dyatlov and Zworski, trace and Breit–Wigner formulas in scattering theory, §2.6](https://math.mit.edu/~dyatlov/res/res_final.pdf)

For $`|\beta|<1`$, put $`P_\beta(\theta)=(1-|\beta|^2)/|e^{i\theta}-\beta|^2`$. For an oriented arc $`A=[\theta_0,\theta_1]`$ and $`0\le r<1`$, differentiation of the determinants gives
```math
 \int_A\left[1+\sum_{\lambda\in\mathrm{Spec}(K)}P_{r\lambda}(\theta)
             -\sum_{\mu\in\mathrm{Spec}(D)}P_{r\mu}(\theta)\right]\frac{d\theta}{2\pi}
    =\frac{\arg U(re^{-i\theta_1})-\arg U(re^{-i\theta_0})}{\pi}.       \tag{3}
```
Indeed $`2\,\partial_\theta\arg(1-r\lambda e^{-i\theta})=P_{r\lambda}(\theta)-1`$; the constant in (3) accounts for the deleted dimension. The branch of argument takes values in $`(-\pi/2,\pi/2)`$, so the absolute value of (3) is strictly less than one even for arcs chosen after inspecting the eigenvalues. This bounds the relative count after Poisson smoothing.

## Positive coefficients after a delay

Put $`d_j=\mathrm{Tr}(D^j)-\mathrm{Tr}(K^j)`$. In the open disk $`wU'(w)/U(w)=\sum_{j\ge1}d_j w^j`$. Each coefficient of $`F`$ is nonnegative, and the smallest power is one. Comparing the coefficients of $`\ln U=\sum_{k\ge1}F^k/k`$ and $`U-1=\sum_{k\ge1}F^k`$ gives
```math
             u_j\le d_j\le j u_j\qquad(j\ge1).                           \tag{4}
```
This holds even when $`x^j=1`$. Also $`u_j`$ is nonincreasing, since convolution with an independent bit is a contraction on the squared Euclidean norm of the endpoint law.

Expanding the resolvent shows $`H_n(w)=\sum_{k\ge0}d_{n+k}w^k`$. Thus $`H_n(0)\ge u_n`$, and $`|H_n(w)|\le M u_n`$ on $`|w|\le r`$. Jensen's inequality for $`\ln|H_n|`$ on this circle gives full angular mean at least $`\ln u_n`$; zeros on the circle have integrable logarithms. Upper-bound the mean on the complement of $`A`$ by $`\ln(Mu_n)`$. Exponentiating the resulting mean on $`A`$ and applying the arithmetic–geometric mean inequality gives (1). For $`r=0`$ the assertion follows directly from (4).

For (2), choose fixed radii $`r<r_0<r_1<r_2<1`$ and normalize $`h=H_n/u_n`$. By (4), $`|h(0)|\ge1`$ and $`\sup_{|w|\le r_2}|h(w)|\le C_r n`$. Jensen at $`r_2`$ counts at most $`C_r\ln(2n)`$ zeros in $`|w|\le r_1`$. Choose a radius $`s\in(r_0,r_1)`$ avoiding zeros and divide out the disk-$`s`$ Blaschke factors of all zeros in $`|w|<s`$. The resulting zero-free holomorphic function $`g`$ has boundary modulus at most $`C_r n`$ and $`|g(0)|\ge1`$. Harnack's inequality applied to $`\ln(C_r n/|g|)`$ gives $`\ln|g|\ge-C_r\ln(2n)`$ on $`|w|=r`$, uniformly over $`s`$. Each removed factor of a zero $`\alpha`$ has modulus $`s|w-\alpha|/|s^2-\bar\alpha w|\ge c_r|w-\alpha|`$ there. The relative length of the angles with $`|re^{-i\theta}-\alpha|\le t`$ is at most $`C_r t`$: an arc inside a disk of radius $`t`$ has endpoints at chord distance at most $`2t`$, and the bound is trivial for $`t\ge r/2`$. Integrating $`\min(1,C_r e^{-v}/a)`$ over $`v\ge0`$ bounds the mean negative logarithm of this distance on $`A`$ by $`O_r(\ln(2/a))`$. Sum over the zeros and apply the arithmetic–geometric mean inequality once more. The same upper bound on $`h`$ completes (2).

## Using just the punctured eigenvalues

Let $`q=\mathop{\mathrm{ord}}_p(x)`$ and $`n<q`$. A length-$`j`$ digit word acts on the entire field by an affine map with one fixed point whenever $`q\nmid j`$, hence $`\mathrm{Tr}(D^j)=1`$ at those times. At multiples of $`q`$ the absolute trace difference from one is at most $`p`$. Consequently
```math
 \left|H_n(w)-\left[\frac1{1-w}
       -\sum_{\lambda\in\mathrm{Spec}(K)}\frac{\lambda^n}{1-w\lambda}\right]\right|
 \le \frac{p r^{q-n}}{1-r^q}\qquad (|w|\le r<1).                       \tag{5}
```
The trace formula is valid also for Jordan blocks. At $`n=\lceil C\ln p\rceil`$ and $`q>\sqrt p`$, the error is smaller than every fixed inverse power of $`p`$ at either the moving radius $`1-1/n`$ or a fixed radius in $`(0,1)`$. Since $`u_n\ge1/p`$, replacing $`H_n`$ in (1)–(2) by the bracket in (5) changes the intensity by a relative $`o(1)`$ for every fixed positive aperture. The same relative approximation holds in the moving-aperture regimes below: the lower bounds give a root-mean-square signal at least $`\exp[-O(\ln p)]`$ there.

In particular a fixed power saving for this positive angular intensity at the original width $`C=1/\ln2`$ is equivalent to a fixed power saving for $`u_n`$ on the same high-order marks, with a possible change in exponent. For $`E_n\to\infty`$ the relative logarithmic estimate $`-\tfrac12\ln I_n=(1+o(1))E_n`$ holds at $`r=1-1/n`$ when $`\ln(2n)/a=o(E_n)`$, and at any fixed $`0<r<1`$ when $`\ln(2n)\ln(2/a)=o(E_n)`$. Both are uniform in the placement of the aperture. At high order the every-prime logarithmic-width estimate $`E_n\gg_C n(\ln\ln n/\ln n)^3`$ suffices to choose shrinking apertures in advance. A largest dissociated list of $`m`$ powers gives $`u_n\le2^{-m}`$ by conditioning on the remaining digits in one of the two words. [Unconditional dissociation bound](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## Removing the Abel regulator at the physical boundary

Take $`n=\lceil C\ln p\rceil`$ and $`q>\sqrt p`$. Let $`\rho`$ be the Perron eigenvalue of $`K`$. Subtract the stationary and Perron contributions from the delayed resolvent:
```math
 H_n^\circ(w)=H_n(w)-\frac1{1-w}+\frac{\rho^n}{1-\rho w}.
```
The singularity at $`w=1`$ is removable. With the equilibrium intensity included, the angular estimate holds directly on the unit circle, uniformly over measurable apertures:
```math
 -\frac12\ln\!\left[p^{-2}+
       \frac1a\int_A|H_n^\circ(e^{-i\theta})|^2\frac{d\theta}{2\pi}\right]
      =E_n+O_C\!\left(\frac{\ln(2n)}a\right).                           \tag{6}
```
The same estimate holds without $`p^{-2}`$ if $`u_n\ge2n/p`$, in particular when $`E_n=o(\ln p)`$. After subtraction the non-Perron punctured eigenvalues suffice to evaluate the intensity to relative $`o(1)`$ for fixed apertures and also when $`\ln(2n)/a=o(E_n)`$.

Write $`Q=\ln p`$, $`D_0`$ for the restriction to nonconstant Fourier characters, $`v_j=u_j-1/p`$ and $`V(w)=\sum_{j\ge0}v_jw^j`$. There is an integer $`T`$ between $`Q`$ and $`O(Q(\ln Q)^B)`$ for an absolute $`B`$ with $`\|D_0^T\|\le1/2`$. Indeed its norm is the maximum nontrivial product of $`T`$ squared cosines, bounded by the ordinary binary walk's relative pointwise mixing estimate. Increasing $`T`$ preserves the norm bound. For $`1\le j\le T`$, the short-return estimate for the distinct powers gives $`0\le v_j\ll j^{-3/2}`$. For $`k\ge1`$ and $`0\le i<T`$, $`v_{kT+i}\le2^{1-k}v_T`$ by retaining the first $`T`$ weights in the nonconstant Fourier sum. Hence throughout $`|w|\le1+c/T`$ for a sufficiently small absolute $`c>0`$,
```math
                     |V(w)|\ll1,\qquad |V'(w)|\ll\sqrt T .
```
The derivative sum through $`T`$ costs $`O(\sum_{1\le j\le T}j^{-1/2})`$ and the later blocks cost $`O(T^2v_T)`$. [Short returns at high order](what-the-leading-eigenvalue-remembers-after-deleting-one-affine-state.md#a-uniform-tail-for-the-return-probabilities) · [Relative pointwise mixing](how-much-information-the-next-binary-power-adds.md#pointwise-mixing-and-the-effect-of-a-linear-order-cutoff)

In the unit disk $`V(w)=U(w)-1/[p(1-w)]`$, so $`\mathrm{Re}\,V(w)\ge1/4`$ when $`|1-w|\ge4/p`$. Within $`4/p`$ of one use $`V(1)\ge v_0+v_1>1`$ and the derivative bound. Radial extension by $`c/T`$ then gives $`\mathrm{Re}\,V\ge1/8`$ on the enlarged disk for large $`p`$. Now $`J(w)=(1-w)U(w)=1/p+(1-w)V(w)`$. Outside $`|1-w|<16/p`$ it has no zero in that disk; on the boundary of the small circle Rouché gives exactly one zero inside. It is a simple real zero $`w_0>1`$ since $`J(1)>0`$ and $`J(1+2/p)<0`$. Also $`\det(I-wD_0)\ne0`$ throughout the enlarged disk by the block norm bound. The determinant formula for $`J`$ and Perron–Frobenius therefore identify $`w_0=1/\rho`$. Its equation gives $`1-\rho\le w_0-1=1/[pV(w_0)]\le1/p`$. Every other punctured eigenvalue has modulus less than $`(1+c/T)^{-1}`$.

The normalized cofactor $`B(w)=J(w)/(1-\rho w)`$ is holomorphic and zero-free on this disk, with $`B(0)=1`$. On the outer circle $`|1-w|\ge c/T`$ and $`|1-\rho w|\gg|1-w|`$, so $`|B|\ll1`$ there and inside. For the analytic logarithm vanishing at zero we get $`|[w^j]\ln B|\ll(1+c/T)^{-j}`$: the nonconstant coefficients are twice the Fourier coefficients of its real part on the outer circle after radial scaling, and this real part has bounded positive part and mean zero. Since $`j[w^j]\ln B=d_j-1+\rho^j`$, for $`j\ge n`$ we have
```math
          |d_j-1+\rho^j|\ll j e^{-c'j/T},\qquad
          |d_j-1+\rho^j|\le 2j u_n .
```
The second inequality follows from (4), $`1-\rho^j\le j/p`$ and $`u_n\ge1/p`$. Sum that bound up to $`C_3 TQ`$ for a sufficiently large absolute $`C_3`$, then use exponential decay in the tail. The resulting upper bound on $`|H_n^\circ|`$ is $`O((TQ)^2u_n)`$ throughout the closed unit disk. If $`u_n\ge2n/p`$, the constant term $`d_n-1+\rho^n`$ is at least $`u_n/2`$ and the Jensen argument for (1) applies on the boundary. For $`u_n<2n/p`$ the added equilibrium intensity is already at least $`u_n^2/(4n^2)`$. This proves (6).

Finally the entire centered full-matrix contribution on $`|w|=1`$ is at most $`p\sum_{k\ge1}2^{-\lfloor kq/T\rfloor}`$. Only times $`kq`$ can contribute, and $`|\mathrm{Tr}(D_0^{kq})|\le p\|D_0^{kq}\|`$. Thus the negative of the non-Perron sum $`\sum_{\lambda\ne\rho}\lambda^n/(1-w\lambda)`$ reproduces $`H_n^\circ`$ uniformly up to an error smaller than every fixed inverse power of $`p`$.
