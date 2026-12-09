# Dyadic collision losses add above the terminal prediction bound

Let $`\alpha`$ be an algebraic integer unit, $`d=[\mathbb Q(\alpha):\mathbb Q]`$, and $`\beta_j=\alpha^{2^j}`$. Put $`O_j=\mathbb Z[\beta_j]`$, $`\delta_j=\deg\beta_j`$, $`e_j=d/\delta_j`$ and $`r_j=2^j/e_j`$. Call $`j`$ a same-degree step if $`\delta_{j+1}=\delta_j`$. Otherwise $`\delta_{j+1}=\delta_j/2`$ and $`e_{j+1}=2e_j`$. The $`r_j`$ double precisely at the same-degree steps. Fix $`J`$, let $`R=r_J`$ and take the original width $`M=2dR=2^{J+1}\delta_J`$. Write $`E_M(\alpha)`$ for minus the log of the fair binary collision probability, and $`b(t)=-\ln[4^{-t}\binom{2t}{t}]`$ for positive integers. Let $`U_{r,w}(\beta)`$ be the zero probability of a sum on $`1,\beta,\ldots,\beta^{w-1}`$ with independent signed binomial digits distributed as $`\mathrm{Bin}(2r,1/2)-r`$.

At a same-degree step the finite additive quotient $`Q_j=O_j/O_{j+1}`$ has invariant factors $`m_{1,j}\mid\cdots\mid m_{\delta_j,j}`$, including ones. Put $`t_j=\dim_{\mathbb F_2}(Q_j/2Q_j)`$. For an absolute constant $`C`$ set $`c_R=\min(1,C/\sqrt R)`$ and $`\phi_R(t)=t-\ln[1+c_R(e^t-1)]`$ for $`t\ge0`$. Thus $`\phi_R(0)=0`$. For sufficiently large $`R`$ one has $`\phi_R(\ln m)\gg\min(\ln m,\ln R)`$ uniformly for integers $`m\ge2`$. Let $`\mathcal J=\{0\le j\lt J:\delta_{j+1}=\delta_j\}`$. Then

```math
 E_M(\alpha)\ge e_J[-\ln U_{R,2\delta_J}(\beta_J)]
                   +\sum_{j\in\mathcal J}e_j A_j,\qquad
 A_j=\max\left\{\sum_{i=1}^{\delta_j}\phi_R(\ln m_{i,j}),
          \ t_j\ln\frac{2}{1+2^{-R}}\right\}.                         \tag{1}
```

The terminal term, including $`e_J`$, is at least $`d\,b(2R)`$, the exact collision entropy of distributing the $`M`$ sites equally over a repeated basis. If the binomial prediction bound at the terminal width $`2\delta_J`$ exceeds this benchmark after scaling by $`e_J`$, (1) retains that excess together with every same-degree contribution. [Binomial prediction estimate](how-prediction-lengths-add-fair-binary-entropy-on-the-original-power-sites.md#original-bits-binomial-ratios-and-prediction-lengths).

## The exact split and an estimate for the common endpoint

To split at $`\beta`$ with current width $`2w`$, let $`L=\mathbb Z[\beta^2]`$ and let $`\nu`$ be the native even-lane distribution for $`w`$ independent signed binomial digits of parameter $`r`$. Extend measures by zero to the containing order. At a degree drop $`L`$ and $`\beta L`$ are independent over $`\mathbb Q`$, so $`U_{r,2w}(\beta)=U_{r,w}(\beta^2)^2`$. At a same-degree step put $`\pi(z)=\nu(z)^2/\sum_y\nu(y)^2`$. Symmetry and binomial convolution give $`\sum_y\nu(y)^2=U_{2r,w}(\beta^2)`$. Splitting the native sum gives the exact identity

```math
 U_{r,2w}(\beta)=U_{2r,w}(\beta^2)\,a,\qquad
 a=\sum_z\sqrt{\pi(z)\pi(\beta^{-1}z)}.                               \tag{2}
```

Here $`a`$ is the Hellinger affinity of the two displayed laws. Put $`S=L\cap\beta L`$. Since $`\beta^2L=L`$, multiplication by $`\beta`$ permutes $`S`$. Cauchy–Schwarz gives $`a\le\pi(S)`$. Multiplication by $`\beta`$ induces $`L/S\simeq Q_j`$ because $`\mathbb Z[\beta]=L+\beta L`$ and $`\beta^{-1}L=\beta L`$.

For any additive character $`\chi:L\to\mathbb R/\mathbb Z`$ put $`t_i=\chi(\beta^{2i})`$ for $`0\le i\lt w`$. Then

```math
 0\le\widehat\pi(\chi)\le\prod_{i=0}^{w-1}g_r(t_i),\qquad
 g_r(t)=\cos^{4r}(\pi t/2)+\sin^{4r}(\pi t/2).                       \tag{3}
```

Indeed $`\widehat\nu(\theta)=\prod_i\cos^{2r}(\pi\theta(\beta^{2i}))`$ is nonnegative. The Fourier transform of $`\nu^2`$ at $`\chi`$ integrates $`\widehat\nu(\theta-\chi/2)\widehat\nu(\theta+\chi/2)`$ over the character torus, with any choice of half-character. The normalizing denominator for $`\pi`$ is $`\int\widehat\nu^2`$. Put $`v=\pi\theta(\beta^{2i})`$ and $`B=\pi(\chi/2)(\beta^{2i})`$ using real lifts. The factor at this site has the bound

```math
 |\cos^2 B\cos^2 v-\sin^2 B\sin^2 v|^{2r}
       \le\cos^{4r}B\cos^{4r}v+\sin^{4r}B\sin^{4r}v .
```

After expanding the product, each integral of the $`v`$-factors is at most $`\int\widehat\nu^2`$. The factors are $`\cos^{4r}`$ at sitewise phase shifts of zero or $`1/2`$. Their unshifted Fourier coefficients are nonnegative. Expansion and integration on the native torus select terms indexed by integral relations, and the shifts only multiply these terms by phases. The triangle inequality applies even when the chosen sitewise shifts do not arise from a common torus translation. Summing their coefficients gives (3), independently of the lifts since $`g_r`$ is $`1`$-periodic. We also have

```math
 g_r(t)\le[1-\tfrac12\sin^2(\pi t)]^r
        \le\exp\big(-2r\min_{n\in\mathbb Z}|t-n|^2\big),\qquad
 g_r(1/2)=2^{1-2r}.
```

## Charging the finite quotients at the same precision

At a same-degree $`j`$ use (2) with $`r=r_j`$, $`w=M/2^{j+1}`$ and $`L=O_{j+1}`$. Every block of $`\delta_j`$ consecutive even-lane powers forms a lattice basis, since $`\beta_j^2`$ is a unit of degree $`\delta_j=\delta_{j+1}`$. There are exactly $`b=w/\delta_j=R/r`$ such blocks. Fourier inversion and (3) bound $`\pi(S)`$ by the average of $`\prod_i g_r(t_i)`$ over uniform characters of $`L/S`$. Hölder across the $`b`$ blocks raises each basis product to the power $`b`$. The bounds below hold on each basis, hence on the product of their $`1/b`$ powers. The parameter $`rb=R`$ is the same at every step.

First use the quotient $`(L/S)/2(L/S)`$. Choose $`t_j`$ basis sites in each block whose images form an $`\mathbb F_2`$-basis of this quotient. Discard the remaining factors, which are at most one. At the selected sites a uniform character takes independent uniform values in $`\{0,1/2\}`$. The resulting return bound is at most $`[(1+2^{(1-2r)b})/2]^{t_j}\le[(1+2^{-R})/2]^{t_j}`$. This bounds $`\pi(S)`$ because vanishing in $`L/S`$ requires vanishing in its quotient.

For the full quotient $`Q=L/S`$, the phases on a basis identify its dual with a finite subgroup of $`(\mathbb R/\mathbb Z)^{\delta_j}`$. Expose the coordinates in order. Given the preceding coordinates, the next one is uniform on a coset of a cyclic group of size $`a_i`$ independent of the fiber, and $`\prod_i a_i=|Q|`$. For $`a\ge2`$ the expectation on an $`a`$-point coset is at most $`1/a+C_1/\sqrt R`$. Indeed the test is at most $`\exp(-2R\min_{n\in\mathbb Z}|t-n|^2)`$, and a uniform shifted $`a`$-point grid puts mass at most $`1/a+2s`$ within distance $`s`$ of zero. Integrate over Gaussian level sets. Taking also the upper bound one, the result is at most $`[1+c_R(a-1)]/a`$ for $`C\ge2C_1`$. At $`a=1`$ the same expression is one. Conditioning successively from the last coordinate bounds the basis average by $`\exp[-\sum_i\phi_R(\ln a_i)]`$.

The decreasing log invariant factors $`\ln m_{i,j}`$ majorize the decreasing rearrangement of $`\ln a_i`$. Let $`H_i`$ be the subgroup of dual elements whose first $`i`$ coordinates vanish. Each $`H_{i-1}/H_i`$ is cyclic of order $`a_i`$. For any $`k`$ indices choose in $`H_{i-1}`$ a lift of a generator of that quotient. These elements generate a subgroup of order at least the product of the $`k`$ chosen $`a_i`$. Project onto the earliest selected coordinate and retain the subgroup generated by later lifts in its kernel, then repeat. Every $`k`$-generated subgroup of the dual has order at most the product of its $`k`$ largest invariant factors. Indeed, prime by prime, the number of subgroup factors of order at least $`p^t`$ is at most $`k`$ and at most the ambient number. The order-$`p`$ torsion of $`p^{t-1}`$ times the subgroup embeds into that of $`p^{t-1}`$ times the ambient group. Multiply over primes. Equality for all coordinates follows from the total order. Concavity now gives $`\sum_i\phi_R(\ln a_i)\ge\sum_i\phi_R(\ln m_{i,j})`$. For $`2\le m\le R^{1/4}`$ the difference $`\ln m-\phi_R(\ln m)`$ is at most $`Cm/\sqrt R=o(1)`$. For $`m\ge R^{1/4}`$ use monotonicity and the value there. This proves the asserted bound on $`\phi_R`$ and both estimates in $`A_j`$.

At each level multiply the negative logarithm in the split by $`e_j`$. At a degree drop $`e_{j+1}=2e_j`$ and $`r_{j+1}=r_j`$, so exact factorization cancels the entropy terms between levels. At a same-degree step $`e_{j+1}=e_j`$ and $`r_{j+1}=2r_j`$, leaving precisely $`e_j(-\ln a)\ge e_j A_j`$. The terminal width is $`2\delta_J`$ and the initial stacking parameter is one. This proves (1).

The two terminal consecutive $`\delta_J`$-site bases differ by a lattice automorphism, so Hölder gives $`U_{R,2\delta_J}(\beta_J)\le[4^{-2R}\binom{4R}{2R}]^{\delta_J}`$. Hence the exact terminal term in (1) is at least $`d\,b(2R)`$. If $`s_i`$ are the QR lengths of the first $`\delta_J`$ shifts of the minimal polynomial of $`\beta_J`$, the same terminal term also has the lower bound

```math
 e_J\left[2\delta_J b(R)-\sum_{i=1}^{\delta_J}\ln D_G(\tau_R/s_i)\right],
 \qquad \tau_R^2=(R+1/2)/2,\qquad D_G(s)=\sum_{z\in\mathbb Z}e^{-z^2/(2s^2)} .
```

Expand the actual binomial digits, bound their ratios to the zero coefficient, and sum the integral cofactor lattice. One may take the maximum of this lower bound and $`d\,b(2R)`$ in addition to all same-degree contributions. [Binomial ratios and the terminal QR calculation](how-prediction-lengths-add-fair-binary-entropy-on-the-original-power-sites.md#original-bits-binomial-ratios-and-prediction-lengths).

## A necessary joint condition at the original prime

Suppose $`x`$ has order greater than $`\sqrt p`$, $`N=\lceil\log_2 p\rceil`$ and $`E=E_N(x)`$. At sufficiently large $`p`$ with $`h=E/N`$ sufficiently small, let $`E^*=E+C d_D\epsilon(h)`$ for the full plateau polynomial $`D`$ of degree $`d_D`$ and its mask transfer error, where $`\epsilon(h)=\exp[-c\exp(c'/h)]`$. Take $`\alpha`$ to be a root of a marked nontorsion irreducible factor, put $`d=\deg\alpha`$ and $`u=N/d`$. The largest dyadic $`R\le u/2`$ satisfies $`u/4\lt R\le u/2`$. There is a $`J`$ with $`r_J=R`$ because the $`r_j`$ increase by factors one or two and tend to infinity. Use its last occurrence if applying the terminal determinant comparison. The physical width is $`M=2dR\le N`$, so projection gives $`E^*\ge E_M(\alpha)`$. All costs at all scales in (1) pay this single transfer error. [Original degree ceiling and transfer](which-power-relations-can-approach-the-degree-ceiling-at-a-slow-prime.md).

Put $`s=\log_2 R`$, the number of same-degree steps before $`J`$, and let $`\Theta=s^{-1}\sum_{j\in\mathcal J}t_j/\delta_j`$. Then

```math
 \frac{E^*}{d}\ge b(2R)+\Theta\log_2(R)\ln\frac{2}{1+2^{-R}}.        \tag{4}
```

This adds the quotient ranks to the exact repeated-basis benchmark. If $`\Theta\ge\theta>0`$, then as $`h\to0`$,

```math
 d\le[1/2+\theta-o(1)]^{-1}\frac{E}{\ln(1/h)} .
```

Indeed $`u\gg\ln(2+1/h)/h`$, $`E^*/E=1+O(\epsilon(h)/\ln(2+1/h))`$, and $`b(2R)=\frac12\ln R+O(1)`$. The estimate concerns the chosen factor degree. If every power in the chain preserves degree, each $`t_j`$ is the codimension of the Frobenius image in $`O_0/2O_0`$, by preservation of the reduced characteristic polynomial. In that case $`\Theta`$ is this codimension divided by $`d`$. For reduced $`O_0/2O_0`$ the extra rank at two vanishes, and (1) still tests the full finite quotients. [Frobenius quotient and its dimension](frobenius-reserves-on-the-original-binary-power-sites.md#a-quotient-that-detects-the-sites-outside-one-stride).

Conversely, if $`d\sim2E/\ln(1/h)`$, then $`\ln u\sim\ln(1/h)`$, $`E^*/d=(1/2+o(1))\ln u`$ and $`b(2R)=(1/2+o(1))\ln u`$. Consequently

```math
 \frac1s\sum_{j\in\mathcal J}\frac1{\delta_j}
        \sum_{i=1}^{\delta_j}\min(\ln m_{i,j},\ln R)\ \longrightarrow\ 0. \tag{5}
```

The corresponding average of the exact losses $`(-\ln a_j)/\delta_j`$ also tends to zero by (2) and the terminal lower bound. Each loss occurs once in the same original collision probability. Thus (5) restricts how concentrated terminal prediction lengths can coexist with changes of the power order throughout the dyadic chain. A uniform lower bound that would exclude this behavior for all nontorsion sources remains open.

## Which mod-two multiplicities must disappear before the degree ceiling

Factor the reduction of the original minimal polynomial $`P`$ over $`\mathbb F_2`$ as $`\overline P=\prod_f f^{a_f}=Q^{E_2}`$, with $`f`$ distinct and monic irreducible. Here $`E_2=2^{\min_f v_2(a_f)}`$ is the largest power of two dividing every multiplicity. Set $`q_0=\deg Q=d/E_2`$ and

```math
 \gamma=\frac{\deg\gcd(Q,Q')}{2q_0},\qquad
 \theta_R=\frac{\ln[2/(1+2^{-R})]}{\ln 2}.
```

The derivative is taken over $`\mathbb F_2`$. For each effective dyadic stride $`r`$ let $`e(r)`$ be the field index at the last occurrence of $`r_j=r`$, immediately before the same-degree step. Let $`r_*`$ be the first $`r`$ with $`e(r)=E_2`$, or infinity if this never happens. At width $`M=2dR`$ with $`R\ge2`$ dyadic and $`v=\min(R,r_*)`$, (1) gives

```math
 \frac{E_M(\alpha)}{d}\ge b(2R)+
 \theta_R\left[\frac12\ln v+\gamma\ln(R/v)\right].                     \tag{6}
```

At a same-degree step put $`\beta=\beta_j`$, $`e=e_j`$ and $`\delta=\delta_j=d/e`$. The full characteristic polynomial of this power, reduced modulo two, equals $`\overline P`$ since raising to the power $`2^j`$ permutes each original Frobenius orbit of residue roots with its multiplicity. That characteristic polynomial also equals $`P_j^e`$ for $`P_j`$ the minimal polynomial of $`\beta`$. Hence $`e`$ divides every $`a_f`$ and, being a power of two, divides $`E_2`$. In $`O_j/2O_j=\mathbb F_2[T]/\overline{P_j}`$ the image of $`O_{j+1}`$ is the image of squaring, since this is exactly the subalgebra generated by $`T^2`$. The kernel of squaring on the full algebra consists of the polynomial classes divisible by $`\prod_f f^{\lceil a_f/(2e)\rceil}`$. The dimension of the kernel equals the codimension of the image. Since $`Q_j/2Q_j=O_j/(O_{j+1}+2O_j)`$, we obtain

```math
 t_j=\sum_f\deg(f)\left\lfloor\frac{a_f}{2e}\right\rfloor .
```

If $`e<E_2`$ then every $`a_f/e`$ is even, so $`t_j=\delta/2`$. Once $`e=E_2`$, no later square can lower the field degree because the resulting field index would exceed $`E_2`$. For that index $`t_j/\delta=\gamma`$. Indeed an irreducible factor of even multiplicity $`m`$ in $`Q`$ contributes $`m`$ copies to $`\gcd(Q,Q')`$. One of odd multiplicity contributes $`m-1`$, since irreducibles over finite fields are separable. In each case its multiplicity in the gcd is $`2\lfloor m/2\rfloor`$. Thus the normalized ranks are $`1/2`$ before $`r_*`$ and $`\gamma`$ thereafter. Summing their mod-two terms in (1) counts each dyadic $`1\le r<R`$ once and gives (6) on the original $`M`$ sites.

At a slow high-order field multiplier take $`u=N/d`$, choose the largest dyadic $`R\le u/2`$ and use $`E_N(x)+C\min(M,\deg D)\varepsilon(h)\ge E_M(\alpha)`$. If $`h\to0`$ and $`d\sim2E_N(x)/\ln(1/h)`$, then $`E^*/d=(1/2+o(1))\ln u`$, $`R\asymp u\to\infty`$ and $`b(2R)=(1/2)\ln u+O(1)`$. The bracket in (6) is at least $`\gamma\ln R`$ and at least $`(1/2)\ln v`$. As $`\theta_R\to1`$, it follows that $`\gamma=o(1)`$ and $`\ln\min(R,r_*)=o(\ln R)`$. Eventually the maximal common multiplicity $`E_2`$ is attained at an effective stride $`r_*=u^{o(1)}`$. Starting at the physical power $`r_*E_2`$, all subsequent dyadic powers have field degree $`d/E_2`$, and $`\deg\gcd(Q,Q')=o(\deg Q)`$. If the index has not reached $`E_2`$ at any charged stride, (6) instead gives $`E^*/d\ge(1-o(1))\ln u`$ as $`u\to\infty`$. Initial squarefreeness modulo two gives $`E_2=1`$ and $`\gamma=0`$, leaving the required gain open in this class.
