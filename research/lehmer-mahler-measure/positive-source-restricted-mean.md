# Positive holomorphic extension with a uniform restricted mean

**Partial research (2026-11-30).** In reciprocal degree
$`2d\ge10`$ and every positive compact weight, a rational
positive auxiliary lattice gives a holomorphic source extension
whose restricted harmonic projection is the original theta
lift. Its restricted constant component satisfies
$`16\|f\|_{\rm Pet}/\sqrt{d-2}`$, independently of the field,
discriminant module and marked level.

The construction extends the
[Salem holomorphic source](positive-auxiliary-holomorphic-source.md)
by allowing a positive rational auxiliary lattice. It does not
identify that general lattice with an $`F`$-ternary arithmetic
curve. The nonconstant geometric restriction and the Cartan
period remain uncontrolled.

## 1. A positive auxiliary choice in every signature

Let $`L_E=\mathcal O_E`$ be the original reciprocal trace
lattice, with $`Q_E=B_E/2`$, signature $`(p,q)`$,
$`p+q=2d`$, $`p\ge q\ge1`$, $`d\ge5`$, and
$`k=d-q\ge1`$. Let $`Y_E`$ be the quotient for the full
integral orthogonal stabilizer intersected with the chosen real
identity component, with probability Haar.
Average the finite $`E`$-vector over $`O(A_E)`$, where
$`A_E=L_E^\vee/L_E`$. This ensures descent of the kernel
and invariant source pairings.

Choose a positive rank-$`d`$ Euclidean lattice $`\Lambda`$,
with

```math
 Q_A(x)=|x|^2,\qquad
 \langle\Lambda,\Lambda\rangle\subset\mathbb Z,\qquad
 \min_{\ell\ne0}|\ell|^2\ge d,\qquad
 \mathop{\mathrm{covol}}(\Lambda)=c_A.
```

In Salem signature, $`\mathcal O_F`$ with
$`Q_A(u)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(u^2)`$
has $`c_A=\sqrt{D_F}`$. In every reciprocal signature,
one may instead use $`\mathbb Z^d`$ with
$`Q_A(u)=d\sum_i u_i^2`$, giving $`c_A=d^{d/2}`$.
This is positive regardless of the complex places of $`F`$;
no $`F`$-ternary realization is asserted for this choice.

Put $`L_C=L_E\perp\Lambda`$, $`k_A=d/2`$ and
$`k_C=k+d/2`$. Retain the saved $`B=2Q`$ and finite-Weil
normalization. The full auxiliary theta vector is holomorphic,
using the metaplectic interpretation when needed.
Since $`\Lambda/2\subset\Lambda_B^\vee`$,
[AC3](positive-auxiliary-theta-contraction.md#2-a-positive-identity-throughout-the-upper-half-plane)
gives

```math
 \begin{aligned}
 w_A(u+iv)&:=v^{d/2}\|\Theta_A(u+iv)\|^2
 \\ &=c_A\sum_{\ell,w\in\Lambda}
       \exp\!\left[-\pi\left(v|\ell|^2+
                         \frac{|w-u\ell|^2}{ v}\right)\right]
 \ge c_A.
 \end{aligned}
 \tag{PM1}
```

All Hermitian products below are linear in the first slot.

## 2. Holomorphic adjunction and its geometric domain

On holomorphic Petersson cusp spaces define

```math
 T:S_k(\rho_E)\longrightarrow
      S_{k_C}(\rho_E\otimes\rho_A),\qquad
 Tg=g\otimes\Theta_A.
```

The cusp factor decays exponentially and the positive theta
factor has polynomial growth, so $`T`$ preserves cuspidality.
PM1 implies $`T^*T\ge c_AI`$. For an $`O(A_E)`$-invariant
$`f\in S_k(\rho_E)`$, set

```math
 \begin{aligned}
 g_f&=(T^*T)^{-1}f,\qquad h_f=Tg_f,
 \\ T^*h_f&=f,\qquad
 \|h_f\|_{\rm Pet}^2\le c_A^{-1}\|f\|_{\rm Pet}^2.
 \end{aligned}
 \tag{PM2}
```

This is the adjoint between holomorphic Petersson spaces,
not pointwise contraction. It commutes with $`O(A_E)`$,
so $`g_f`$ and $`h_f`$ have the required
$`O(A_E)`$ and $`O(A_E)\otimes1`$ invariance.
On $`C`$ choose the finite source-fixing level. It contains
the embedded full integral $`E`$ stabilizer and every integral
norm-one unit. Its index is not bounded here.

For invariant $`h\in S_{k_C}(\rho_E\otimes\rho_A)`$, define

```math
 \begin{aligned}
 G_h(Z)&=\mathcal B_Ch(Z\perp Z_A)
 \\ &=\int_{\mathcal F}
       \langle\Theta_E(\tau,Z)\otimes\Theta_A(\tau),h(\tau)\rangle
                          v^{k_C}\,\frac{du\,dv}{v^2}.
 \end{aligned}
 \tag{PM3}
```

This is an actual function in $`L^2(Y_E)`$.
[AS4 and its graph-domain argument](all-signature-theta-channel.md#2-square-integrability-from-the-genus-two-convergence-criterion)
and [AS7](all-signature-theta-channel.md#3-exact-scaling-of-the-null-contributions)
give a polynomial-in-$`v`$ $`L^2`$ bound for the full
$`E`$ theta vector on $`v\ge v_0=\sqrt3/2`$.
The positive auxiliary theta is bounded there for a fixed
lattice, while $`h`$ decays exponentially. Minkowski gives
$`L^2`$ convergence, and local Gaussian domination identifies
the pointwise representative. Every fixed geometric derivative
has the same domain justification, using AS4 and the saved
compact convolution cutoffs. This argument is qualitative;
it gives no admissible quantitative restriction norm.

The lift $`\mathcal B_Ef`$ lies in the geometric Laplacian
domain and has eigenvalue $`\lambda=q(p-2)`$.
Indeed integrate the [kernel identity AS3](all-signature-theta-channel.md#1-setup-and-the-geometric-kernel-identity)
against a holomorphic cusp source; its modular boundary terms
vanish, and AS4 controls the geometric derivatives.
The harmonic theta pairing is holomorphic and cuspidal by
[AS8](all-signature-theta-channel.md#4-the-harmonic-lift-in-weights-zero-one-and-higher)
and the [weight-one refinement](low-weight-theta-norm.md#1-the-weight-one-harmonic-pairing-is-cuspidal).
For every $`\lambda`$ eigenfunction $`\varphi`$,

```math
 \langle G_h,\varphi\rangle
 =\langle TH_\varphi,h\rangle
 =\langle H_\varphi,T^*h\rangle
 =\langle\mathcal B_E(T^*h),\varphi\rangle.
```

Thus, for the full $`L^2`$ eigenprojection,

```math
                         \Pi_\lambda G_{h_f}=\mathcal B_Ef.
 \tag{PM4}
```

Both sides are antilinear in $`f`$, and zero lifts are
allowed. The [positive shell projection in weight zero](all-signature-theta-channel.md#5-exact-positive-shell-coefficient-in-every-covered-signature)
already vanishes; PM2 is asserted only for $`k\ge1`$.

The ambient $`C`$ mean of $`\mathcal B_Ch_f`$ is zero:
the convergent genus-one Eisenstein mean unfolds against the
zero unipotent constant term of the genuine cusp source.
This does not force the restricted mean on $`Y_E`$ to vanish.

## 3. A normalized vector Eisenstein envelope

Write $`\mathcal E_E(\tau)=\int_{Y_E}\Theta_E(\tau,Z)\,dm_E(Z)`$.
Probability Siegel--Weil and the saved component equality give

```math
 \mathcal E_E(\tau)
 =\sum_{\gamma\in\Gamma_\infty\backslash SL_2(\mathbb Z)}
                     (v^{q/2}e_0)|_{k,\rho_E}\gamma.
 \tag{PM5}
```

Here $`\Gamma_\infty`$ includes the rational center, so the
identity term has coefficient one. The compatible metaplectic
description gives the same formula. Finite coset transport is
unitary, and a term with bottom row $`(c,j)`$ has norm

```math
                          v^{q/2}|c\tau+j|^{-d},
```

because $`q+k=d`$. Nonidentity representatives have
$`c\ge1`$ and $`\gcd(c,j)=1`$; upper bounds may discard
the gcd restriction. This is the absolutely convergent
genus-one series at $`s=d-1`$, with the
[probability mean convention](centered-noncuspidal-theta-lift.md#2-the-closed-orbit-is-the-product-of-the-means)
and [component equality](orthogonal-haar-mean.md#4-characters-of-the-real-genus-components)
already proved. No discriminant-module dimension factor occurs.

Partition the standard modular domain into
$`\mathcal F_0=\{\tau\in\mathcal F:v\le1\}`$ and
$`\mathcal F_1=\{|u|\le1/2,\ v\ge1\}`$. Then

```math
 \begin{aligned}
 \|\mathcal E_E(u+iv)\|
       &\le5v^{q/2}&&(\tau\in\mathcal F_0),
 \\ \|\mathcal E_E(u+iv)-v^{q/2}e_0\|
       &\le4v^{q/2+1-d}&&(\tau\in\mathcal F_1).
 \end{aligned}
 \tag{PM6}
```

To check the constants, every primitive $`|c\tau+j|\ge1`$
on $`\mathcal F`$, so $`d\ge5`$ reduces the compact bound
to power five. For $`c=1`$, the terms $`j=0,\pm1`$
contribute at most three; the others contribute at most

```math
 2\left((3/2)^{-5}+\tfrac14(3/2)^{-4}\right)=\frac{88}{243}.
```

For $`c\ge2`$, isolate the two terms adjacent to the maximum
and bound the remaining monotone tails by integrals:

```math
 \begin{aligned}
 \sum_j\bigl((cv)^2+(cu+j)^2\bigr)^{-d/2}
 &\le2(cv)^{-d}+\beta_d(cv)^{1-d},
 \\ \beta_d&=
 \frac{\sqrt\pi\,\Gamma((d-1)/2)}{\Gamma(d/2)}
 \le\frac43.
 \end{aligned}
```

Using $`v\ge v_0`$, $`d=5`$,
$`\zeta(5)-1\le3/64`$ and $`\zeta(4)-1\le5/48`$,
the $`c\ge2`$ contribution is at most
$`1/(3\sqrt3)+20/81`$. The nonidentity sum is less than
four, proving the compact bound. On $`v\ge1`$, the same
shifted estimate gives

```math
 \sum_{c,j}|c\tau+j|^{-d}
 \le\bigl(2\zeta(d)+\beta_d\zeta(d-1)\bigr)v^{1-d}
 \lt4v^{1-d},
```

using $`\zeta(5)\le67/64`$ and $`\zeta(4)\le53/48`$.
This proves the second bound in PM6.

## 4. Retaining the entire auxiliary zero row

Let

```math
 \theta_\Lambda(t)=\sum_{\ell\in\Lambda}e^{-\pi t|\ell|^2},
 \qquad w_0(v)=c_A\theta_\Lambda(1/v).
```

Keep $`\ell=0`$ in PM1. A shifted Gaussian lattice sum is
at most its unshifted sum, by Poisson summation with positive
Fourier coefficients. Therefore

```math
 0\le w_A(u+iv)-w_0(v)
             \le w_0(v)\bigl(\theta_\Lambda(v)-1\bigr).
 \tag{PM7}
```

The [packing estimate SD2](auxiliary-sobolev-contraction.md#1-the-retained-zero-row-of-the-positive-identity)
uses exactly the rank-$`d`$ minimum $`|\ell|^2\ge d`$,
so $`\theta_\Lambda(v)\le4/3`$ for $`v\ge v_0`$.
The same annular proof gives

```math
 \delta_d(v):=\theta_\Lambda(v)-1
                \le2(5e^{-\pi v})^d\qquad(v\ge1).
```

Poisson scaling gives
$`\theta_\Lambda(1/v)\le v^{d/2}\theta_\Lambda(1)`$
for $`v\ge1`$. Hence

```math
 \begin{aligned}
 w_A&\le\frac{16}{9}c_A
                         &&(v_0\le v\le1),
 \\ w_A&\le\frac{16}{9}c_Av^{d/2},
 \qquad w_0\le\frac43c_Av^{d/2}
                         &&(v\ge1).
 \end{aligned}
 \tag{PM8}
```

The compact bound has no factor $`v^{d/2}`$, consistent
with $`w_A\ge c_A`$ when $`v<1`$.

## 5. A uniform bound for the restricted constant component

For invariant holomorphic cusp $`g`$ and $`h=Tg`$,
Fubini in PM3 gives

```math
 M(g):=\int_{Y_E}G_{Tg}\,dm_E
   =\int_{\mathcal F}\langle\mathcal E_E(\tau),g(\tau)\rangle
                        w_A(\tau)v^k\,\frac{du\,dv}{v^2}.
 \tag{PM9}
```

Also $`\|Tg\|_C^2=\int_{\mathcal F}\|g\|^2w_Av^k\,d\mu`$.
The zero $`E`$ component $`g_0`$ has positive integer
Fourier indices. Its average over $`|u|\le1/2`$ is zero
at every height. Since $`w_0`$ depends only on $`v`$,

```math
 \int_{-1/2}^{1/2}
          v^{q/2}\overline{g_0(u+iv)}w_0(v)\,du=0.
```

Make this cancellation before taking absolute values.
Split PM9 into the compact integral, the cusp integral with
$`\mathcal E_E-v^{q/2}e_0`$, and the cusp seed integral
with $`w_A-w_0`$. Cauchy--Schwarz against the single
source norm gives

```math
 \begin{aligned}
 |M(g)|&\le(J_0+J_1+J_2)\|Tg\|_C,
 \\ J_0^2&\le\frac{400c_A}{9(d-1)},
 &J_1^2&\le\frac{512c_A}{9(d-2)},
 \\ J_2^2&\le
 \frac{16c_A\rho^d}{3((2\pi-3/2)d+2)},
 &\rho&=25e^{-2\pi}\lt1.
 \end{aligned}
 \tag{PM10}
```

For $`J_0`$, PM6 and the compact line of PM8 leave
$`\int_0^1v^{d-2}\,dv`$, because $`q+k=d`$.
For $`J_1`$, the powers are

```math
 v^{q+2-2d}v^{d/2}v^{k-2}=v^{-d/2},
 \qquad \int_1^\infty v^{-d/2}\,dv=\frac2{d-2}.
```

For $`J_2`$, PM7 and $`w_A\ge w_0`$ imply

```math
 \frac{(w_A-w_0)^2}{w_A}
 \le w_0\delta_d(v)^2
 \le\frac{16}{3}c_Av^{d/2}25^de^{-2\pi dv}.
```

The seed factor $`v^q`$ and Petersson factor $`v^{k-2}`$
leave $`v^{3d/2-2}`$. Using $`\log v\le v-1`$
gives exactly the denominator in PM10.

Since $`2\pi-3/2>4`$, the three square roots are at most
$`\sqrt{c_A/(d-2)}`$ times
$`20/3`$, $`16\sqrt2/3`$ and $`2/\sqrt3`$.
Their sum is less than sixteen. Consequently

```math
 \boxed{\begin{aligned}
 \left|\int_{Y_E}G_{Tg}\,dm_E\right|
       &\le16\sqrt{\frac{c_A}{d-2}}\,\|Tg\|_C,
 \\ \left|\int_{Y_E}G_{h_f}\,dm_E\right|
       &\le\frac{16}{\sqrt{d-2}}\|f\|_E.
 \end{aligned}}
 \tag{PM11}
```

The final bound has no discriminant, finite-module dimension,
class number or level index. It applies to the specific source
$`h_f=Tg_f`$, and controls its restricted constant component.
It is not a bound for arbitrary sources outside the range of
$`T`$.

## 6. The truncated Fourier identity and its shell exclusion

The absolute convergence in PM5 also permits unfolding PM9.
The positive theta transforms holomorphically, while $`Tg`$
is cuspidal; the absolute majorant on $`\mathcal F`$ is
a polynomial times an exponentially decaying source. The
unfolded integrand over the unit strip is

```math
 v^{q/2}\overline{g_0(\tau)}
                 \|\Theta_A(\tau)\|^2v^{k_C}\,\frac{du\,dv}{v^2}.
```

Write $`g_0(\tau)=\sum_{m\ge1}a_g(m)e^{2\pi im\tau}`$.
For every $`\epsilon>0`$, expansion and integration over
$`|u|\le1/2,\ v\ge\epsilon`$ are absolutely justified.
Pairs $`x,y`$ in the same auxiliary coset have
$`\ell=x-y\in\Lambda`$, and the $`u`$ integral selects
$`Q_A(x)-Q_A(y)=m\ge1`$. Set
$`b=k_C+q/2-1`$. With the upper incomplete gamma function,

```math
 \begin{aligned}
 M(g)=\lim_{\epsilon\downarrow0}
 \sum_{\substack{x,y\in\Lambda_B^\vee,\ x-y\in\Lambda
             \\ Q_A(x)-Q_A(y)=m\in\mathbb Z_{\ge1}}}
 \overline{a_g(m)}
       \frac{\Gamma(b,4\pi\epsilon Q_A(x))}
                         {(4\pi Q_A(x))^b}.
 \end{aligned}
 \tag{PM12}
```

For fixed $`\epsilon`$ the sum is absolutely convergent:
expand the Gaussian and cusp series at height $`\epsilon/2`$
and absorb their coefficients in the remaining exponential.
The limit equals the mean by absolute integrability of the
unexpanded strip integral. The limit has not been exchanged
with the full pair sum.

Since $`m>0`$, the selected $`\ell`$ is nonzero. Therefore

```math
 d\le|\ell|^2
 \le2(Q_A(x)+Q_A(y))=4Q_A(x)-2m,
 \qquad Q_A(x)\ge\frac d4+\frac m2>\frac d4.
 \tag{PM13}
```

Short individual dual-coset vectors cannot contribute alone.
Replacing the incomplete gamma function by $`\Gamma(b)`$
term by term would require another absolute Dirichlet-series
estimate and is not used. For Salem signature $`q=1`$,
$`b=k_C-1/2`$, as required by the half-power seed.

## 7. Remaining period problem and written-proof review

PM2--PM4 extend the holomorphic-adjoint construction to every
positive compact weight. PM11 controls the previously unbounded
restricted scalar mean for that source. It does not bound
$`(I-\Pi_\lambda-\Pi_{\rm const})G_{h_f}`$, give a quantitative
geometric restriction theorem, or transfer ambient smallness to
a Cartan period. A scaled rational auxiliary can make an ambient
bound small while its restriction remains nonzero; no norm
comparison is implicit.

The coordinating and three-flow researchers independently read
the complete actual PM1--PM13 proof and its saved AC, SD, AS,
LW, GN and CK dependencies. Both mathematical reviews passed.
They checked the general positive auxiliary, invariant
adjunction and domains, coefficient-one Eisenstein mean, full
zero-row cancellation, all constants and the truncated Fourier
limit. The proof reuses the linked primary-source conventions;
no new external theorem is imported. Both reviewers then read
the complete saved proof, both navigation diffs and all local
dependency anchors; both final reviews passed. No numerical
tests or Lean verification are claimed.
