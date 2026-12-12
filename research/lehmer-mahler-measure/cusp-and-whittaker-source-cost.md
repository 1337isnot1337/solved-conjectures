# Actual cusp and Whittaker costs for the cyclic source

This supporting calculation keeps the literal binary principal period
$`f=H(\Phi)`$, the probability genus theta
$`\theta=\theta_{{\rm av},0}`$, $`\sigma=\|\Phi\|`$ and
$`g=f\theta`$ from the [actual auxiliary source](maximal-order-auxiliary-source.md)
and [packet construction](auxiliary-packet-disjoint-tubes.md).
It computes a disjoint cusp contribution and the good-place Whittaker
diagonal with their finite masses. It also identifies exactly what a
whole-space Petersson diagonal would cost. None of these calculations
proves the remaining lower bound for
$`\eta_{\rm av}L_F(1,\eta_A)`$.

## 1. Unit-square coefficients give one functional

For $`\epsilon\in O_F^\times`$, the [actual CT vector](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector)
satisfies
```math
 \phi_f(\epsilon x)=\mathop{\mathrm{sgn}}(\epsilon_{\rm primary})\phi_f(x).
 \tag{UC1}
```
Unit multiplication preserves its support. At a CT bad place,
the local scalar adjustment satisfies
```math
 \lambda_{a_vc}(\epsilon)
 =\lambda_c(\epsilon)(a_v,\epsilon^2)_v
 =\lambda_c(\epsilon).
```
At every good place the adjusted character is unramified and
is one on units. Global reciprocity for the original character
$`\psi_c`$ gives UC1; the local scalar adjustments do not change
that product on $`\epsilon`$.

The binary Weil diagonal contributes
$`\eta_{E/F,f}(\epsilon)`$. Its infinite value is the product of
the signs at the $`d-1`$ definite real places. Consequently
```math
 \rho_E(m(\epsilon))\Phi=N_F(\epsilon)\Phi.
 \tag{UC2}
```
Here the signed norm is $`1`$ or $`-1`$, so the inverse or dual
convention has the same sign. Parallel-weight-one covariance
implies, for every source vector $`v`$ of this actual type,
```math
 a_{v(\Phi)}(\epsilon^2\xi)=a_{v(\Phi)}(\xi).
```
Thus the coefficient Riesz vectors at all unit-square indices
coincide; they are not independent test vectors.

Multiplication by $`\epsilon`$ preserves the auxiliary zero
component. Its finite Weil diagonal sign is also
$`N_F(\epsilon)`$, so $`\Psi_+`$ has trivial diagonal character
on these rational units. Every upper translation by
$`b\in O_F`$ fixes $`\Psi_+`$.

For the particular principal period, the
[norm-one coefficient calculation](hilbert-odd-torus-coefficients.md)
and UC1 give $`a_f(\epsilon^2)=2/L`$. Nonconstant auxiliary
indices have the form $`4\zeta`$ with $`\zeta`$ totally
positive integral. For totally positive integral $`\eta,\zeta`$,
geometric-mean superadditivity gives
```math
 N(\eta+4\zeta)^{1/d}
 \ge N(\eta)^{1/d}+4N(\zeta)^{1/d}\ge5.
```
For completeness, if $`A=(\prod a_j)^{1/d}`$ and
$`B=(\prod b_j)^{1/d}`$, apply weighted arithmetic-geometric
mean to $`(a_j/A,b_j/B)`$ with weights $`A/(A+B),B/(A+B)`$
and multiply over $`j`$. This proves the displayed inequality.
Hence
```math
 a_g(\epsilon^2)=\frac2L.
 \tag{UC3}
```
Both $`f`$ and $`g`$ are cusp forms at every cusp. Multiplying
a cusp form by the holomorphic moderate-growth genus theta
introduces no archimedean cusp-projection loss.

## 2. A disjoint cusp with its actual compact mass

Let $`K_e`$ be the line fixer of $`e=\Psi_+/\sigma`$ inside
the original modular $`K_{\max}`$, and set
$`\kappa_e=\mathop{\mathrm{vol}}(K_e)`$ with
$`\mathop{\mathrm{vol}}(K_{\max})=1`$. Write
$`\Gamma_e=SL_2(F)\cap K_e`$, with its actual unitary line
character. The [physical source convention](cyclic-riesz-energy-frame.md#3-exact-coefficient-riesz-identity)
is twice product-Haar adelic measure. Strong approximation
and the same central factor two give
```math
 \|z_{\rm av}\|_{\rm phys}^2
 =\frac{\kappa_e}{\sigma^2}
   \int_{\Gamma_e\backslash\mathbb H^d}
       |g(\tau)|^2\prod_j y_j^2\,d\mu_{\mathbb H}.
 \tag{UC4}
```
This is not the unweighted physical norm on the new scalar
level quotient: the factor $`\kappa_e`$ remains.

By UC2, $`\Gamma_e`$ contains all upper translations by
$`O_F`$ and all $`m(\epsilon)`$ for $`\epsilon\in O_F^\times`$.
It lies in $`SL_2(O_F)`$, so its cusp stabilizer consists
exactly of these upper triangular elements, after removing
the ineffective global signs.

Put $`Y=(\prod_j y_j)^{1/d}`$. For
$`\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)`$
with $`c\ne0`$, the imaginary-part formula gives
```math
 \prod_j\mathop{\mathrm{Im}}(\gamma\tau)_j
 \le\frac1{|N_F(c)|^2\prod_j y_j}
 \le\frac1{\prod_j y_j}.
```
Thus $`Y>1`$ embeds in $`\Gamma_e\backslash\mathbb H^d`$
modulo exactly its upper triangular cusp stabilizer.

Take a half-open translation domain for $`O_F`$, of volume
$`\sqrt{D_F}`$, and a fundamental domain for
$`y\mapsto\epsilon^2y`$. Horizontal Parseval and UC3 imply
```math
 \|z_{\rm av}\|_{\rm phys}^2
 \ge\frac{4\kappa_e\sqrt{D_F}}{L^2\sigma^2}I_d(1),
 \tag{UC5}
```
where, for $`Y_0\ge1`$,
```math
 \begin{aligned}
 I_d(Y_0)
 &=\int_{\substack{y_j>0\\\prod_j y_j>Y_0^d}}
       e^{-4\pi\sum_j y_j}\,dy_1\cdots dy_d
 \\ &=(4\pi)^{-d}
   \Pr\!\left[\prod_{j=1}^dX_j>(4\pi Y_0)^d\right].
 \end{aligned}
 \tag{UC6}
```
The $`X_j`$ are independent mean-one exponential variables.
The unit-square terms unfold the unit fundamental domain
exactly: their distinct indices are parametrized by
$`O_F^\times/\{1,-1\}`$, and the coordinate change has
Jacobian one. No regulator or additional independent
coefficient conditions occur.

Restricting each coordinate to $`y_j>Y_0`$ gives the elementary
bound
```math
 I_d(Y_0)\ge(4\pi)^{-d}e^{-4\pi Y_0d}.
```
It does not remove $`\kappa_e`$. At an odd relative-unimodular
common-different place the original scalar line can have
nontrivial index. Its other compact translates need not have
the same auxiliary scalar height estimate; multiplying UC5
by the number of those translates is not justified.

## 3. The unchanged low-norm coefficient window

For totally positive integral $`\eta`$, the principal-axis
coefficient satisfies
```math
 |a_f(\eta)|\le\frac2L\,\tau_F((\eta)).
 \tag{UC7}
```
Indeed, integral $`x\in O_E`$ of norm $`\eta`$ determines
an integral $`O_E`$-ideal of relative norm $`(\eta)`$.
For a fixed principal ideal, two norm-$`\eta`$ generators
differ by $`\pm\beta^j`$. There are at most two
$`\beta^{\mathbb Z}`$-orbits, each contributing at most
$`1/L`$ in absolute value. The number of ideals of that
relative norm is at most the $`O_F`$ divisor count.
The CT support may remove terms or change their signs.
No coefficient positivity or full-packet class count is used.

Let $`u_F=[O_F^{\times,+}:O_F^{\times2}]\le2^{d-1}`$.
For $`X\ge1`$ and fixed $`\varepsilon>0`$,
```math
 \sum_{\substack{N\eta\lt X\\\eta\bmod O_F^{\times2}}}
       \frac{|a_f(\eta)|^2}{N\eta}
 \le\frac4{L^2}u_FX^\varepsilon\zeta_F(1+\varepsilon)^4.
 \tag{UC8}
```
Each principal positive ideal has exactly $`u_F`$ generator
classes. The identity
```math
 \sum_{n\ge0}(n+1)^2t^n=\frac{1-t^2}{(1-t)^4}
```
gives the divisor-square series
$`\zeta_F(1+\varepsilon)^4/\zeta_F(2+2\varepsilon)`$
and proves UC8.

For $`X=5^d`$, the [saved Euler bound](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth)
makes the right side at most
```math
 \frac4{L^2}\,2^{d-1}5^{\varepsilon d}
       \exp(o_{B,\varepsilon}(d)).
```
This is an upper budget for the actual coefficient window.
It is neither a lower Rankin moment nor an inverse-Gram
estimate for its Poincaré test vectors.

## 4. The conditional whole-space Petersson budget

In [Hamieh–Tanabe's author version](https://tildesites.bowdoin.edu/~ntanabe/level-aspect.pdf),
printed pp. 4–6, $`C_f(O_F)`$ is the coefficient on the finite
component $`\mathop{\mathrm{id}}(\mathfrak d_F^{-1})`$ by
equation (1.1). At parallel weight two, Proposition 1.3 has
diagonal weight
```math
 \frac1{\sqrt{D_F}(4\pi)^d\|f\|^2}.
```
Its unweighted diagonal contribution therefore has size
$`\sqrt{D_F}(4\pi)^d`$. This matches the adapted translation
covolume $`D_F^{-1/2}`$, rather than the original $`O_F`$
cusp width. The [unit-orbit bound](uniform-positive-unit-bessel-sum.md)
controls one part of that formula; it does not identify the
formula's full finite type with the present source.

Even conditional on a source-matched estimate
$`M_W\le\sqrt{D_F}(4\pi)^d\exp(o(d))`$ for the actual scalar
Whittaker Riesz mass, the exact evaluated-source identity
and a scalar-operator upper bound $`\Lambda`$ would give only
```math
 \frac{\nu_Mr_+\mathcal V_M N_+(q_\Psi)}{h_A}
 \le8\pi\rho_{\mathfrak m}2^tD_F\sqrt{R_3}
       \left(\frac2\pi\right)^d
       \frac{\Lambda}{L_A}\exp(o(d)).
 \tag{UC9}
```
Here $`L_A=L_F(1,\eta_A)`$, and the constants follow by
multiplying the unchanged source and geometry estimates:
```math
 \begin{aligned}
 N_+(q_\Psi)
 &\le\frac{2\pi^{d-1}\rho_{\mathfrak m}\Lambda M_W}
             {4^dD_F\sqrt{R_3}\sqrt{D_E}},
 \\ V_{\max}
 &\le\frac{R_3^{3/2}D_E^{3/2}}
             {(4\pi^2)^{2d-1}}\exp(o(d)),
 \\ r_+J_M&\le16^d\exp(o(d)),
 \\ \frac{\nu_M}{h_A}
 &=\frac{2^t(2\pi)^d}{\sqrt{D_FR_3}\,L_A},\qquad
 D_E=D_F^2R_E,\qquad R_E=\exp(o(d)).
 \end{aligned}
```
This retains a positive power of $`D_F`$. UC9 is conditional
accounting, not an asserted Petersson estimate on the actual
finite type. A projection-specific estimate might be smaller;
the whole-space diagonal by itself does not supply it.

## 5. The good-place indicator and the self-dual additive measure

Let $`F_v`$ have odd residual characteristic, integers
$`O`$, uniformizer $`\varpi`$ and residue size $`q`$.
Let $`Q`$ be integral of rank four on $`L=O^4`$, with
unimodular polar form. This is the
[relative-unimodular case](cyclic-riesz-energy-frame.md#4-the-relative-unimodular-common-different-local-factor).
Write
```math
 \psi_\delta(x)=\psi_0(cx),\qquad v(c)=\delta\ge0,
```
with $`\psi_0`$ of conductor $`O`$. If $`dx_0`$ is
self-dual, then $`\mathop{\mathrm{vol}}_0(O)=1`$ and
```math
 dx_\delta=|c|^{1/2}dx_0=q^{-\delta/2}dx_0.
 \tag{WD1}
```
Use the corresponding polar self-dual measure in rank four
and normalize $`e=1_L/\|1_L\|`$. With products linear first,
the unipotent formula gives
```math
 m_e(n(x))=\langle\omega(n(x))e,e\rangle
       =\int_L\psi_\delta(xQ(z))\,dz_{\rm prob}.
 \tag{WD2}
```
The probability measure gives $`L`$ mass one; no additional
$`\mathop{\mathrm{vol}}_\delta(L)`$ remains.

## 6. Adapted compact and exact cyclic module

Put $`K=SL_2(O)`$ and
```math
 \tau_c(g)=\mathop{\mathrm{diag}}(c,1)g
              \mathop{\mathrm{diag}}(c^{-1},1),\qquad
 K'=\tau_c^{-1}(K).
```
The unitary character-change identity identifies
$`\omega_{\psi_\delta,Q}=\omega_{\psi_0,Q}\circ\tau_c`$.
The vector $`e`$ is $`K'`$-fixed. Group Haar is preserved
because the two root-space moduli cancel, so both compacts
have mass one. The upper root subgroup of $`K'`$ is
$`c^{-1}O`$, on which $`\psi_\delta`$ is trivial. Therefore
```math
 \int_{F_v}1_{K'}(n(x))\psi_\delta(-x)\,dx_\delta
   =\mathop{\mathrm{vol}}_\delta(c^{-1}O)
   =q^{\delta/2}.
 \tag{WD3}
```
Replacing $`dx_\delta`$ by $`dx_0`$ would change this
number and require changing the global Fourier normalization.

For $`\delta\ge1`$, $`K\cap K'=K_0(\varpi^\delta)`$.
The [two-chart compact Gram calculation](mixed-depth-rallis-gap.md#3-an-exact-compact-gram-estimate-for-an-integral-complement)
works over this $`O`$ with $`q`$ in place of $`p`$.
The deepest $`q^\delta`$ cosets have coefficient magnitude
$`q^{-2\delta}`$. The effective-depth $`h`$ shell has
$`q^h-q^{h-1}`$ cosets, each of magnitude $`q^{-2h}`$.
Its off-diagonal absolute row sum is exactly
```math
 q^{-\delta}+(1-q^{-1})
       \sum_{h=1}^{\delta-1}q^{-h}=q^{-1}<1.
```
The finite Gauss calculation uses only that two is invertible.
Every diagonal entry is one, so the Gram is positive definite.
The actual cyclic $`K`$-module is consequently the complete
permutation module $`\mathop{\mathrm{Ind}}_{K_0(\varpi^\delta)}^K1`$.
At $`\delta=0`$ it is trivial.

This is a compact statement, not a global dimension assertion.
There is no further proper compact cyclic quotient here that
would reduce the full $`K_0`$ character space. The evaluated
Rallis operator can still project onto the smaller
$`K'`$-spherical line on an occurring source representation,
as CW11 proves.

## 7. The literal Whittaker coefficient

Let $`\chi`$ be the quadratic character of $`\det Q`$ in
the residue field. In rank four it equals the unramified
$`\chi_4`$ evaluated on a uniformizer. Then
```math
 \int_{F_v}m_e(n(x))\psi_\delta(-x)\,dx_\delta
       =q^{\delta/2}(1-\chi q^{-2}),
 \tag{WD4}
```
and the integral is absolutely convergent.

Indeed, change variables $`t=cx`$. WD1 gives
$`dx_\delta=q^{\delta/2}dt_0`$. Integration over
$`\varpi^{-r}O`$ in the conductor-$`O`$ model gives
```math
 q^r\Pr_{z\bmod\varpi^r}[Q(z)\equiv1\pmod{\varpi^r}].
```
The number of solutions modulo $`\varpi`$ is
$`q^3-\chi q`$: diagonalize $`Q`$, use additive
orthogonality, and multiply four quadratic Gauss sums.
At every nonzero additive parameter that product is
$`\chi q^2`$; the remaining parameter sum is $`-1`$.

Every norm-one solution is nonsingular, since a zero polar
gradient would force $`z=0`$. Each solution has
$`q^{3(r-1)}`$ lifts. The truncated integral is thus
```math
 q^r\frac{(q^3-\chi q)q^{3(r-1)}}{q^{4r}}
       =1-\chi q^{-2}
```
for every $`r\ge1`$.

To justify absolute convergence, let $`v(t)=-r<0`$.
Square the absolute value of the Gaussian integral and write
the difference variable as $`h`$. Integration in $`z`$
of $`\psi_0(t[Q(z+h)-Q(z)])`$ vanishes unless
$`h\in\varpi^rL`$, by polar unimodularity. On that
sublattice $`\psi_0(tQ(h))=1`$, and its probability mass
is $`q^{-4r}`$. The original Gaussian has magnitude
$`q^{-2r}`$. The additive shell has mass at most $`q^r`$,
so its absolute tail is bounded by $`\sum_{r\ge1}q^{-r}`$.
This proves WD4 as an ordinary integral.

## 8. Product and remaining projection

For a collection $`S`$ of these good places, put
$`D_S=\prod_{v\in S}q_v^{\delta_v}`$. Their exact product is
```math
 \sqrt{D_S}\prod_{v\in S}(1-\chi_vq_v^{-2}).
 \tag{WD5}
```
The absolute logarithm of the Euler correction is bounded
by a constant multiple of $`\log\zeta_F(2)=o_B(d)`$,
using $`q_v\ge3`$. The same $`q_v^{\delta_v/2}`$
appears in WD3. Inserting the literal good-place Schwartz
coefficient therefore does not by itself remove the
common-different factor.

This is not a global relative trace formula. The other
geometric orbits, bad finite types, archimedean test,
all component measures and convergence still require
matching. A positive local diagonal does not justify
discarding global off-diagonal terms. The calculation
also does not preclude a useful inequality for the actual
$`H(\Phi)\theta_{{\rm av},0}`$. Its quantitative
[period-product correlation](auxiliary-genus-theta-correlation.md)
remains the open step; the full auxiliary adjoint gain
$`c_+`$ has not been recovered from these diagonals.

## Written-proof review

The tensor researcher derived and read both complete off-file
arguments UC1–UC9 and WD1–WD5. The coordinating researcher
independently read both complete proofs, reopening the exact
physical norm conversions, compact two-chart Gram and
arithmetic product constants. The CT, HF, CW, OP, AS, CV,
HT and LF dependencies named above were actually read.
Hamieh–Tanabe's author version dated March 3, 2016 was read
on printed pp. 3–6 and 13–14; its hypotheses are retained.
WD's local count and convergence are proved here and require
no new external theorem.

The three-flow researcher independently read both complete
drafts, reopened their actual dependencies and read
Hamieh–Tanabe's printed pp. 3–6, including equation (1.1)
and Proposition 1.3. The tensor, coordinating and three-flow
researchers then read the complete saved proof and the
navigation changes. The separate conditional-source screen
in the ledger retains its named source-read scope. No Lean
verification, numerical experiment or new lower correlation
estimate is claimed. The source-specific application remains
Salem-only; the full reciprocal-signature objective is open.
