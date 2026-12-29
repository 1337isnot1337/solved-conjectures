# All binary coefficients and the genus-mean covariance

**Reviewed supporting argument, 2026-12-01.** Allowing all binary
class coefficients, including coefficients coupled to the auxiliary
class, retains the centered estimate
$`h_EL\lambda_{\rm c}\le(3/80)^d\exp(o(d))`$.
The remaining operator multiplies the entire binary theta image
by the proper-genus mean. The subsequent [global multiplication bound](global-upper-bound-for-the-genus-multiplication-norm.md) places this mean and the full tensor map below the sufficient scale in even trace degree for the finite-split source.

Use the original quaternion $`B_0`$ or the
[even-degree finite-split source](quaternion-ramification-source-choice.md).
The proof does not extend the
[centered auxiliary operator](binary-multiplier-and-centered-covariance.md)
to the odd-degree selected-ramification construction.
Write $`D=D_F`$, $`h=|C_E|`$ and $`L=\log\beta`$. Keep the actual
CT vector, every finite component and the original
[SL2 probability normalization](direct-probability-norm-budget.md).
The finite seed remains $`\Psi=\Phi\otimes e_0^{2O_B}`$.

Sections 1--7 treat the full tensor domain. Sections 8--11 compute
the principal direction's disjoint cusp contribution at weight three.
Even after optimizing the binary coefficients, the unchanged
$`N\eta<5^d`$ window on that cusp is below the sufficient scale.
This bounds that specified contribution, not the complete product norm.

## 1. The binary Hilbert space and its actual phases

Use JP1--7: $`C_E`$ has $`h`$ positive line classes, and $`H_a`$ is
the actual normalized binary period section at a representative a.
Changing $`a`$ to $`ak`$, $`k\in K_T`$, multiplies $`H_a`$ by $`\chi_f(k)`$.
Absorb this fixed quadratic phase and define

```math
\begin{gathered}
X=\ell^2(C_E,1/h),\qquad
\widetilde H_a=\chi_f(a)^{-1}H_a,\qquad
\|\xi\|_X^2=\frac1h\sum_a|\xi(a)|^2,

\\ \mathcal B\xi=\frac1h\sum_a\xi(a)\widetilde H_a .
\end{gathered}                                                   \tag{AC1}
```

The absorbed sections are independent of the compact representative.
Rational positive norm-one changes translate the real period and do
not change it. This is the same line trivialization as JP, including
the existing primary sign character. It is not scalar invariance of
the original $`H_a`$.

For $`\nu\in\widehat C_E`$, let $`e_\nu(a)=\nu(a)^{-1}`$.
These form an orthonormal basis of X for the displayed probability
inner product. The exact HF/JP disintegration gives

```math
\mathcal B e_\nu=F_{\chi\nu},\qquad
\mathcal B(\sqrt h\,1_{\{1\}})=H_1/\sqrt h,\qquad
a_1(\mathcal B\xi)=\frac{2\,\xi(1)}{hL}.                         \tag{AC2}
```

In the last identity $`a_1`$ is the literal principal unit-index
coefficient with the original finite vector. It follows because
only the principal binary class has a norm-one vector; its coefficient
is $`2/L`$. No Hecke normalization to coefficient one occurs.

## 2. Inversion multiplicity controls the whole binary map

HO10 gives orthogonality of the actual $`F_{\chi\nu}`$ across the
inversion orbits $`\mathcal O=\{\nu,\nu^{-1}\}`$. Put

```math
M_{\rm inv}=\max_{\mathcal O}
                 \sum_{\nu\in\mathcal O}\|F_{\chi\nu}\|_{\rm prob}^2,
\qquad M=\max_\nu\|F_{\chi\nu}\|_{\rm prob}^2.
```

For $`\xi=\sum_\nu c_\nu e_\nu`$, orthogonality followed by Cauchy inside
each orbit gives

```math
\begin{aligned}
\|\mathcal B\xi\|_{\rm prob}^2
 &=\sum_{\mathcal O}
       \left\|\sum_{\nu\in\mathcal O}c_\nu F_{\chi\nu}\right\|^2

 \\ &\le\sum_{\mathcal O}
       \left(\sum_{\nu\in\mathcal O}|c_\nu|^2\right)
       \left(\sum_{\nu\in\mathcal O}\|F_{\chi\nu}\|^2\right)
\le M_{\rm inv}\|\xi\|_X^2 .
\end{aligned}
```

Thus

```math
\|\mathcal B\|^2\le M_{\rm inv}\le2M,\qquad
M\le
\frac{2^{s_2+1-d}}{\pi hL\sqrt{D_E}\,\zeta_F(2)}
                \max_\nu L_{E,\mathrm{fin}}(1,\mu_\nu).               \tag{AC3}
```

The final inequality is RN4 for exactly this character family.
Inversion-fixed characters cost one, and other orbits cost at most
two. HO uses qualitative Hecke separation, so no effective prime
search constant enters AC3. There is no factor $`h`$.

## 3. A common evaluation bound, rather than individual suprema

All $`F_{\chi\nu}`$ use the same CT Schwartz vector. Orthogonal torus
integration commutes with the modular action, so the adapted
compact $`K_\ell`$ and its quadratic line character in SU1--2 are common
to the entire image of $`\mathcal B`$. Every linear combination remains a
holomorphic weight-one cusp form.

The SU3--9 proof applies to every such combination: its mean-value
step uses holomorphy and the fixed weight, its cusp argument uses
the common quadratic line character, and its finite-coset
disintegration uses the same $`K_\ell`$ mass $`\kappa`$. Neither step assumes
that the form is a single torus-character lift. Consequently,
for every $`f\in\mathop{\mathrm{Im}}\mathcal B`$ and every actual adelic point $`g`$,

```math
|f(g)|^2\le C_{\rm ev}\|f\|_{\rm prob}^2,\qquad
C_{\rm ev}=80^d\sqrt D\,V_{\rm src}/\kappa,\qquad
V_{\rm src}=D^{3/2}\zeta_F(2)/\pi^d.                             \tag{AC4}
```

Values are the invariant automorphic values, including the real
weight factor; the supremum retains all finite components.
Thus evaluation is a bounded linear functional on $`\mathop{\mathrm{Im}}\mathcal B`$.
Taking the norm of $`\mathop{\mathrm{ev}}_g\mathcal B`$, in the orthonormal character
basis, proves the simultaneous estimate

```math
\sum_\nu |F_{\chi\nu}(g)|^2
   =\|\mathop{\mathrm{ev}}_g\mathcal B\|_{X^*}^2
   \le C_{\rm ev}\|\mathcal B\|^2
   \le C_{\rm ev}M_{\rm inv}\le2C_{\rm ev}M .                    \tag{AC5}
```

This is not a sum of $`h`$ separate supremum estimates. The norm of
the binary synthesis map, controlled by inversion orthogonality,
is essential.

## 4. The full tensor domain and its centered part

Keep QV's proper genus class set $`I`$, orders $`w_i`$, mass $`m=m_H`$ and
probability weights $`\pi_i=(m w_i)^{-1}`$. Put

```math
\mathscr C=\ell^2(I,\pi),\qquad
\mathscr C_0=1^\perp,\qquad
\mathscr X=X\otimes\mathscr C,\qquad
\|\eta\|_{\mathscr X}^2
       =\frac1h\sum_{a,i}\pi_i|\eta_{ai}|^2 .
```

Define the actual scalar product map and its restriction by

```math
\begin{aligned}
\mathcal T\eta
 &=\frac1h\sum_{a,i}\pi_i\eta_{ai}\widetilde H_a\Theta_{i,0},

\\ \mathcal T_{\rm c}&=\mathcal T|_{X\otimes\mathscr C_0},\qquad
Q_B\zeta=\sum_i\pi_i\zeta_i\Theta_{i,0}\quad(\zeta\in\mathscr C_0).
\end{aligned}                                                   \tag{AC6}
```

These are the literal common-type scalar sections. No sum of new
modular or orthogonal source types is introduced. As in QV, the
orthogonal action identifies every translated coefficient module,
commutes with the modular action and fixes zero. The centered
auxiliary image is therefore cuspidal at every cusp. All products
in AC6 are weight-three cusp forms on the same probability quotient.

Write an arbitrary $`\eta\in X\otimes\mathscr C_0`$ as
$`\eta=\sum_\nu e_\nu\otimes\eta_\nu`$, with
$`\sum_\nu\|\eta_\nu\|_\pi^2=\|\eta\|_{\mathscr X}^2`$.
This includes coefficients which do not factor. Then

```math
\mathcal T_{\rm c}\eta(g)
    =\sum_\nu F_{\chi\nu}(g)(Q_B\eta_\nu)(g).
```

Pointwise Cauchy, AC5, and integration on the common probability
space give

```math
\begin{aligned}
\|\mathcal T_{\rm c}\eta\|_{\rm prob}^2
 &\le C_{\rm ev}M_{\rm inv}
                    \sum_\nu\|Q_B\eta_\nu\|_{\rm prob}^2

 \\ &\le C_{\rm ev}M_{\rm inv}\|Q_B\|^2
                    \|\eta\|_{\mathscr X}^2 .
\end{aligned}                                                   \tag{AC7}
```

All cross terms were retained until this Cauchy inequality. There
is no assertion of pointwise character orthogonality or replacement
of a product integral by a product of separate averages.

## 5. The quantitative centered bound

Combine AC3--7 with the exact CQ8 and SU10--12 constants. If
$`\lambda_{\rm c}=\|\mathcal T_{\rm c}\|^2`$ (zero when its image is zero), then

```math
hL\lambda_{\rm c}
\le 2(40\pi)^d D^{-5/2}R_B^{-1}
           \Lambda_B\max_\nu L_{E,\mathrm{fin}}(1,\mu_\nu)\exp(o(d)).
                                                                    \tag{AC8}
```

The SU12 upper bound is uniform over all packet characters and
all actual auxiliary blocks. Their conductors and gamma shifts
are bounded there uniformly; the maximum is not bounded by a
sum over $`h`$ characters. Taking the same fixed $`\epsilon=1/2`$ and
$`D\ge58.6^d e^{-70}`$ gives

```math
\boxed{\quad hL\lambda_{\rm c}\le(3/80)^d\exp(o(d)).\quad}          \tag{AC9}
```

The constant factor two is absorbed in the small-o term. The
rational comparison $`40\pi/58.6^2<22000/600943<3/80`$ is unchanged.
This holds for the original $`B_0`$ and for the even-degree finite-split
source. It makes no assertion for CQ's unchecked odd-degree
division-at-two extension.

## 6. The exact adjoint decomposition and remaining mean operator

The orthogonal domain decomposition
$`\mathscr X=(X\otimes\mathop{\mathrm{span}}\{1\})\oplus(X\otimes\mathscr C_0)`$ gives

```math
\begin{gathered}
\mathcal T_{\rm m}\xi=(\mathcal B\xi)\Theta_{{\rm gen},0},
\qquad
\mathcal T\mathcal T^*
 =\mathcal T_{\rm m}\mathcal T_{\rm m}^*
                  +\mathcal T_{\rm c}\mathcal T_{\rm c}^*,

\\ \lambda_{\rm m}\le\lambda_{\rm full}
       \le\lambda_{\rm m}+\lambda_{\rm c},\qquad
\lambda_{\rm m}=\|\mathcal T_{\rm m}\|^2,\quad
\lambda_{\rm full}=\|\mathcal T\|^2 .
\end{gathered}                                                   \tag{AC10}
```

This is an adjoint identity on the actual scalar probability
space, with first-slot-linear inner products. No orthogonality of
the two image spaces is asserted or needed.
For example, the adjoint component at $`(a,i)`$ is
$`\langle f,\widetilde H_a\Theta_{i,0}\rangle_{\rm prob}`$;
the probability weights are already in the domain norm and in
$`\mathcal T`$'s synthesis formula.

For the even-degree source, a lower target
$`hL\lambda_{\rm full}\ge16^{-d}\exp(-o(d))`$ is equivalent at this
exponential precision to the same lower target for $`\lambda_{\rm m}`$.
Indeed AC9 divided by any such lower target is at most
$`(3/5)^d\exp(o(d))`$, tending to zero. The converse follows from
$`\lambda_{\rm full}\ge\lambda_{\rm m}`$. Unlike the fixed-character SU14--15,
$`\lambda_{\rm m}`$ now optimizes over the entire binary Hilbert class space.
It is not the norm of one fixed character product, and it has
not been bounded below.

## 7. Compatibility with the unchanged joint tube functional

For a unit $`\eta\in\mathscr X`$ define, on the original cyclic source $`V`$,

```math
P_\eta(u)=\frac1h\sum_{a,i}
            \pi_i\eta_{ai}\chi_f(a)^{-1}P_{a,i}(u).
```

The $`\chi`$ phase cancels the actual compact line covariance.
The original JP axes, reversal involution and cover of degree
at most two remain. Cauchy against the tube weights $`1/w_i`$ has
squared coefficient norm

```math
\sum_{a,i}\frac{\pi_i^2}{h^2}|\eta_{ai}|^2w_i
   =\frac1{h^2m}\sum_{a,i}\pi_i|\eta_{ai}|^2
   =\frac1{hm}.
```

Thus the weighted tube inequality has the same geometric factor
$`hm`$ for every unit $`\eta`$ whose period is normalized to two.
It changes neither the seed orbit rank nor the marked density.
The period kernel $`Y_\eta`$ is the same linear combination of the
existing projected products. Its scalar representative $`EJY_\eta`$
is the unitary conjugate of $`\mathcal T\eta/\sigma`$, so

```math
\|EJY_\eta\|_{\rm phys}^2
       =\frac{2V_{\rm src}}{\sigma^2}\|\mathcal T\eta\|_{\rm prob}^2.
```

The map $`\eta\mapsto Y_\eta`$ is linear and $`\eta\mapsto EJY_\eta`$ is antilinear.
No inverse evaluation-Gram factor is dropped. Every kernel vector
of the unchanged Rallis operator has zero periods at all joint
axes, so the inverse-energy argument of QV applies whenever
$`\mathcal T\eta`$ is nonzero.

For clarity, the original coefficient Riesz vector detects only

```math
\langle Y_\eta,q_\Psi\rangle
      =\frac2{hL}\sum_i\pi_i\eta_{1i}.
```

It detects no $`\eta\in X\otimes\mathscr C_0`$. A nonzero product in such a
direction supplies a nonzero period kernel instead; the original
coefficient vector is not automatically a feasible period-two
source. Conversely a character vector tensored with the constant
genus vector still gives the old nonzero unit coefficient, so
$`\mathcal T_{\rm m}`$ and $`\mathcal T`$ are nonzero.

The proof of QV12/PN therefore applies to $`\lambda_{\rm full}`$ with the
same constants. In the even-degree finite-split construction this
is precisely the sufficient $`16^{-d}`$ target used above. No choice
of a maximizing binary or auxiliary vector has changed the
geometric source. AC9 shows that the centered auxiliary directions
cannot supply that target, even after unrestricted binary
superposition. The subsequent [global multiplication bound](global-upper-bound-for-the-genus-multiplication-norm.md) bounds the mean and completes the upper estimate for the full operator in that source.


## 8. The literal line level and the exact cusp measure

For the cusp calculation put

```math
\xi_{\rm pr}=\sqrt h\,1_{\{1\}}\in X,\qquad
g_\xi=(\mathcal B\xi)\Theta_{{\rm gen},0},\qquad
g_{\rm pr}=h^{-1/2}H_1\Theta_{{\rm gen},0}.
```

Here $`g`$ denotes the classical parallel-weight-three function;
its invariant absolute square is $`|g(\tau)|^2\prod_jy_j^3`$.
The finite seed and all probability measures are unchanged.

Let $`K_\Psi`$ be the line fixer of the original finite seed inside
$`\prod_v\mathrm{SL}_2(O_v)`$, and put $`\kappa_\Psi=\mathop{\mathrm{vol}}(K_\Psi)`$, with the
standard maximal finite compact of mass one. All translated
binary and auxiliary theta sections have this same line
covariance: their orthogonal translations commute with the
modular action. Thus every $`g_\xi`$ has the same scalar line level.

The group $`\Gamma_\Psi=\mathrm{SL}_2(F)\cap K_\Psi`$ is contained in
$`\mathrm{SL}_2(O_F)`$. It contains $`n(O_F)`$ because the actual binary and
auxiliary norms on their supports are integral. It contains
$`m(\epsilon)=\mathop{\mathrm{diag}}(\epsilon,\epsilon^{-1})`$
for every $`O_F`$-unit $`\epsilon`$, as a line stabilizer.
Indeed UC1--2 gives the binary finite line character $`N_F(\epsilon)`$,
while the rank-four quaternion norm has trivial signed determinant
character and $`\epsilon`$ preserves $`2O_B`$. The latter contributes one.
This agrees with the real weight-three sign. Equivalently,
the literal Fourier expansions give

```math
|a_{\epsilon^2\eta}(g_\xi)|=|a_\eta(g_\xi)|
       \quad(\epsilon\in O_F^\times).                           \tag{AW1}
```

For the binary factor this follows by multiplying each
translated ideal-lattice vector by $`\epsilon`$ and using UC1;
the torus translations commute with this multiplication.
For every auxiliary genus lattice, $`\epsilon`$ is an integral
lattice automorphism and scales the norm by $`\epsilon^2`$.
The argument therefore also applies to their probability mean.

For a nonupper-triangular $`\gamma\in\Gamma_\Psi`$ the lower-left
entry $`c`$ is a nonzero algebraic integer, so

```math
\prod_j\mathop{\mathrm{Im}}(\gamma\tau)_j
\le\frac1{|N_F(c)|^2\prod_j y_j}
\le\frac1{\prod_j y_j}.
```

Consequently the region $`\prod_jy_j>1`$ is disjoint modulo
the exact upper-triangular cusp stabilizer. Its translations
are $`O_F`$ and its height action is $`y\mapsto\epsilon^2y`$. There
is no enlargement of that stabilizer inside $`\mathrm{SL}_2(O_F)`$.
The ineffective rational signs have order two.

The identity finite component of a scalar probability norm
has measure $`\kappa_\Psi/V_{\rm src}`$ times its real group integral.
Integrating the real compact with probability Haar converts
that group integral into one half the effective Hilbert
upper-half-plane integral, by PN's rational central factor.
Therefore its disjoint cusp contribution is

```math
\frac{\kappa_\Psi}{2V_{\rm src}}
\int_{\substack{\Gamma_{\Psi,\infty}\backslash\mathbb H^d
                          \\ \prod_j y_j>1}}
       |g(\tau)|^2\prod_jy_j^3\,d\mu_{\mathbb H}.
                                                                    \tag{AW2}
```

The complete probability norm is at least AW2. This statement
does not discard other finite components or assume their
volumes equal. The factor $`\kappa_\Psi`$ remains the original
scalar finite mass, not an orthogonal orbit rank.

## 9. The unit coefficient lower bound at weight three

The principal product has coefficient $`2/(\sqrt hL)`$ at every
unit-square index. The auxiliary constant term is one, and
nonconstant auxiliary indices have form $`4\zeta`$ with $`\zeta`$
totally positive integral. They cannot contribute to a
unit-square index: for positive integral $`\eta,\zeta`$,
$`N(\eta+4\zeta)^{1/d}\ge N(\eta)^{1/d}+4N(\zeta)^{1/d}\ge5`$.

Horizontal Parseval on $`\mathbb R^d/O_F`$ contributes exactly $`\sqrt D`$.
The unit-square terms then unfold the height fundamental
domain to all positive heights with product greater than
one. Distinct terms are indexed by $`O_F^\times/\{1,-1\}`$.
The coordinate change $`y_j\mapsto\sigma_j(\epsilon)^2y_j`$ has
both Jacobian one and $`\prod_jy_j`$ unchanged. Put

```math
J_d(Y)=
\int_{\substack{y_j>0\\\prod_j y_j>Y^d}}
       e^{-4\pi\sum_jy_j}\prod_jy_j\,dy_1\cdots dy_d .
```

The extra $`\prod_jy_j`$, compared with UC's weight-two integral,
is required by the present weight three. We obtain

```math
\begin{aligned}
S_{\rm pr}:=\|g_{\rm pr}\|_{\rm prob}^2
 &\ge
  \frac{2\kappa_\Psi\sqrt D}{hL^2V_{\rm src}}J_d(1),

\\ hL\|\mathcal T_{\rm m}\|^2
 &\ge hL S_{\rm pr}
 \ge B_{\rm unit}:=
   \frac{2\kappa_\Psi\pi^d}{LD\zeta_F(2)}J_d(1).
\end{aligned}                                                     \tag{AW3}
```

This is the actual $`\sqrt h`$ improvement over one character,
whose squared unit coefficient is $`4/(h^2L^2)`$. It removes $`h`$
from the last lower bound, while retaining $`\kappa_\Psi/(LD)`$.

For an exact probabilistic form, let $`X_1,\ldots,X_d`$ be independent
gamma variables of shape two and scale one. Then

```math
J_d(Y)=(4\pi)^{-2d}
       \Pr\left\{\prod_jX_j>(4\pi Y)^d\right\},
\qquad
\left(\frac{(1+4\pi)e^{-4\pi}}{(4\pi)^2}\right)^d
       \le J_d(1)\le(4\pi)^{-2d}.                                \tag{AW4}
```

The lower bound restricts every $`y_j`$ to exceed one; the upper
bound drops the height restriction. No numerical estimate is
used as proof evidence.

If $`a_1`$ is regarded as a coefficient functional on the actual
weight-three scalar image, the same unit unfolding gives
its Riesz mass the bound

```math
M_1=\|a_1\|^2
\le\frac{2V_{\rm src}}{\kappa_\Psi\sqrt D\,J_d(1)}.
```

Coefficient duality gives $`hLS_{\rm pr}\ge4/(LM_1)`$, recovering AW3
with this bound. This is not an evaluation of the complete
Petersson/Poincare kernel. A sharper source-matched bound for
$`M_1`$ could improve it; no off-diagonal term has been discarded
or assumed positive here.

## 10. All binary coefficients in the unchanged norm window

Each $`H_a`$ has integral totally positive relative indices.
Let $`J_a=E\cap a\widehat O_E`$, an invertible fractional ideal
of relative norm ideal $`O_F`$ because $`N(a)=1`$. For a fixed
positive integral $`\eta`$ and $`x\in J_a`$ with $`N(x)=\eta`$,
the ideal

```math
\mathfrak I=(x)J_a^{-1}
```

is an integral $`O_E`$-ideal of relative norm $`(\eta)`$.
For fixed $`a`$ and $`\mathfrak I`$, its possible generators differ by a
norm-one $`O_E`$-unit, hence by $`\pm\beta^j`$.
There are at most two primitive $`\beta`$-orbits, each of
absolute coefficient $`1/L`$ before their signed sum.
CT cutoffs and signs can only reduce this bound.

Furthermore one such integral ideal cannot belong to two
different norm-one classes. If $`\mathfrak I=(x)J_a^{-1}=(x')J_{a'}^{-1}`$,
then $`b=x'/x`$ has norm one and $`J_{a'}=bJ_a`$. The idele
$`a'/(ba)`$ is an integral norm-one unit everywhere, so
$`[a']=[a]`$ in $`C_E`$. This uses the actual torus class quotient,
not an ordinary ideal-class quotient.

Let $`n_a(\eta)`$ count the eligible ideals assigned to $`a`$.
The number of all $`O_E`$-ideals of relative norm $`(\eta)`$ is at
most $`\tau_F((\eta))`$; locally it is $`k+1`$ at a split prime of
valuation $`k`$, at most one at an inert prime, and one at a
ramified prime. Thus

```math
\sum_a|a_\eta(H_a)|^2
\le\frac4{L^2}\sum_a n_a(\eta)^2
\le\frac4{L^2}\tau_F((\eta))^2.
```

For a unit $`\xi\in X`$, probability Cauchy and the unit $`\chi`$
phases now imply

```math
|a_\eta(\mathcal B\xi)|^2
 =\left|\frac1h\sum_a\xi(a)\chi_f(a)^{-1}a_\eta(H_a)\right|^2
\le\frac4{hL^2}\tau_F((\eta))^2.                                 \tag{AW5}
```

The same inequality is valid for $`g_\xi`$ whenever $`N\eta<5^d`$:
the norm-superadditivity argument above excludes every
nonconstant auxiliary contribution. This applies to the
coherent proper-genus mean, without using parity of its
possibly nonintegral class weights.

## 11. The exact window contribution and its size

Let $`W_\xi`$ be the part of AW2's horizontal Parseval expansion
with $`N\eta<5^d`$. These terms are invariant under unit-square
scaling. For one representative $`\eta`$ of such an orbit put
$`t_j=\sigma_j(\eta)y_j`$. The measure $`\prod_j y_j\,dy_j`$ changes
by $`N(\eta)^{-2}`$, and the product-height boundary becomes
$`\prod_jt_j>N(\eta)`$. Hence

```math
W_\xi=
\frac{\kappa_\Psi\sqrt D}{2V_{\rm src}}
\sum_{\substack{\eta\in O_F^+,\,N\eta<5^d
                   \\ \eta\ {\rm mod}\ O_F^{\times2}}}
 |a_\eta(g_\xi)|^2N(\eta)^{-2}J_d(N(\eta)^{1/d}).
                                                                    \tag{AW6}
```

This is a nonnegative contribution to the probability norm,
not the complete norm. Put
$`u_F=[O_F^{\times,+}:O_F^{\times2}]\le2^{d-1}`$.
Each positive principal ideal has exactly $`u_F`$ generator
classes modulo unit squares. Since $`J_d`$ is decreasing, AW5
and the divisor-square Euler series give, uniformly over
all unit $`\xi`$,

```math
\begin{aligned}
hL W_\xi
&\le B_{\rm unit}\,u_F
       \sum_{\mathfrak a\subset O_F}
              \tau_F(\mathfrak a)^2N(\mathfrak a)^{-2}

\\ &=B_{\rm unit}\,u_F\frac{\zeta_F(2)^4}{\zeta_F(4)}
\le B_{\rm unit}\,2^{d-1}\exp(o(d)).
\end{aligned}                                                     \tag{AW7}
```

The Euler identity follows from
$`\sum_{k\ge0}(k+1)^2t^k=(1-t^2)/(1-t)^4`$.
The final sparse-Euler estimate is the saved LF7 bound.
We enlarged the set of principal ideals to all ideals only
for this upper bound.

For an explicit comparison with the sufficient $`16^{-d}`$ scale,
AW4 and $`\kappa_\Psi\le1`$ give

```math
hL W_\xi\le
\frac1{LD\zeta_F(2)}(8\pi)^{-d}
                    \frac{\zeta_F(2)^4}{\zeta_F(4)}.
```

The relative discriminant estimate for $`\beta`$ is
$`1\le R_E\le4^d\sinh(L)^2`$: the order $`O_F[\beta]`$ has basis
discriminant $`(\beta-\beta^{-1})^2`$, and each of its $`d-1`$ compact
conjugate differences has absolute value at most two.
This is the same order argument used in LF11 and CT14.
Along the near-one family take
$`L\le1/10`$; then $`\sinh L\le L\cosh(1/10)<2L`$, so
$`L^{-1}\le2^{d+1}`$. Together with $`D\ge58.6^d e^{-70}`$,
this proves

```math
\sup_{\|\xi\|_X=1}hL W_\xi
 \le\left(\frac1{4\pi\cdot58.6}\right)^d\exp(o(d))
 =o\!\left(16^{-d}\exp(-o(d))\right).                            \tag{AW8}
```

The last assertion means that its ratio to any lower target
$`16^{-d}\exp(-r_d)`$, $`r_d=o(d)`$, tends to zero; the fixed $`e^{70}`$
and factor two are absorbed. This is a strict comparison
because $`4\pi\cdot58.6>16`$.

Thus the entire unchanged low-norm window on this actual
disjoint cusp cannot by itself supply the sufficient target,
even after optimizing all binary class coefficients. The
$`\sqrt h`$ normalization improvement is exact but supplies no
discriminant compensation. Larger coefficients, other
height regions and other finite/cusp translates remain
part of the full norm and are not bounded above by AW8.
This is not a no-go statement for the genus-mean operator.

## Written-proof and dependency review

The author derived and read the complete AC1--10 proof at
SHA-256 `3a8e3b9fe3d00f1d3213bc902f24035edb3d3df75066c33ea15a5894e2d684c7`.
The coordinating and five-flow reviewers independently read and
passed that entire proof. They reopened the full
[HO orthogonality argument](odd-hilbert-packet-orthogonality.md),
[RN probability norm](odd-hilbert-rallis-norm.md),
[JP class and phase normalization](joint-binary-quaternion-packet.md),
and [QV scalar/tube interfaces](quaternion-class-covariance.md),
retaining the complete CQ/SU reviews.

The author derived and read the complete AW1--8 proof at
SHA-256 `ac64419c037dac43674ce27d26bc01a660810ca45feaba319d7a7c990c576ff6`.
The coordinating and five-flow reviewers read and passed the entire
argument, reopening the complete
[UC cusp calculation](cusp-and-whittaker-source-cost.md) and the used
JP, PN, [CT finite vector](odd-twisted-km-period.md),
[QP integral auxiliary indices](quaternion-auxiliary-rallis-interface.md)
and [LF arithmetic inputs](relative-lvalue-damping.md).
The author, coordinating reviewer and five-flow reviewer read and
passed the complete saved proof and both full navigation diffs. The
coordinating reviewer also read the complete added source screen and
its navigation; the author and five-flow reviewer checked those saved
records without claiming a new audit of their primary papers.
Scoped Markdown and repair-idempotence checks passed.

The new steps are the simultaneous binary evaluation bound,
its application to the full tensor domain, the injective ideal
assignment across norm-one classes and the weight-three cusp
normalization. No new external theorem is imported. The scope
remains Salem-only, with the original or even-degree finite-split
quaternion source. No full covariance lower bound, Salem gap
or formal verification is claimed.
