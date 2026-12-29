# A full-shell upper estimate on each fixed Salem quotient

**Partial research (2026-11-30).** For a fixed Salem field/lattice of
degree $`n=2d\ge6`$, the full positive Gaussian norm-$`d`$ shell
$`F_d`$ satisfies
```math
 |\mu(P_R^NF_d)-I_d|\le C_E R^{-\beta_E}
 \quad(R>0),\qquad C_E<\infty,\quad\beta_E>0.
```
Here $`\mu`$ is the original Cartan/compact-holonomy probability,
$`P_R^N`$ is the isotropic Gaussian on the full horosphere, and
$`I_d`$ is the exact arithmetic-quotient Haar mean. The proof transfers
a classical compact-test estimate using A-invariance and proves that
the actual unbounded shell belongs to every finite-order ordinary
$`L^2`$ Sobolev space. It controls all shell normals and uses no
closing-lemma return hypothesis.

The constants, Sobolev order and spectral rate can depend on the
field, quotient, degree and metric. The sufficient degree-uniform
error in [the full-horospherical target](full-horospherical-dynamics.md#5-the-remaining-full-shell-upper-estimate)
remains unproved. This is neither a Salem gap nor a reduction of
full Lehmer to Salem inputs.

## 1. The source, norm scale and expanding direction

Let $`G=SO(2d-1,1)^\circ`$, $`d\ge2`$, $`m=2d-2`$, and let
$`\Gamma<G`$ be the arithmetic lattice of the Salem model.
Write $`X_\ell=G/\Gamma`$, $`X_r=\Gamma\backslash G`$.
The source is [Sarkar, arXiv:2506.06948v3, Section 5.1,
Hypothesis 2 and Theorem 5.3](https://arxiv.org/html/2506.06948v3#S5.SS1).
For these Lorentz groups its centralizing unipotent group is the
full horosphere. With the source's normalized unit ball $`\mathsf B_1^N`$,
it gives constants $`C_X,\kappa_X,\Lambda_X>0,t_X\ge0`$ such that
```math
 \left|
  \frac1{|\mathsf B_1^N|}
      \int_{\mathsf B_1^N}\varphi(a_tuy)\,du
       -m_X(\varphi)
 \right|
 \le C_X\mathcal S_X(\varphi)\,
         \mathop{\mathrm{ht}}_X(y)^{\Lambda_X}e^{-\kappa_Xt}
 \quad(t\ge t_X)
 \tag{CT1}
```
for every $`y\in X_\ell`$ and $`\varphi\in C_c^\infty(X_\ell)`$.
The paper attributes this rank-one input to Kleinbock--Margulis,
Proposition 2.4.8, and points to Edwards for more precise errors.
We use the stated Theorem 5.3, rather than a theorem requiring a
periodic A-orbit. All displayed source constants and the Sobolev
order can depend on the quotient, dimension and norm.

Use the [physical full horosphere (FH4)](full-horospherical-dynamics.md#3-the-full-gaussian-retains-exactly-order-1r-l_-unit-mass):
```math
 u_S(X,Z,Y)=(X,\ Z-2S\cdot Y-|S|^2X,\ Y+SX).
```
The original boost
$`b_t(X,Z,Y)=(e^tX,e^{-t}Z,Y)`$ contracts it:
$`b_tu_Sb_{-t}=u_{e^{-t}S}`$.
Choose the source's expanding direction $`a_t=b_{-t}`$. Then
```math
 a_tu_Sa_{-t}=u_{e^tS}.
 \tag{CT2}
```
This agrees with the source's simple-root weight one.

Keep the source ball normalization explicit. There is $`c_X>0`$
such that the source Lie norm satisfies
$`\|N_S\|_X=c_X|S|`$, so
$`\mathsf B_1^N=\{u_S:|S|<1/c_X\}`$.
The Cartan--Killing norm before its global metric normalization gives
$`c_X=2\sqrt m`$: its square is
$`m\mathop{\mathrm{Tr}}(N_SN_S^{\mathsf T})=4m|S|^2`$.
The source's metric normalization is retained in $`c_X`$;
it is not silently identified with physical radius one.

## 2. A-invariance supplies the exact ball identity

Let $`\mu`$ be the [Cartan/compact-holonomy probability](cartan-dynamics-interface.md#an-invariant-measure-retaining-compact-holonomy) on
$`X_r`$, and let $`\nu=\mathrm{inv}_*\mu`$ on $`X_\ell`$, where
$`\mathrm{inv}(\Gamma g)=g^{-1}\Gamma`$.
It is invariant under all $`a_t`$, although an individual A-orbit
need not be periodic. For $`\phi\in C_c^\infty(X_r)`$ put
$`\varphi=\phi\circ\mathrm{inv}^{-1}`$, and define the physical
normalized ball operator
```math
 B_r^N\phi(x)=\frac1{v_mr^m}
             \int_{|S|\lt r}\phi(xu_S)\,dS,\qquad
 v_m=\frac{\pi^{m/2}}{\Gamma(m/2+1)}.
```
Inversion changes $`u_S`$ to $`u_{-S}`$; the centered ball is symmetric.
With $`r=e^t/c_X`$, (CT2) and A-invariance give exactly
```math
 \begin{aligned}
 \mu(B_r^N\phi)
 &=\int_{X_\ell}\frac1{v_mr^m}
        \int_{|S|\lt r}\varphi(u_Sy)\,dS\,d\nu(y)
 \\ &=\int_{X_\ell}\frac1{|\mathsf B_1^N|}
        \int_{\mathsf B_1^N}\varphi(a_tuy)\,du\,d\nu(y).
 \end{aligned}
 \tag{CT3}
```
In the last step, first write
$`u_{e^tS}=a_tu_Sa_{-t}`$, then change $`y`$ to $`a_{-t}y`$.
No invariance under the unipotent group is used.

Let
```math
 \mathcal H_\nu=\int_{X_\ell}
          \mathop{\mathrm{ht}}_X(y)^{\Lambda_X}\,d\nu(y)<\infty,
 \quad r_0=\max\{1,e^{t_X}/c_X\},\quad
 C_{\rm ball}=C_Xc_X^{-\kappa_X}.
```
The moment is finite because the retained Cartan/holonomy support
is compact. The [integral Lie minimum (LH9)](bounded-height-subgroup-escape.md#74-the-whole-integral-lorentz-lie-lattice-is-thick) also controls it after matching
the integral Lie lattice and source metric; any metric or height
rescaling is retained in that comparison.
Integrating (CT1) gives
```math
 |\mu(B_r^N\phi)-m_X(\phi)|
 \le C_{\rm ball}\mathcal S_X(\varphi)
       \mathcal H_\nu\,r^{-\kappa_X}
 \quad(r\ge r_0).
 \tag{CT4}
```
For all $`r>0`$, the left side is also at most $`2\|\phi\|_\infty`$.

## 3. The exact Gaussian mixture adds no dimension loss

For the same [full Gaussian (FH5)](full-horospherical-dynamics.md#3-the-full-gaussian-retains-exactly-order-1r-l_-unit-mass), put $`\sigma=R/\sqrt m`$ and
```math
 p_R(r)=(2\pi\sigma^2)^{-m/2}e^{-r^2/(2\sigma^2)},\qquad
 w_R(r)=-v_mr^m p'_R(r)
       =\frac{v_m}{(2\pi\sigma^2)^{m/2}}
          \frac{r^{m+1}}{\sigma^2}e^{-r^2/(2\sigma^2)}.
 \tag{CT5}
```
Integration by parts gives $`\int_0^\infty w_R(r)\,dr=1`$.
Since $`p_R(s)=\int_s^\infty w_R(r)/(v_mr^m)\,dr`$,
bounded-function Fubini yields
```math
 P_R^N\phi=\int_0^\infty w_R(r) B_r^N\phi\,dr.
 \tag{CT6}
```
The radius law is $`r=(R/\sqrt m)\chi_{m+2}`$. In particular,
```math
 \mathbb E_{w_R}r^{-\beta}
 =\left(\frac{m}{2R^2}\right)^{\beta/2}
     \frac{\Gamma((m+2-\beta)/2)}{\Gamma((m+2)/2)}
 \quad(0<\beta\lt m+2),
 \qquad \mathbb E_{w_R}r^{-2}=R^{-2}.
 \tag{CT7}
```
Concavity applied to $`(r^{-2})^{\beta/2}`$ gives
$`\mathbb E_{w_R}r^{-\beta}\le R^{-\beta}`$ for $`0<\beta\le2`$.
Choose $`\beta=\min\{\kappa_X,2\}`$. On $`r\ge r_0\ge1`$,
$`r^{-\kappa_X}\le r^{-\beta}`$; on $`r<r_0`$,
the indicator is at most $`r_0^\beta r^{-\beta}`$.
Combining (CT4)--(CT7) proves the unconditional compact-test bound
```math
 \boxed{\displaystyle
 |\mu(P_R^N\phi)-m_X(\phi)|
 \le
 \left[C_{\rm ball}\mathcal S_X(\varphi)\mathcal H_\nu
        +2\|\phi\|_\infty r_0^\beta\right]R^{-\beta},
 \qquad R>0.}
 \tag{CT8}
```
There is no additional dimension factor from the radial Gaussian
mixture. The source exponent, Sobolev order, height moment,
metric scale and starting radius remain explicit.

For an unbounded shell, (CT8) alone would leave a Cartan-tail term
after compact truncation. Sections 4--7 supply the required
Sobolev approximation and pass to the full positive count. The
source's compact-support hypothesis is therefore resolved for
each fixed quotient, while its arithmetic and degree dependence
remain in the final constant.

## 4. Theta growth in a rational Witt cusp

Let $`V`$ be the rational quadratic space of signature $`(n-1,1)`$
used for the Salem input, let $`\Lambda=O_E`$ in its physical
embedding, and let $`\Gamma`$ preserve $`\Lambda`$.
Write $`X_r=\Gamma\backslash SO(V)(\mathbb R)^\circ`$.
For $`b>0`$ define the full positive theta majorant
```math
 \Theta_b(g)=\sum_{x\in\Lambda}e^{-b|g^{-1}x|^2}.
```
The Euclidean norm is the physical one, so
$`Q(v)=|v_+|^2-|v_-|^2`$.

Use classical rational reduction theory in the form of
[Daw--Orr, arXiv:1911.05618v4, Section 3.3 and Theorem 3.2,
printed page 12](https://arxiv.org/pdf/1911.05618v4),
which explicitly states Borel's Theorem 13.1.
It covers the quotient by finitely many rational translates of
Siegel sets $`\Omega A_{t_0}K`$, with $`\Omega`$ compact in $`NM`$.
If the rational rank is zero the quotient is compact and the
claims below are immediate. Otherwise its rational and real
rank are one.

Choose a rational Witt basis, in the order $`(X,Y,Z)`$, for the
rational cusp parabolic, with $`Y\in\mathbb R^m`$, $`m=n-2`$,
and positive definite rational transverse form. Choose the
compatible maximal compact subgroup in this reduction theorem.
The split torus and its expanding nilradical then have the forms
```math
 a_t(X,Y,Z)=(e^{-t}X,Y,e^tZ),\qquad
 n^{-1}(X,Y,Z)=(X,\ Y+\ell X,\ Z+L(Y)+cX),
 \tag{SQ1}
```
where the coefficients in the second formula may depend on $`n`$.
The compact Levi factor can be absorbed into $`K`$.
After each of the finitely many rational translates $`c_j`$,
the lattice $`c_j^{-1}\Lambda`$ is contained in $`D^{-1}\mathbb Z^n`$
in this rational basis for one fixed integer $`D>0`$.
Its coordinates need not be independent; enlarging the positive
sum to that grid is legitimate.

All Euclidean norms on this fixed coordinate space are equivalent,
and $`K`$ is compact. Thus for $`g=c_jna_tk`$, uniformly in the
Siegel set, there is $`b'>0`$, depending on the fixed data and $`b`$,
such that
```math
 \Theta_b(g)
 \le \sum_{\substack{a,c\in\mathbb Z\\w\in\mathbb Z^m}}
 \exp\left[-b'\left(
    e^{2t}a^2+
    |w+\ell_a|^2+
    e^{-2t}(c+\ell_{a,w})^2
            \right)\right].
 \tag{SQ2}
```
The shifts absorb $`D`$ and all triangular coefficients;
no bound on a shift is needed. A translated fixed-lattice
Gaussian sum is uniformly bounded in its translate. More precisely,
$`\sup_z\sum_{c\in\mathbb Z}e^{-b'e^{-2t}(c+z)^2}
\le C_b(1+e^t)`$.
Sum first over $`c`$, then $`w`$, and then $`a`$.
For $`t\ge0`$ this proves
```math
 \Theta_b(c_jna_tk)\le C_{X,b}e^t.
 \tag{SQ3}
```
A finite change of the bounded initial $`t`$-range is harmless.
This estimate applies to the entire lattice, not just the
norm-$`d`$ shell.

In the same coordinates Haar measure is a fixed constant times
```math
 e^{-mt}\,dn\,dt\,dk.
 \tag{SQ4}
```
Indeed $`\mathop{\mathrm{Ad}}(a_t)`$ acts on the $`m`$-dimensional
nilradical by $`e^t`$; its determinant is $`e^{mt}`$.
The $`n`$ and $`k`$ parameters in the Siegel sets have bounded
volume. The finite covering supplied by reduction theory suffices
for upper integrals; no disjoint-cusp choice is required.

## 5. All fixed right derivatives have the same growth

The normalized shell from [the same Gaussian model (FH5)](full-horospherical-dynamics.md#3-the-full-gaussian-retains-exactly-order-1r-l_-unit-mass) is
```math
 F_d(g)=\frac{\sqrt d}{2\omega}
        \sum_{\substack{x\in\Lambda\\Q(x)=d}}
                  e^{-2d|\pi_-g^{-1}x|^2}.
```
On $`Q(x)=d`$, the identity
```math
 e^{-2d|\pi_-g^{-1}x|^2}
       =e^{d^2}e^{-d|g^{-1}x|^2}
 \tag{SQ5}
```
is exact. Each fixed word $`\mathcal D`$ in right Lie derivatives
applied to a summand is a polynomial in $`g^{-1}x`$, of bounded
degree depending on the word, times that Gaussian. The polynomial
is absorbed by half the Gaussian exponent. Hence
```math
 |\mathcal D F_d(g)|\le C_{d,\mathcal D}\Theta_{d/2}(g).
 \tag{SQ6}
```
All differentiated sums converge locally uniformly, by the same
Gaussian domination on compact sets of $`g`$.
Equations (SQ3)--(SQ4) give
```math
 \int_{t_0}^{\infty}|\mathcal D F_d(c_jna_tk)|^2e^{-mt}\,dt
 \le C_{X,d,\mathcal D}\int_{t_0}^{\infty}e^{-(m-2)t}\,dt<\infty
 \quad(m>2).
 \tag{SQ7}
```
Thus $`F_d`$ is smooth and belongs to every finite-order unweighted
$`L^2`$ Sobolev space for $`n\ge6`$.
Under quotient inversion, these right derivatives are exactly the
left-action derivatives, with a sign, used on $`G/\Gamma`$.
Section 2.3 of the cited Sarkar source specifies its test norm as
an $`L^2`$ Sobolev norm of finite order. Its cited
[Edwards source, Section 2.3, equation (9)](https://arxiv.org/pdf/1701.04977),
defines this convention explicitly:
```math
 \|f\|_{\mathcal S_\ell}^2
   =\sum_{\deg U\le\ell}\|d\rho(U)f\|_2^2,
```
where $`U`$ ranges over Lie-basis monomials, including the identity.
The height factor in that source is separate from this ordinary
Sobolev norm. A norm with unbounded height weights would require
a separate check. The argument does not assert (SQ7) in
noncompact degree four.

## 6. Positive compact cutoffs converge in every such norm

Here is a cutoff construction that does not require any uniform
cusp chart. Choose a fixed $`\eta\in C_c^\infty(G)`$, with
$`\eta\ge0`$ and $`\int_G\eta=1`$. Let $`K_j`$ be an increasing
compact exhaustion of $`X_r`$, with every compact subset eventually
contained in its interior. Define
```math
 \chi_j(x)=\int_G\eta(g)\,\mathbf1_{K_j}(xg)\,dg.
 \tag{SQ8}
```
Then $`0\le\chi_j\le1`$, $`\chi_j\uparrow1`$, and each $`\chi_j`$
is smooth with compact support. Smoothness follows from convolution
on the transitive homogeneous space. For a right Lie derivative,
changing variables transfers differentiation to
$`\eta(\exp(-sZ)g)`$. Every fixed derivative is therefore bounded
uniformly in $`j`$ by a finite $`L^1`$ derivative norm of $`\eta`$.
On every fixed compact set, $`\chi_j`$ is identically one for all
sufficiently large $`j`$, since that compact set times the fixed
support of $`\eta`$ is compact.

Put $`\phi_j=\chi_jF_d`$. These are nonnegative compact smooth
functions with $`\phi_j\uparrow F_d`$. Leibniz's rule, the uniform
cutoff derivative bounds, and (SQ7) give
```math
 \phi_j\longrightarrow F_d
 \quad\text{in every finite-order unweighted }L^2
 \text{ Sobolev norm}.
 \tag{SQ9}
```
For each product term, dominated convergence applies to a fixed
$`L^2`$ derivative of $`F_d`$; all positive-order cutoff
derivatives vanish eventually at each point.

## 7. Extending the Gaussian estimate to the full shell

Retain $`r_0\ge1`$, $`C_{\rm ball}`$, $`\mathcal H_\nu`$, the
source norm $`\mathcal S_X`$, and
$`\beta=\min\{\kappa_X,2\}>0`$ from (CT4)--(CT8).
Let $`\mu`$ be the original Cartan/holonomy probability.
The set
```math
 K_0=\{xu_S:x\in\mathop{\mathrm{supp}}\mu,\ |S|\le r_0\}
```
is compact. Consequently $`J_0:=\sup_{K_0}F_d<\infty`$.
The value $`I_d`$ below is the [exact component Haar mean](orthogonal-haar-mean.md#6-connected-real-quotients-and-finite-covers).
For $`r<r_0`$, positivity gives the uniform small-ball bound
```math
 |\mu(B_r^N\phi_j)-m_X(\phi_j)|\le J_0+I_d,
 \qquad I_d=m_X(F_d).
 \tag{SQ10}
```
For $`r\ge r_0`$, use the actual compact-test bound (CT4).
The Gaussian-mixture inverse moment in (CT7) now proves
```math
 |\mu(P_R^N\phi_j)-m_X(\phi_j)|
 \le\left[
 C_{\rm ball}\mathcal S_X(\phi_j\circ\mathrm{inv}^{-1})
                  \mathcal H_\nu
 +(J_0+I_d)r_0^\beta\right]R^{-\beta}.
```
By (SQ9) its Sobolev factor converges to that of $`F_d`$.
By nonnegative monotone convergence, its two means converge
to the full means. The uniform finite right side first proves
finiteness of the Gaussian Cartan mean and then gives
```math
 \boxed{\displaystyle
 |\mu(P_R^NF_d)-I_d|
 \le C_E R^{-\beta}\quad(R>0),\qquad
 C_E=C_{\rm ball}\mathcal S_X(F_d\circ\mathrm{inv}^{-1})
                      \mathcal H_\nu
       +(J_0+I_d)r_0^\beta<\infty.}
 \tag{SQ11}
```
This controls the actual full norm-$`d`$ shell, including every
normal outside the relative-unit subseries. No closing-lemma
return hypotheses are used in this route.

The result is for each fixed Salem field/lattice in degree at
least six. Neither $`C_E`$ nor $`\beta`$ is uniform. In particular,
the sufficient $`A/R`$ error in [FH12](full-horospherical-dynamics.md#5-the-remaining-full-shell-upper-estimate) at $`R=e^{c_0d}`$ does not
follow. The cusp constants, source Sobolev order and spectral rate,
and their arithmetic/degree dependence are now the unresolved
quantitative targets. No Salem gap or all-signature shell estimate
is claimed.

## 8. Written-proof review

On 2026-11-30 the coordinating researcher and an independent reviewer
each read the actual compact-transfer (CT1)--(CT8) and full-shell
Sobolev (SQ1)--(SQ11) drafts. Both checked the expanding-direction
and metric conventions, Gaussian-mixture moments, rational cusp
covering, derivative bounds and positive Sobolev cutoff argument.
Both read the cited Sarkar, Daw--Orr and Edwards primary statements.
Their written mathematical and source reviews passed.

On the same date both reviewers read the final integrated proof,
its dependency links and the campaign README summary. Both final
actual-file and navigation reviews passed. The scoped Markdown
check also passed. These are written-proof reviews; no numerical
test or Lean verification is claimed. The fixed-quotient conclusion
leaves the degree-uniform arithmetic estimate unresolved.
