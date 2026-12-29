# Actual Hilbert coefficients of the odd torus source

This continuation unfolds the exact character and Schwartz vector of [the saved odd-KM note](odd-twisted-km-period.md). The Haar measure, positive-component count, first coefficient and finite orbital sums are explicit. An elementary divisor bound and an unramified local comparison are proved. No global identification with a normalized CM-induced form or a Petersson norm bound is assumed.

## 1. Haar measure and the finite character

Keep the Salem fields $`E/F`$, primary real place $`\sigma_0`$, degree $`[F:\mathbb Q]=d`$, torus $`T=\ker N_{E/F}`$, primitive positive unit $`\beta`$ and $`L_*=\log\beta`$. Let

```math
K_T=\prod_{v<\infty}T(O_{F_v}),\qquad
C_T=T(F)\backslash T(\mathbb A_{F,f})/K_T,\qquad
|C_T|=h_T.
```

Here $`T(O_{F_v})`$ means the norm-one units in the maximal local $`O_F`$-algebra of $`E`$. The saved odd character $`\chi=\psi_c|_T`$ and actual vector $`\phi_f`$ satisfy

```math
\chi_\infty(r)=\mathop{\mathrm{sgn}}r
\quad(r\in T(F_{\sigma_0})\simeq\mathbb R^\times),
\qquad
\phi_f(u x)=\chi_f(u)\phi_f(x)\quad(u\in K_T).
\tag{HF1}
```

They are trivial on the other compact real torus factors, in the sense that the character is trivial and the archimedean Gaussian is invariant. The finite function has values $`0,\pm1`$, is supported in $`\widehat O_E`$, and $`\phi_f(1)=1`$. Its compact torus fixer is $`K_T^\chi=\ker(\chi_f|_{K_T})`$, of index two; all positive powers of $`\beta`$ lie in this fixer.

Give each finite $`T(F_v)`$ Haar measure with $`\mathop{\mathrm{vol}}T(O_{F_v})=1`$. At the primary real place use $`d^\times r=dr/|r|`$, with each sign component having measure $`ds`$ under $`|r|=e^s`$. Give every other real norm-one torus probability Haar. Take the resulting product measure $`dt`$, and counting measure on $`T(F)`$.

For each finite class, the stabilizer is

```math
T(F)\cap K_T=\{\,\pm\beta^j:j\in\mathbb Z\,\}.
```

The quotient of the real torus by these units has volume $`L_*`$: the negative sign can be removed using $`-1`$, and a fundamental domain is $`0\le s<L_*`$ times the compact real torus. The possibly irrational compact phases of $`\beta`$ merely shear its two endpoints. Since $`T`$ is abelian, all finite classes have the same stabilizer. Consequently

```math
\tau_T:=\mathop{\mathrm{vol}}\bigl(T(F)\backslash T(\mathbb A_F)\bigr)
 =h_TL_*,
\qquad d\mu_T=\frac{dt}{h_TL_*}.
\tag{HF2}
```

This measure is defined here. It is not silently replaced by a Tamagawa measure from a different normalization.

## 2. The Hilbert kernel and its orbital integrals

Write $`\boldsymbol\tau=(u_j+iv_j)_{j=0}^{d-1}\in\mathbb H^d`$. For $`x\in E`$, put $`\eta=N_{E/F}x`$, $`x_+,x_-`$ for its primary real coordinates, and $`\eta_j=|x_j|^2`$ at the other embeddings. Define the classical archimedean summand, for $`r\in\mathbb R^\times`$, by

```math
\begin{aligned}
\Phi_{\boldsymbol\tau}(r^{-1}x)
={}&\sqrt{v_0}\,(x_+/r+x_-r)
\\ &{}\times
\exp\!\left(
2\pi i\sum_{j=0}^{d-1}u_j\eta_j
-\pi v_0(x_+^2/r^2+x_-^2r^2)
-2\pi\sum_{j=1}^{d-1}v_j\eta_j
\right).
\end{aligned}
\tag{HF3}
```

It is independent of the compact real torus coordinates. This is the split KM summand and the other positive Gaussians, in the same normalization as [TK1](odd-twisted-km-period.md#4-the-normalized-axis-kernel-and-its-orbit-integrals); its modular weight is one at each real place. Let

```math
\mathcal F_\chi(\boldsymbol\tau)
=\int_{[T]}
\chi(t)^{-1}
\sum_{x\in E}\phi_f(t_f^{-1}x)
             \Phi_{\boldsymbol\tau}(t_\infty^{-1}x)\,d\mu_T(t),
\qquad [T]=T(F)\backslash T(\mathbb A_F).
\tag{HF4}
```

The notation in HF3 means that only the primary coordinate of $`t_\infty`$ enters the displayed formula. The compact quotient and Gaussian convergence justify this integral and its Fourier expansion. As in the actual Branchereau formula and TK proof, it is a holomorphic Hilbert theta source of parallel weight one at its actual finite congruence level. The following coefficient computation also directly shows its holomorphy.

For a nonzero global norm $`\eta=Nx_\eta`$, all solutions in $`E^\times`$ are the single free $`T(F)`$-orbit of $`x_\eta`$. Suppose first that $`\eta`$ is totally positive. Put

```math
\epsilon_\eta=\mathop{\mathrm{sgn}}(x_{\eta,+})
              =\mathop{\mathrm{sgn}}(x_{\eta,-}).
```

The integral over the positive split component, after a translation of $`s=\log r`$, is

```math
\int_{\mathbb R}
2\epsilon_\eta\sqrt{v_0\eta_0}\cosh s\,
e^{-2\pi v_0\eta_0\cosh(2s)}\,ds
=\epsilon_\eta e^{-2\pi v_0\eta_0}.
\tag{HF5}
```

This is the substitution $`y=\sinh s`$ from TK4. The negative component changes the linear polynomial's sign, while $`\chi_\infty^{-1}`$ also changes sign. Thus it contributes the same quantity. Each compact real torus contributes its Gaussian times mass one. The full archimedean orbital integral is therefore

```math
2\epsilon_\eta
\exp\!\left(2\pi i\sum_j\eta_j\tau_j\right).
```

If the primary norm is negative, the same split integral has an odd $`\sinh s`$ polynomial and vanishes on each component. Every other real norm of a nonzero $`x`$ is positive. The zero vector contributes zero because of the KM linear polynomial.

Define the actual finite orbital integral

```math
J_\eta(x_\eta)=
\int_{T(\mathbb A_{F,f})}
\chi_f(a)^{-1}\phi_f(a^{-1}x_\eta)\,da.
\tag{HF6}
```

Unfolding the unique rational orbit in HF4, with the quotient normalization HF2, gives

```math
\mathcal F_\chi(\boldsymbol\tau)
=\frac{2}{h_TL_*}
\sum_{\substack{\eta\in O_F,\ \eta\gg0
                 \\ \eta\in N_{E/F}(E^\times)}}
\epsilon_\eta J_\eta(x_\eta)
\exp\!\left(2\pi i\sum_j\eta_j\tau_j\right).
\tag{HF7}
```

This is an actual orbital identity. No automorphic induction or eigenform normalization is used.

## 3. Finite support, independence of choices and coefficient bounds

The integrand in HF6 is constant on right $`K_T`$-cosets: both its character and its Schwartz factor acquire $`\chi_f(u)^{-1}`$, whose square is one. Its support meets only finitely many such cosets. To check this locally, at a nonsplit place every norm-one element is a unit, so the local torus is already compact. At a split place write

```math
x_{\eta,v}=(x_1,x_2),\quad
A=v(x_1),\quad B=v(x_2),\quad
t=(z,z^{-1}).
```

Integrality of $`t^{-1}x_{\eta,v}`$ requires

```math
-B\le v(z)\le A.
\tag{HF8}
```

If $`r_v=v(\eta)=A+B\ge0`$, there are at most $`r_v+1`$ cosets; if $`r_v<0`$, there are none. Outside finitely many places $`x_\eta`$ is a unit, the vector is the integral indicator, and the sole allowed coset is the compact unit torus, on which the integrand is one. This proves finite support and factorization into finitely many nontrivial local orbital integrals. It also proves that a nonzero contribution forces $`\eta\in O_F`$.

Since every compact coset has volume one and the integrand has values $`0,\pm1`$,

```math
J_\eta(x_\eta)\in\mathbb Z,\qquad
|J_\eta(x_\eta)|
\le\prod_{\substack{v<\infty\\E_v\ {\rm split}}}(r_v+1)
\le\tau_F((\eta)),
\tag{HF9}
```

where $`\tau_F`$ counts integral ideal divisors. At nonsplit places the absolute value of the local integral is at most one. The unit cutoffs at primes of the CT modulus can only remove terms from this estimate.

If $`x_\eta`$ is replaced by $`q x_\eta`$ for $`q\in T(F)`$, translation in HF6 gives

```math
J_\eta(qx_\eta)=\chi_f(q)^{-1}J_\eta(x_\eta),
\qquad
\epsilon_\eta(qx_\eta)=\chi_\infty(q)\epsilon_\eta(x_\eta).
```

The product is unchanged because $`\chi_\infty(q)\chi_f(q)=1`$ and the character is quadratic. Thus $`\epsilon_\eta J_\eta`$ is well defined.

For $`\eta=1`$, choose $`x_\eta=1`$. A finite norm-one element whose inverse is integral is in $`K_T`$. On that group the integrand is one by HF1. Hence

```math
J_1(1)=1,\qquad
a_{\eta=1}(\mathcal F_\chi)=\frac{2}{h_TL_*}.
\tag{HF10}
```

The normalized Fourier series $`(h_TL_*/2)\mathcal F_\chi`$ therefore has integral coefficients, coefficient one at $`\eta=1`$, and the divisor bound HF9. Its diagonal restriction has coefficient $`2/(h_TL_*)`$ at $`q^d`$, no coefficient below it, and

```math
\left|
[q^n]\frac{h_TL_*}{2}\mathcal F_\chi(\tau,\ldots,\tau)
\right|
\le
\sum_{\substack{\eta\in O_F,\ \eta\gg0
                 \\ \mathop{\mathrm{Tr}}_{F/\mathbb Q}\eta=n}}
\tau_F((\eta)).
\tag{HF11}
```

The first-coefficient assertion uses the same norm-integrality and AM–GM argument as [TK7](odd-twisted-km-period.md#5-the-first-coefficient-and-cuspidality): totally positive integral $`\eta`$ has trace at least $`d`$, with equality only at $`1`$.

## 4. Positive components and their exact factor two

Let $`T(F)^+`$ mean positive primary component, and set

```math
C_\chi^+
=T(F)^+\backslash T(\mathbb A_{F,f})/K_T^\chi.
```

The map to $`C_T`$ is onto. Replacing a rational representative by its negative allows its primary sign to be made positive, since $`-1_f\in K_T`$. Every fiber is therefore the quotient of $`K_T`$ by $`K_T^\chi`$ and the positive rational units in $`K_T`$. Those units are exactly the powers of $`\beta`$, all in $`K_T^\chi`$. Thus

```math
|C_\chi^+|=2h_T.
\tag{HF12}
```

For representatives $`a\in C_\chi^+`$, put $`\phi_a(x)=\phi_f(a^{-1}x)`$ and let $`H_a`$ be its positive-axis period normalized by $`1/L_*`$, with compact real factors of mass one. Its primary positive rational stabilizer is again generated by $`\beta`$, since the group is abelian. The actual packet identity is

```math
\mathcal F_\chi(\tau,\ldots,\tau)
=\frac1{2h_T}\sum_{a\in C_\chi^+}\chi_f(a)^{-1}H_a(\tau).
\tag{HF13}
```

Indeed each positive component contributes measure $`L_*\mathop{\mathrm{vol}}(K_T^\chi)=L_*/2`$ before division by HF2. The summand is independent of representative: a positive rational change translates the axis and has finite character one, and a change in $`K_T^\chi`$ fixes the vector. The character-weighted product also permits grouping the two positive classes over an old wide class, but neither $`\chi_f(a)`$ nor the untwisted vector alone is a function of that old class.

Only the two positive classes over the old principal class can contain a relative-norm-one integral vector. Choose their representatives $`1`$ and $`-1_f`$. The odd vector gives $`H_{-1_f}=-H_1`$, whereas $`\chi_f(-1_f)=-1`$. Their weighted contributions are equal. Since $`[q^d]H_1=2/L_*`$,

```math
[q^d]\sum_{a\in C_\chi^+}\chi_f(a)^{-1}H_a
=\frac4{L_*},
\qquad
[q^d]\mathcal F_\chi=\frac2{h_TL_*}.
\tag{HF14}
```

The first support statement can also be checked directly: if $`x\in T(F)`$ and $`a^{-1}x`$ is integral, then $`a^{-1}x\in K_T`$, so $`a`$ is principal in $`C_T`$. This agrees with HF10 without invoking an eigenform.

## 5. A local comparison with the D4 parameter

The [global quadratic character](cm-induced-torus-parameter.md#3-the-character-on-the-norm-one-torus-and-the-extension-ambiguity) $`\psi_c`$ is trivial on $`E^\times`$. For totally positive $`\eta=Nx_\eta`$, its archimedean value on $`x_\eta`$ is $`\epsilon_\eta`$. Consequently

```math
\epsilon_\eta J_\eta(x_\eta)
=\int_{T(\mathbb A_{F,f})}
\psi_{c,f}(a^{-1}x_\eta)\,
\phi_f(a^{-1}x_\eta)\,da.
\tag{HF15}
```

Put $`D=(\alpha-\alpha^{-1})^2\in O_F`$. At a finite place outside $`2D`$, the extension $`E_v/F_v`$ and the character $`\psi_{c,v}`$ are unramified, and $`\phi_v=1_{O_{E_v}}`$. With $`r=v(\eta)\ge0`$, the local integral on the right of HF15 is the coefficient of $`X^r`$ in the unramified Artin Euler factor of $`\rho_v=\mathop{\mathrm{Ind}}_{E_v/F_v}\psi_{c,v}`$.

This assertion is elementary. In the split case, if $`A_v,B_v`$ are the two unramified character values on a uniformizer, the valuation interval HF8 gives

```math
\sum_{j=0}^{r}A_v^{r-j}B_v^j
=[X^r]\frac1{(1-A_vX)(1-B_vX)}.
\tag{HF16}
```

In the unramified field case, a norm has even valuation $`r=2m`$. The torus is compact, and the integral equals $`\psi_{c,v}(\varpi_{E_v})^m`$, the coefficient of $`X^{2m}`$ in $`(1-\psi_{c,v}(\varpi_{E_v})X^2)^{-1}`$. Odd valuation is not locally represented and its Euler coefficient is zero. Haar volume one on the compact unit torus is used in both calculations.

This comparison does not determine the ramified vector, assemble all automorphic components, or invoke a global multiplicity-one theorem for the selected SL2 source. In particular the locally chosen CT scalars need not come from one global quadratic twist. The exact coefficient calculation supplies data for such an identification, rather than assuming it.

The coefficient bound HF11 concerns the expansion at the stated cusp. It does not control the complete Petersson norm at every cusp or its true finite-level index. The coefficient identity retains the factor $`h_T`$ between the full-cycle and principal coefficients; a norm bound for recovery needs an additional argument. All statements here use the Salem signature and the actual CT vector.

The [Rallis norm continuation](odd-hilbert-rallis-norm.md) bounds the actual Hilbert probability norm for every finite packet-character twist. It retains the factor $`(h_TL_*\sqrt{D_E})^{-1}`$ and the explicit Hecke value at one; the selected unit cutoffs cause no additional conductor loss in the finite local integrals. The [Hecke separation continuation](odd-hilbert-packet-orthogonality.md#4-the-principal-probability-norm-with-one-inverse-period) supplies orthogonality across inversion classes and removes the extra class-number loss in the principal Hilbert norm. The diagonal restriction remains separate.

The coordinating and three-flow researchers independently read the complete HF1–HF16 argument against the previously reviewed CT/TK/DC constructions. Both passed the mathematical review of the Haar disintegration, orbital coefficients, finite support, positive-component factors and unramified local comparison. Both also read the complete saved proof and its two navigation changes and passed the final saved-file review, including the explicit definition of D above. No additional external theorem or numerical test is used; no Lean verification is claimed.
